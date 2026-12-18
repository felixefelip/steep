//! `ObjectStates::HashElements`: the objects a class's hash memo keeps
//! under literal keys (felixefelip/steep#347), followed the way a memo's
//! object is:
//!
//! ```ruby
//! def self.instances = @instances ||= {}
//! def self.instance(locale) = (instances[locale] ||= Rules.new)
//! instance(:en).singular(/s\z/, "")   # @instances: { en: Rules{@singulars: [[/s\z/, ""]]} }
//! ```
//!
//! Only where every use of the hash stores into it, asks about its keys, or
//! reads one element whose every use is a call whose effect is known.

use std::collections::BTreeSet;
use std::rc::Rc;

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::construction::{sym, Construction, Context};
use crate::constructor_bindings::canon::Sym;
use crate::constructor_bindings::{Builds, DefaultType, Use};

/// What a use of the hash may call without handing an element out.
const KEY_QUERIES: &[&str] = &[
    "[]=", "store", "key?", "has_key?", "include?", "member?", "size", "length", "empty?", "keys",
];

/// `ClassMemoAnalyzer::KEY_READS`.
const KEY_READS: &[&str] = &["[]"];

/// `[memo, ivar, key, builds]` for the element a node reads.
struct Element {
    memo: String,
    ivar: String,
    key: String,
    builds: Builds,
}

pub(crate) fn on_self(node: &Tree) -> bool {
    matches!(node.kind, "send" | "csend") && node.node(0).is_none_or(|r| r.kind == "self")
}

/// `HandedBack.memo_name`: the ivar, or the reader on `self`, a hash is
/// read through.
pub(crate) fn memo_name(node: Option<&Tree>) -> Option<String> {
    let node = node?;
    if node.kind == "ivar" {
        return sym(node.children.first());
    }
    (node.kind == "send" && on_self(node) && node.children.len() == 2)
        .then(|| sym(node.children.get(1)))
        .flatten()
}

fn arguments_of(node: &Tree) -> Vec<&Tree> {
    node.children
        .iter()
        .skip(2)
        .filter_map(|child| match child {
            steep_syntax::Child::Node(node) => Some(node),
            _ => None,
        })
        .collect()
}

/// What `HashElements.on_class` found: the element a class's memo holds
/// under `key`.
pub(crate) struct ClassElement {
    pub singleton: String,
    pub ivar: String,
    pub key: String,
    pub state: TypeId,
}

/// What the env knows `singleton`'s `ivar` holds.
pub(crate) fn class_ivar(ctx: &Context, singleton: &str, ivar: &str) -> Option<TypeId> {
    ctx.env
        .class_states
        .get(singleton)?
        .iter()
        .find(|(name, _)| name == ivar)
        .map(|&(_, ty)| ty)
}

/// The env with `singleton`'s `ivar` holding `value`, or unknown where
/// none.
pub(crate) fn with_class_ivar(
    ctx: Context,
    singleton: &str,
    ivar: &str,
    value: Option<TypeId>,
) -> Context {
    let mut env = (*ctx.env).clone();
    let ivars = env.class_states.entry(singleton.to_string()).or_default();
    match (value, ivars.iter_mut().find(|(name, _)| name == ivar)) {
        (Some(value), Some(held)) => held.1 = value,
        (Some(value), None) => ivars.push((ivar.to_string(), value)),
        (None, _) => ivars.retain(|(name, _)| name != ivar),
    }
    ctx.with_env(env)
}

fn positional(arguments: &[&Tree]) -> bool {
    arguments
        .iter()
        .all(|argument| !matches!(argument.kind, "splat" | "block_pass"))
}

impl Construction<'_, '_> {
    pub(crate) fn singleton_self(&self, ctx: &Context) -> Option<String> {
        let steep = &self.builder.factory.steep;
        (steep.kind(ctx.self_type()) == steep.k.singleton)
            .then(|| steep.types.text(steep.atom(ctx.self_type())).to_string())
    }

    /// `HashElements.literal_key?`: a symbol literal's atom.
    pub(crate) fn literal_symbol(&self, ty: Option<TypeId>) -> Option<String> {
        let ty = ty?;
        let steep = &self.builder.factory.steep;
        let atom = steep.types.text(steep.atom(ty));
        (steep.kind(ty) == steep.k.literal && atom.starts_with("y:")).then(|| atom.to_string())
    }

    fn element_key_type(&self, node: &Tree) -> Option<TypeId> {
        self.typing.borrow().type_of(node)
    }

    /// `HashElements.answered`: the element `node` reads, as the env holds
    /// it. Where the hash holds nothing under the key yet, a method that
    /// stores `Klass.new` there answers that object as it starts out.
    pub(crate) fn hash_element_answered(
        &mut self,
        ctx: &Context,
        node: &Tree,
        return_type: TypeId,
    ) -> Res<Option<TypeId>> {
        let Some(element) = self.element_of(ctx, node)? else {
            return self.hash_element_handed_back(ctx, node, return_type);
        };
        let state = match self.held_element(ctx, &element.ivar, &element.key) {
            Some(state) => Some(state),
            None if element.builds != Builds::No
                && self.missing_element(ctx, &element.ivar, &element.key)
                && self.element_built_here(ctx, node, &element.builds) =>
            {
                self.built_element(ctx, return_type)?
            }
            None => None,
        };
        let Some(state) = state else { return Ok(None) };
        let Some(singleton) = self.singleton_self(ctx) else {
            return Ok(None);
        };
        let back = self.builder.factory.steep.kids(state)[0];
        let held = ctx.env.name(&element.ivar);
        let keeps = self.keeps_elements(
            ctx,
            &singleton,
            Some(&element.memo),
            &element.ivar,
            back,
            held,
        )?;
        Ok(keeps.then_some(state))
    }

    /// `HashElements.followed`: the element `node` reads, as the env holds
    /// it, where the hash follows what is done to it.
    pub(crate) fn hash_element_followed(
        &mut self,
        ctx: &Context,
        node: &Tree,
    ) -> Res<Option<TypeId>> {
        let Some(element) = self.element_of(ctx, node)? else {
            return Ok(None);
        };
        let Some(state) = self.held_element(ctx, &element.ivar, &element.key) else {
            return Ok(None);
        };
        let Some(singleton) = self.singleton_self(ctx) else {
            return Ok(None);
        };
        let back = self.builder.factory.steep.kids(state)[0];
        let held = ctx.env.name(&element.ivar);
        let keeps = self.keeps_elements(
            ctx,
            &singleton,
            Some(&element.memo),
            &element.ivar,
            back,
            held,
        )?;
        Ok(keeps.then_some(state))
    }

    /// `HashElements.after`: a call made on an element leaves the hash
    /// holding it as the call left it.
    pub(crate) fn hash_elements_after(
        &mut self,
        ctx: Context,
        receiver: &Tree,
        method_name: &str,
        arguments: &[&Tree],
        node: &Tree,
    ) -> Res<Context> {
        let ctx = self.forwarded_store_after(ctx, receiver, method_name, arguments)?;
        let Some(state) = self.hash_element_followed(&ctx, receiver)? else {
            return Ok(ctx);
        };
        let left = self.changed(&ctx, state, method_name, arguments, node)?;
        self.hash_element_left_by(ctx, receiver, left)
    }

    /// `HashElements.forwarded_store`: a store through a method of the
    /// object a forwarded hash memo holds leaves the record it keeps as
    /// `stored` would.
    fn forwarded_store_after(
        &mut self,
        ctx: Context,
        receiver: &Tree,
        method_name: &str,
        arguments: &[&Tree],
    ) -> Res<Context> {
        if receiver.kind != "ivar" {
            return Ok(ctx);
        }
        let Some(singleton) = self.singleton_self(&ctx) else {
            return Ok(ctx);
        };
        let Some(name) = sym(receiver.children.first()) else {
            return Ok(ctx);
        };
        let Some(ivar) = self.forwarded_hash(&ctx, &singleton, &name)? else {
            return Ok(ctx);
        };
        let steep = &self.builder.factory.steep;
        let Some(state) = ctx
            .env
            .name(&ivar)
            .and_then(|held| crate::types::state_in(steep, held))
        else {
            return Ok(ctx);
        };
        let back = self.atom_text(steep.kids(state)[0]);
        let Some(nested) = self.forwarded_nested(&back) else {
            return Ok(ctx);
        };
        let Some((key, value)) = self.forwarded_store(&back, &nested, method_name) else {
            return Ok(ctx);
        };
        let (Some(&key), Some(&value)) = (arguments.get(key), arguments.get(value)) else {
            return Ok(ctx);
        };
        let Some(record) = self.hash_record_of(&ctx, &ivar) else {
            return Ok(ctx);
        };
        let Some((_, left)) =
            self.hash_element_stored(&ctx, receiver, record, &ivar, &[key, value])?
        else {
            return Ok(ctx);
        };
        Ok(self.with_hash_record(ctx, &ivar, left))
    }

    /// `HashElements.left_by`: the hash holding `left` as the element
    /// `receiver` reads.
    pub(crate) fn hash_element_left_by(
        &mut self,
        ctx: Context,
        receiver: &Tree,
        left: TypeId,
    ) -> Res<Context> {
        let element = self.element_of(&ctx, receiver)?.ok_or("an element read")?;
        let record = self
            .hash_record_of(&ctx, &element.ivar)
            .ok_or("the hash's record")?;
        let fields = self.fields(record);
        let required = fields
            .get(&element.key)
            .is_some_and(|(_, required)| required);
        let record = self.build_record(&fields.with(&element.key, left, required));
        let ctx = self.with_hash_record(ctx, &element.ivar, record);
        let env = match ctx.env.pure_call(receiver).map(|call| call.node.clone()) {
            Some(node) => ctx.env.refine_types(&[], &[], &[(node, left)]),
            None => ctx.env.invalidate_pure_node(receiver),
        };
        Ok(ctx.with_env(env))
    }

    /// `HashElements.on_class`: `[class, ivar, key, element]` for a call
    /// on another class object that hands back what a memo of it holds
    /// under a literal key, as the env knows that class, where its hash
    /// follows what is done to it.
    pub(crate) fn hash_element_on_class(
        &mut self,
        ctx: &Context,
        node: &Tree,
    ) -> Res<Option<ClassElement>> {
        let Some(singleton) = self.other_class_receiver(ctx, node) else {
            return Ok(None);
        };
        let Some(method_name) = sym(node.children.get(1)) else {
            return Ok(None);
        };
        let Some(element) = self
            .resolved_body(&singleton, true, &method_name)
            .and_then(|(_, body)| body.hands_back_element)
        else {
            return Ok(None);
        };
        let arguments = arguments_of(node);
        let Some(key) = arguments
            .get(element.index)
            .and_then(|argument| self.literal_symbol(self.element_key_type(argument)))
        else {
            return Ok(None);
        };
        let memo = element.memo.as_str().to_string();
        let Some(ivar) = self.tracked_hash_named(ctx, &singleton, &memo)? else {
            return Ok(None);
        };
        let Some(held) = class_ivar(ctx, &singleton, &ivar) else {
            return Ok(None);
        };
        let Some(record) = self.hash_record_in(held) else {
            return Ok(None);
        };
        let Some((value, _)) = self.fields(record).get(&key) else {
            return Ok(None);
        };
        let Some(state) = crate::types::state_in(&self.builder.factory.steep, value) else {
            return Ok(None);
        };
        let back = self.builder.factory.steep.kids(state)[0];
        if !self.keeps_elements(ctx, &singleton, Some(&memo), &ivar, back, Some(held))? {
            return Ok(None);
        }
        Ok(Some(ClassElement {
            singleton,
            ivar,
            key,
            state,
        }))
    }

    /// `HashElements.left_on_class`: the env with the element `on_class`
    /// found left holding `left`.
    pub(crate) fn hash_element_left_on_class(
        &mut self,
        ctx: Context,
        found: &ClassElement,
        left: TypeId,
    ) -> Res<Context> {
        let held = class_ivar(&ctx, &found.singleton, &found.ivar).ok_or("the class's hash")?;
        let record = self.hash_record_in(held).ok_or("the hash's record")?;
        let fields = self.fields(record);
        let required = fields.get(&found.key).is_some_and(|(_, required)| required);
        let record = self.build_record(&fields.with(&found.key, left, required));
        let value = self.held_with(held, record);
        Ok(with_class_ivar(
            ctx,
            &found.singleton,
            &found.ivar,
            Some(value),
        ))
    }

    /// The class object a call is made on by its constant, where that is
    /// not `self`.
    pub(crate) fn other_class_receiver(&self, ctx: &Context, node: &Tree) -> Option<String> {
        let receiver = node
            .node(0)
            .filter(|r| node.kind == "send" && r.kind == "const")?;
        let ty = self.typing.borrow().type_of(receiver)?;
        let steep = &self.builder.factory.steep;
        (steep.kind(ty) == steep.k.singleton && ty != ctx.self_type())
            .then(|| steep.types.text(steep.atom(ty)).to_string())
    }

    /// `HashElements.record_of`: the record of the hash memo `ivar`
    /// holds: itself, or the one the object it holds keeps
    /// (`ForwardedHash`).
    pub(crate) fn hash_record_of(&mut self, ctx: &Context, ivar: &str) -> Option<TypeId> {
        let held = ctx.env.name(ivar)?;
        self.hash_record_in(held)
    }

    pub(crate) fn hash_record_in(&mut self, held: TypeId) -> Option<TypeId> {
        let steep = &self.builder.factory.steep;
        if steep.kind(held) == steep.k.record {
            return Some(held);
        }
        self.forwarded_record(held)
    }

    fn with_hash_record(&mut self, ctx: Context, ivar: &str, record: TypeId) -> Context {
        let held = ctx.env.name(ivar);
        let value = match held {
            Some(held) => self.held_with(held, record),
            None => record,
        };
        let env = ctx.env.refine_types(&[], &[(ivar.to_string(), value)], &[]);
        ctx.with_env(env)
    }

    /// `HashElements.held_with`: what an ivar holding `held` holds with
    /// `record` as its hash.
    pub(crate) fn held_with(&mut self, held: TypeId, record: TypeId) -> TypeId {
        let steep = &self.builder.factory.steep;
        let Some(state) = crate::types::state_in(steep, held) else {
            return record;
        };
        let back = steep.kids(state)[0];
        let class = self.atom_text(back);
        let Some(nested) = self.forwarded_nested(&class) else {
            return record;
        };
        let steep = &self.builder.factory.steep;
        let mut ivars = crate::types::state_ivars(steep, state);
        match ivars.iter_mut().find(|(name, _)| name == nested.as_str()) {
            Some(slot) => slot.1 = record,
            None => ivars.push((nested.as_str().to_string(), record)),
        }
        crate::types::object_state(&mut self.builder.factory.steep, back, None, ivars)
    }

    /// `HashElements.stored`: the record a store leaves where the value is
    /// an object `Klass.new` builds, with nothing handed to it, as that
    /// object starts out.
    pub(crate) fn hash_element_stored(
        &mut self,
        ctx: &Context,
        receiver: &Tree,
        record: TypeId,
        ivar: &str,
        arguments: &[&Tree],
    ) -> Res<Option<(TypeId, TypeId)>> {
        let [key_node, value] = arguments else {
            return Ok(None);
        };
        if !crate::constructor_bindings::helpers::fresh_object(value) {
            return Ok(None);
        }
        let (Some(key), Some(built)) = (
            self.element_key_type(key_node),
            self.element_key_type(value),
        ) else {
            return Ok(None);
        };
        let steep = &self.builder.factory.steep;
        let instance =
            crate::types::state_in(steep, built).map_or(built, |state| steep.kids(state)[0]);
        let Some(key) = self.literal_symbol(Some(key)) else {
            return Ok(None);
        };
        let steep = &self.builder.factory.steep;
        if steep.kind(instance) != steep.k.name_instance {
            return Ok(None);
        }
        let Some(singleton) = self.singleton_self(ctx) else {
            return Ok(None);
        };
        let memo = memo_name(Some(receiver));
        let held = ctx.env.name(ivar);
        if !self.keeps_elements(ctx, &singleton, memo.as_deref(), ivar, instance, held)? {
            return Ok(None);
        }
        let Some(state) = self.fresh_object_state(ctx, instance)? else {
            return Ok(None);
        };
        let fields = self.fields(record).with(&key, state, true);
        let record = self.build_record(&fields);
        Ok(Some((state, record)))
    }

    /// `HashElements.handed_back`: a call of a method whose every returned
    /// value is an element of one memo answers what its own check
    /// returned.
    fn hash_element_handed_back(
        &mut self,
        ctx: &Context,
        node: &Tree,
        return_type: TypeId,
    ) -> Res<Option<TypeId>> {
        let steep = &self.builder.factory.steep;
        let Some(state) = crate::types::state_in(steep, return_type) else {
            return Ok(None);
        };
        let back = steep.kids(state)[0];
        let Some(singleton) = self.singleton_self(ctx) else {
            return Ok(None);
        };
        if node.kind != "send" || !on_self(node) {
            return Ok(None);
        }
        let Some(method_name) = sym(node.children.get(1)) else {
            return Ok(None);
        };
        let Some(memo) = self.handing_back(&singleton, &method_name, &BTreeSet::new()) else {
            return Ok(None);
        };
        let Some(ivar) = self.tracked_hash_named(ctx, &singleton, &memo)? else {
            return Ok(None);
        };
        let held = ctx.env.name(&ivar);
        let keeps = self.keeps_elements(ctx, &singleton, Some(&memo), &ivar, back, held)?;
        Ok(keeps.then_some(return_type))
    }

    /// `HashElements.handing_back`: the memo every value `method_name`
    /// returns is an element of.
    fn handing_back(
        &mut self,
        singleton: &str,
        method_name: &str,
        visiting: &BTreeSet<String>,
    ) -> Option<String> {
        if visiting.contains(method_name) {
            return None;
        }
        let (_, body) = self.resolved_body(singleton, true, method_name)?;
        if let Some(element) = &body.hands_back_element {
            return Some(element.memo.as_str().to_string());
        }
        let (memo, calls) = body.hands_back_elements.clone()?;
        let mut deeper = visiting.clone();
        deeper.insert(method_name.to_string());
        let mut memos: Vec<String> = memo.iter().map(|m| m.as_str().to_string()).collect();
        for name in &calls {
            let found = self.handing_back(singleton, name.as_str(), &deeper)?;
            memos.push(found);
        }
        memos.dedup();
        let mut unique: Vec<String> = Vec::new();
        for memo in memos {
            if !unique.contains(&memo) {
                unique.push(memo);
            }
        }
        match unique.as_slice() {
            [one] => Some(one.clone()),
            _ => None,
        }
    }

    /// `HashElements.element_of`: `[memo, ivar, key]` for the element
    /// `node` reads: `memo[:key]` on `self`, or a call of a method that
    /// hands back what a memo holds under one of its arguments.
    fn element_of(&mut self, ctx: &Context, node: &Tree) -> Res<Option<Element>> {
        let Some(singleton) = self.singleton_self(ctx) else {
            return Ok(None);
        };
        if node.kind != "send" {
            return Ok(None);
        }
        let Some(method_name) = sym(node.children.get(1)) else {
            return Ok(None);
        };
        let arguments = arguments_of(node);
        let read_memo = (method_name == "[]" && arguments.len() == 1)
            .then(|| memo_name(node.node(0)))
            .flatten();
        let (memo, key, builds) = if let Some(memo) = read_memo {
            (
                memo,
                self.literal_symbol(self.element_key_type(arguments[0])),
                Builds::No,
            )
        } else if on_self(node) {
            let Some(element) = self
                .resolved_body(&singleton, true, &method_name)
                .and_then(|(_, body)| body.hands_back_element)
            else {
                return Ok(None);
            };
            let key = if arguments.len() > element.index {
                self.literal_symbol(self.element_key_type(arguments[element.index]))
            } else if positional(&arguments) {
                match &element.omitted {
                    Some(DefaultType::Literal(atom)) if atom.starts_with("y:") => {
                        Some(atom.clone())
                    }
                    _ => None,
                }
            } else {
                None
            };
            (element.memo.as_str().to_string(), key, element.builds)
        } else {
            return Ok(None);
        };
        let Some(key) = key else { return Ok(None) };
        let Some(ivar) = self.tracked_hash_named(ctx, &singleton, &memo)? else {
            return Ok(None);
        };
        Ok(Some(Element {
            memo,
            ivar,
            key,
            builds,
        }))
    }

    fn missing_element(&mut self, ctx: &Context, ivar: &str, key: &str) -> bool {
        let steep = &self.builder.factory.steep;
        if ctx
            .env
            .name(ivar)
            .is_some_and(|held| steep.kind(held) == steep.k.nil)
        {
            return true;
        }
        self.hash_record_of(ctx, ivar)
            .is_some_and(|record| self.fields(record).get(key).is_none())
    }

    fn element_built_here(&mut self, ctx: &Context, node: &Tree, builds: &Builds) -> bool {
        if *builds != Builds::BySelf {
            return true;
        }
        let Some(singleton) = self.singleton_self(ctx) else {
            return false;
        };
        let Some(method_name) = sym(node.children.get(1)) else {
            return false;
        };
        self.resolved_body(&singleton, true, &method_name)
            .is_some_and(|(owner, _)| self.built_here(ctx, &owner, None))
    }

    fn built_element(&mut self, ctx: &Context, return_type: TypeId) -> Res<Option<TypeId>> {
        let steep = &self.builder.factory.steep;
        let instance = crate::types::state_in(steep, return_type)
            .map_or(return_type, |state| steep.kids(state)[0]);
        if steep.kind(instance) != steep.k.name_instance {
            return Ok(None);
        }
        self.fresh_object_state(ctx, instance)
    }

    fn held_element(&mut self, ctx: &Context, ivar: &str, key: &str) -> Option<TypeId> {
        let record = self.hash_record_of(ctx, ivar)?;
        let (value, _) = self.fields(record).get(key)?;
        crate::types::state_in(&self.builder.factory.steep, value)
    }

    /// `HashElements.keeps?`: every use of the memo and of its ivar stores
    /// into the hash, asks about its keys or reads an element whose every
    /// use is kept.
    fn keeps_elements(
        &mut self,
        ctx: &Context,
        singleton: &str,
        memo: Option<&str>,
        ivar: &str,
        instance: TypeId,
        held: Option<TypeId>,
    ) -> Res<bool> {
        let class = self.atom_text(instance);
        for name in memo.into_iter().chain([ivar]) {
            for usage in self.uses_on(ctx, name, singleton, true)? {
                let kind = usage.kind.as_ref().map_or("", Sym::as_str);
                if kind == "escape" || kind == "yielded" || !usage.element_calls.is_empty() {
                    return Ok(false);
                }
                let called = usage.called.as_ref().map_or("", Sym::as_str);
                if !KEY_READS.contains(&called) {
                    if !(KEY_QUERIES.contains(&called)
                        || self.forwarded_store_of_held(held, called))
                    {
                        return Ok(false);
                    }
                    continue;
                }
                for element_use in usage.value.as_deref().unwrap_or_default() {
                    if !self.element_use_kept(
                        ctx,
                        singleton,
                        memo,
                        &class,
                        element_use,
                        true,
                        &BTreeSet::new(),
                    )? {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    /// `HashElements.forwarded_store?`.
    fn forwarded_store_of_held(&mut self, held: Option<TypeId>, method_name: &str) -> bool {
        let Some(held) = held else { return false };
        let steep = &self.builder.factory.steep;
        let Some(state) = crate::types::state_in(steep, held) else {
            return false;
        };
        let back = self.atom_text(steep.kids(state)[0]);
        let Some(nested) = self.forwarded_nested(&back) else {
            return false;
        };
        self.forwarded_store(&back, &nested, method_name).is_some()
    }

    /// `HashElements.element_use_kept?`: a call that changes an element is
    /// followed on `memo[:key]` itself, in a statement of a class body, or
    /// on a method that hands it back by key; any other only where it
    /// reads.
    #[allow(clippy::too_many_arguments)]
    fn element_use_kept(
        &mut self,
        ctx: &Context,
        singleton: &str,
        memo: Option<&str>,
        instance: &str,
        usage: &Use,
        followed: bool,
        visiting: &BTreeSet<String>,
    ) -> Res<bool> {
        if let Some(forwarder) = &usage.forwarded_by {
            let forwarder = forwarder.as_str();
            if visiting.contains(forwarder) {
                return Ok(true);
            }
            let by_key = self
                .resolved_body(singleton, true, forwarder)
                .and_then(|(_, body)| body.hands_back_element)
                .map(|element| element.memo.as_str().to_string())
                .as_deref()
                == memo;
            let mut deeper = visiting.clone();
            deeper.insert(forwarder.to_string());
            for forwarded in self.uses_on(ctx, forwarder, singleton, true)? {
                if !self.element_use_kept(
                    ctx,
                    singleton,
                    memo,
                    instance,
                    &forwarded,
                    followed && by_key,
                    &deeper,
                )? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        let kind = usage.kind.as_ref().map_or("", Sym::as_str);
        let called = usage.called.clone().unwrap_or_else(|| Sym::new(""));
        if kind == "yielded" {
            return Ok(followed && self.bindings.borrow().replayed_everywhere(&called));
        }
        if kind == "escape" || !usage.element_calls.is_empty() {
            return Ok(false);
        }
        let Some(effect) = self.method_effect(ctx, instance, called.as_str(), &[])? else {
            return Ok(false);
        };
        Ok(effect.reads_only || (followed && kind == "statement"))
    }

    /// `ClassMemos.remembered_as`: the memo `receiver` called left holding
    /// `left`. The memo call is pure, and a second one is answered from the
    /// cache.
    pub(crate) fn remembered_as(
        &self,
        ctx: Context,
        receiver: &Tree,
        ivar: &str,
        left: TypeId,
    ) -> Context {
        let env = ctx.env.refine_types(&[], &[(ivar.to_string(), left)], &[]);
        let env = match env.pure_call(receiver).map(|call| Rc::clone(&call.node)) {
            Some(node) => env.refine_types(&[], &[], &[(node, left)]),
            None => env.invalidate_pure_node(receiver),
        };
        ctx.with_env(env)
    }
}
