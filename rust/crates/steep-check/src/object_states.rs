//! `ObjectStates.after_call`, for what a call on values with no object
//! state of their own reaches: `Aliases.followed` (which runs the method
//! context's `HeldIvars`), `HashMutation.handed_back` (a record a local holds
//! and hands to a call is no longer known) and `HashMutation.answer_taken`.
//! Branches that need a type the port does not have yet answer
//! `UNSUPPORTED`.

use std::rc::Rc;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{Construction, Context, UNSUPPORTED};
use crate::held_locals::HeldLocals;
use crate::local_assignments::sym;
use crate::method_context::{without_decided_branches, HeldIvars, MethodAnalyses, MethodContext};

pub(crate) const READS: &[&str] = &[
    "::Hash#[]",
    "::Hash#key?",
    "::Hash#has_key?",
    "::Hash#include?",
    "::Hash#member?",
    "::Hash#size",
    "::Hash#length",
    "::Hash#empty?",
    "::Hash#any?",
    "::Hash#keys",
    "::Hash#values",
    "::Hash#==",
    "::Hash#eql?",
    "::Hash#hash",
    "::Hash#inspect",
    "::Hash#to_s",
    "::Hash#fetch",
    "::Hash#dig",
    "::Hash#values_at",
    "::Hash#fetch_values",
    "::Hash#key",
    "::Hash#to_a",
    "::Hash#merge",
    "::Hash#except",
    "::Hash#slice",
    "::Hash#compact",
    "::Hash#select",
    "::Hash#reject",
    "::Hash#transform_values",
    "::Enumerable#count",
    "::Enumerable#none?",
    "::Enumerable#all?",
    "::Enumerable#find",
    "::Enumerable#map",
    "::Enumerable#filter_map",
    "::Kernel#!~",
    "::Kernel#class",
    "::Kernel#clone",
    "::Kernel#dup",
    "::Kernel#frozen?",
    "::Kernel#instance_of?",
    "::Kernel#is_a?",
    "::Kernel#itself",
    "::Kernel#kind_of?",
    "::Kernel#nil?",
    "::Kernel#object_id",
    "::Kernel#respond_to?",
    "::BasicObject#!",
    "::BasicObject#!=",
    "::BasicObject#equal?",
    "::BasicObject#__id__",
];
/// `CollectionMutation::OBJECT_READS`.
pub(crate) const OBJECT_READS: &[&str] = &[
    "::Kernel#!~",
    "::Kernel#class",
    "::Kernel#clone",
    "::Kernel#dup",
    "::Kernel#frozen?",
    "::Kernel#instance_of?",
    "::Kernel#is_a?",
    "::Kernel#itself",
    "::Kernel#kind_of?",
    "::Kernel#nil?",
    "::Kernel#object_id",
    "::Kernel#respond_to?",
    "::BasicObject#!",
    "::BasicObject#!=",
    "::BasicObject#equal?",
    "::BasicObject#__id__",
];

/// `ArrayMutation::ENTRIES`' keys: reads that answer no element.
pub(crate) const ARRAY_READS: &[&str] = &[
    "::Array#<=>",
    "::Array#==",
    "::Array#all?",
    "::Array#any?",
    "::Array#count",
    "::Array#empty?",
    "::Array#eql?",
    "::Array#hash",
    "::Array#include?",
    "::Array#inspect",
    "::Array#intersect?",
    "::Array#join",
    "::Array#length",
    "::Array#none?",
    "::Array#size",
    "::Array#to_s",
    "::Array#+",
    "::Array#-",
    "::Array#&",
    "::Array#|",
    "::Array#flatten",
    "::Kernel#!~",
    "::Kernel#class",
    "::Kernel#clone",
    "::Kernel#dup",
    "::Kernel#frozen?",
    "::Kernel#instance_of?",
    "::Kernel#is_a?",
    "::Kernel#itself",
    "::Kernel#kind_of?",
    "::Kernel#nil?",
    "::Kernel#object_id",
    "::Kernel#respond_to?",
    "::BasicObject#!",
    "::BasicObject#!=",
    "::BasicObject#equal?",
    "::BasicObject#__id__",
];

pub(crate) const WRITES: &[&str] = &[
    "::Hash#[]=",
    "::Hash#store",
    "::Hash#clear",
    "::Hash#delete",
];

impl Construction<'_, '_> {
    /// The analyses of the method context's body, memoized per file.
    pub(crate) fn analyses(&self, method: &MethodContext) -> Rc<MethodAnalyses> {
        let mut cache = self.source.analyses.borrow_mut();
        cache
            .entry(method.node)
            .or_insert_with(|| Rc::new(MethodAnalyses::of(method.def_node())))
            .clone()
    }

    /// `HeldIvar.reader_ivar(constr, self_type, name)`: the ivar an attribute
    /// reader of `self` reads. An unknown class raises, as `build_instance`
    /// does; any other RBS error answers nothing.
    fn reader_ivar(&mut self, ctx: &Context, name: &str) -> Res<Option<String>> {
        self.reader_ivar_on(ctx.self_type(), name)
    }

    fn reader_ivar_on(&mut self, self_type: TypeId, name: &str) -> Res<Option<String>> {
        let steep = &self.builder.factory.steep;
        if steep.kind(self_type) != steep.k.name_instance {
            return Ok(None);
        }
        let class = steep.types.text(steep.atom(self_type)).to_string();
        if !self.builder.factory.builder.env().contains_class(&class)
            && self
                .builder
                .factory
                .builder
                .env()
                .normalize_module_name(&class)
                .is_none()
        {
            return Err(format!("Unknown name for build_instance: {class}"));
        }
        let Ok(definition) = self
            .builder
            .factory
            .builder
            .build_instance(&class.as_str().into())
        else {
            return Ok(None);
        };
        let Some(method) = definition.method(name) else {
            return Ok(None);
        };
        let ivars: Option<Vec<Option<String>>> = method
            .defs()
            .iter()
            .map(|def| def.attr_ivar().map(|ivar| ivar.map(|n| n.to_string())))
            .collect();
        if let Some(ivars) = ivars {
            let mut unique: Vec<Option<String>> = Vec::new();
            for ivar in ivars {
                if !unique.contains(&ivar) {
                    unique.push(ivar);
                }
            }
            if unique.len() == 1 {
                return Ok(unique.remove(0));
            }
        }
        Ok(self
            .resolved_body(&class, false, name)
            .and_then(|(_, body)| body.returns)
            .map(|ivar| ivar.as_str().to_string()))
    }

    /// `method_context.held_ivars`, memoized once built; a build that
    /// raises is tried again, as Ruby's `||=` does.
    pub(crate) fn held_ivars(
        &mut self,
        ctx: &Context,
        method: &MethodContext,
    ) -> Res<Rc<HeldIvars>> {
        self.held_ivars_on(ctx.self_type(), method)
    }

    pub(crate) fn held_ivars_on(
        &mut self,
        self_type: TypeId,
        method: &MethodContext,
    ) -> Res<Rc<HeldIvars>> {
        if let Some(held) = self.source.held_ivars.borrow().get(&method.node) {
            return Ok(held.clone());
        }
        let def_node = method.def_node();
        let taken = sym(def_node.children.first())
            .is_some_and(|name| self.bindings.borrow().answer_taken(&name));
        let mut reader = |name: &str| self.reader_ivar_on(self_type, name);
        let held = Rc::new(HeldIvars::of(def_node, &mut reader, taken)?);
        self.source
            .held_ivars
            .borrow_mut()
            .insert(method.node, held.clone());
        Ok(held)
    }

    /// `ObjectStates.held_value?`.
    pub(crate) fn held_value(&mut self, ctx: &Context, node: &Tree) -> Res<bool> {
        let Some(method) = ctx.method.clone() else {
            return Ok(false);
        };
        if self.analyses(&method).held_locals.held_value(node) {
            return Ok(true);
        }
        Ok(self.held_ivars(ctx, &method)?.held_value(node))
    }

    /// `Aliases.followed?`.
    pub(crate) fn followed(&mut self, ctx: &Context, node: &Tree) -> Res<bool> {
        let Some(method) = ctx.method.clone() else {
            return Ok(false);
        };
        if self.held_value(ctx, node)? {
            return Ok(true);
        }
        let uses = &self.analyses(&method).value_uses;
        Ok(uses.receiver(node) || uses.argument(node) || uses.left(node))
    }

    /// `ObjectStates.after_call`, for the parts that reach values with no
    /// object state.
    pub(crate) fn after_call(
        &mut self,
        ctx: Context,
        node: &Tree,
        receiver: Option<&Tree>,
        receiver_type: TypeId,
        arguments: &[&Tree],
    ) -> Res<Context> {
        let frame_reader = self.frame_reader(&ctx, node)?;
        let reaches_self = self.reaches_self(&ctx, receiver, arguments, frame_reader);
        let ctx = if reaches_self {
            ctx
        } else {
            self.block_run_after(ctx, node, receiver_type)?
        };
        let ctx = match receiver {
            Some(receiver) => {
                self.left_holding_state(ctx, node, receiver, receiver_type, arguments)?
            }
            None => ctx,
        };
        let ctx = match receiver.filter(|_| matches!(node.kind, "send" | "csend")) {
            Some(receiver) => {
                let method_name = sym(node.children.get(1)).unwrap_or_default();
                self.remembered_after(ctx, receiver, receiver_type, &method_name, arguments, node)?
            }
            None => ctx,
        };
        let on_self = self.on_self(&ctx, receiver, frame_reader);
        let exit = if reaches_self {
            self.self_exit_or_unchanged(&ctx, node, on_self)?
        } else {
            None
        };
        let ctx = if reaches_self {
            let ctx = self.self_moved(ctx, exit.as_deref())?;
            self.held_ivars_moved(ctx, exit.as_deref())?
        } else {
            ctx
        };
        let ctx = self.class_call_moved(ctx, node, reaches_self, on_self, exit.as_deref())?;
        let handed = self.handed_classes(&ctx, arguments);
        let ctx = self.class_states_moved(ctx, node, receiver_type, &handed)?;
        let ctx = self.class_states_after_call(ctx);
        let call = self
            .typing
            .borrow()
            .call_of(node)
            .map(|call| call.return_type);
        let answer = match call {
            Some(return_type) if self.followed(&ctx, node)? => Some(return_type),
            _ => None,
        };
        let ctx = self.named_by(ctx, node, arguments);
        let ctx = self.handed_on(ctx, arguments, answer)?;
        let ctx = self.handed_back(ctx, node, arguments)?;
        self.answer_taken(ctx, node)
    }

    /// The variable a call is made on, where it holds an object's state,
    /// left holding what the call leaves of it (`ObjectStates.left`). No
    /// method effect is recorded (`MethodEffects.of` answers nil with no
    /// postconditions), so the state left is `settled`.
    fn left_holding_state(
        &mut self,
        ctx: Context,
        node: &Tree,
        receiver: &Tree,
        receiver_type: TypeId,
        arguments: &[&Tree],
    ) -> Res<Context> {
        let variable = match receiver.kind {
            "lvar" => sym(receiver.children.first()).map(|name| (name, false)),
            "ivar" => sym(receiver.children.first()).map(|name| (name, true)),
            "send"
                if receiver.children.len() == 2
                    && receiver.node(0).is_none_or(|r| r.kind == "self") =>
            {
                let name = sym(receiver.children.get(1)).ok_or("a reader's name")?;
                self.reader_ivar(&ctx, &name)?.map(|ivar| (ivar, true))
            }
            _ => None,
        };
        let method_name = if matches!(node.kind, "send" | "csend") {
            sym(node.children.get(1)).unwrap_or_default()
        } else {
            String::new()
        };
        let Some((name, ivar)) = variable else {
            if !crate::aliases::labeled(&self.builder.factory.steep, receiver_type) {
                return Ok(ctx);
            }
            let left = self.state_left(&ctx, receiver_type, None, &method_name, arguments, node)?;
            let left =
                crate::aliases::relabeled(&mut self.builder.factory.steep, receiver_type, left);
            return Ok(self.aliases_spread(ctx, left));
        };
        if !self.holds_state(receiver_type) {
            return Ok(ctx);
        }
        let current = ctx.env.name(&name);
        let left = self.state_left(&ctx, receiver_type, current, &method_name, arguments, node)?;
        let left = crate::aliases::relabeled(&mut self.builder.factory.steep, receiver_type, left);
        let left = if self.returned_self_aliased(&ctx, node, receiver_type, &method_name)? {
            self.settled(&ctx, left)?
        } else {
            left
        };
        let ctx = self.refine_held_variable(ctx, &name, ivar, current, left);
        Ok(self.aliases_spread(ctx, left))
    }

    /// `ReturnedSelf.aliased?`: a call that may answer the object it is
    /// made on gives that object a second name wherever its value is taken.
    fn returned_self_aliased(
        &mut self,
        ctx: &Context,
        node: &Tree,
        receiver_type: TypeId,
        method_name: &str,
    ) -> Res<bool> {
        const COMPARISONS: &[&str] = &["==", "!=", "<=", ">=", "==="];
        if method_name.ends_with('=') && !COMPARISONS.contains(&method_name) {
            return Ok(false);
        }
        if let Some(method) = ctx.method.clone() {
            if self.analyses(&method).value_uses.left(node) {
                return Ok(false);
            }
        }
        let steep = &self.builder.factory.steep;
        let members: Vec<TypeId> = if steep.kind(receiver_type) == steep.k.union {
            steep.kids(receiver_type).to_vec()
        } else {
            vec![receiver_type]
        };
        for member in members {
            let steep = &self.builder.factory.steep;
            let Some(state) = crate::types::state_in(steep, member) else {
                continue;
            };
            let back = steep.kids(state)[0];
            if self.may_return_self(back, method_name, &[]) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `ReturnedSelf.may_return_self?`: its body returns `self`, a value
    /// this does not follow, or calls on `self` a method that may. One with
    /// no body to read may.
    fn may_return_self(
        &mut self,
        instance: TypeId,
        method_name: &str,
        visiting: &[String],
    ) -> bool {
        let (class, singleton) = {
            let steep = &self.builder.factory.steep;
            (
                steep.types.text(steep.atom(instance)).to_string(),
                steep.kind(instance) == steep.k.singleton,
            )
        };
        let Some((_, body)) = self.resolved_body(&class, singleton, method_name) else {
            return true;
        };
        if body.returns_self {
            return true;
        }
        let mut deeper = visiting.to_vec();
        deeper.push(method_name.to_string());
        body.returned_sends.iter().any(|name| {
            !visiting.iter().any(|v| v == name.as_str())
                && self.may_return_self(instance, name.as_str(), &deeper)
        })
    }

    /// `HeldIvar.refine_variable`: the local or the ivar of `self` a call
    /// was made on, holding `left`.
    pub(crate) fn refine_held_variable(
        &mut self,
        ctx: Context,
        name: &str,
        ivar: bool,
        current: Option<TypeId>,
        left: TypeId,
    ) -> Context {
        let name = name.to_string();
        if !ivar {
            return refine_local(ctx, &name, left, &mut self.builder.factory.steep);
        }
        if current.is_some_and(|c| self.builder.factory.steep.same(c, left)) {
            return ctx;
        }
        let mut env = ctx.env.invalidate_variable(&name);
        let self_calls: Vec<Tree> = env
            .pure_calls
            .iter()
            .filter(|call| {
                matches!(call.node.kind, "send" | "csend")
                    && call.node.node(0).is_none_or(|r| r.kind == "self")
            })
            .map(|call| (*call.node).clone())
            .collect();
        for call in &self_calls {
            env = env.invalidate_pure_node(call);
        }
        let env = env
            .invalidate_self_pure_calls()
            .refine_types(&[], &[(name, left)], &[]);
        ctx.with_env(env)
    }

    /// `ObjectStates.settled`: each state reduced to the ivars that hold
    /// under any name: a value nothing can change, or a hash or array the
    /// project only reads, in an ivar nothing but `initialize` writes.
    pub(crate) fn settled(&mut self, ctx: &Context, ty: TypeId) -> Res<TypeId> {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.object_state {
            let back = steep.kids(ty)[0];
            if self.postconditions.is_empty() || steep.kind(back) != steep.k.name_instance {
                return Ok(back);
            }
            let instance = steep.types.text(steep.atom(back)).to_string();
            let mut kept = Vec::new();
            for (ivar, value) in crate::types::state_ivars(steep, ty) {
                if !self.never_rewritten(ctx, &instance, &ivar)? {
                    continue;
                }
                let value = self.flatten(value);
                if self.fixed(value) {
                    kept.push((ivar, value));
                } else if let Some(held) = self.held_unfollowed(ctx, &instance, &ivar, value)? {
                    kept.push((ivar, held));
                }
            }
            return Ok(crate::types::object_state(
                &mut self.builder.factory.steep,
                back,
                None,
                kept,
            ));
        }
        if kind == steep.k.union || kind == steep.k.intersection {
            let members = steep.kids(ty).to_vec();
            let mut settled = Vec::new();
            for &member in &members {
                settled.push(self.settled(ctx, member)?);
            }
            if settled == members {
                return Ok(ty);
            }
            let steep = &mut self.builder.factory.steep;
            return Ok(if kind == steep.k.union {
                steep.union(&settled)
            } else {
                steep.intersection(&settled)
            });
        }
        Ok(ty)
    }

    /// `HashMutation.held(followed: false) || ArrayMutation.held` of a value
    /// that may change.
    fn held_unfollowed(
        &mut self,
        ctx: &Context,
        instance: &str,
        ivar: &str,
        value: TypeId,
    ) -> Res<Option<TypeId>> {
        if let Some(held) = self.mutation_held(ctx, instance, ivar, value, false)? {
            return Ok(Some(held));
        }
        if self.fold_tuple(value) && self.array_read_everywhere(ctx, instance, ivar)? {
            return Ok(Some(value));
        }
        Ok(None)
    }

    /// `LiteralIntrinsics.fold_value?` of a tuple.
    pub(crate) fn fold_tuple(&self, ty: TypeId) -> bool {
        fn fold_value(steep: &crate::types::Steep, ty: TypeId) -> bool {
            let kind = steep.kind(ty);
            kind == steep.k.literal
                || kind == steep.k.regexp_literal
                || kind == steep.k.nil
                || (kind == steep.k.tuple && steep.kids(ty).iter().all(|&e| fold_value(steep, e)))
        }
        let steep = &self.builder.factory.steep;
        steep.kind(ty) == steep.k.tuple && fold_value(steep, ty)
    }

    /// `ArrayMutation.read_everywhere?`: every method an instance may run
    /// once built only reads the ivar's array.
    pub(crate) fn array_read_everywhere(
        &mut self,
        ctx: &Context,
        instance: &str,
        ivar: &str,
    ) -> Res<bool> {
        let Some(ancestors) = self.builder.factory.builder.ancestor_chain(instance, false) else {
            return Ok(false);
        };
        for (ancestor, _) in ancestors {
            let bodies = self.bindings.borrow().possible_bodies(&ancestor);
            for (name, bodies) in bodies {
                if self.built_only(ctx, instance, name.as_str())? {
                    continue;
                }
                for body in &bodies {
                    if !self.array_body_reads(ctx, instance, ivar, name.as_str(), body.as_ref())? {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    /// `ArrayMutation.body_reads?`.
    fn array_body_reads(
        &mut self,
        ctx: &Context,
        instance: &str,
        ivar: &str,
        name: &str,
        body: Option<&crate::constructor_bindings::Body>,
    ) -> Res<bool> {
        let Some(body) = body else { return Ok(false) };
        if body.returns.as_ref().is_some_and(|r| r.as_str() == ivar) {
            if !self.bindings.borrow().used_name(name) {
                return Ok(false);
            }
            let uses = self.uses_on(ctx, name, instance, false)?;
            return Ok(uses.iter().all(|usage| self.array_reading_use(usage)));
        }
        if body.handed.iter().any(|h| h.as_str() == ivar)
            || body.writes.iter().any(|w| w.as_str() == ivar)
        {
            return Ok(false);
        }
        let own = body
            .ivar_uses
            .iter()
            .find(|(n, _)| n.as_str() == ivar)
            .map(|(_, uses)| uses.clone());
        Ok(own
            .unwrap_or_default()
            .iter()
            .all(|usage| self.array_reading_use(usage)))
    }

    /// `ArrayMutation.reading_use?`.
    fn array_reading_use(&self, usage: &crate::constructor_bindings::Use) -> bool {
        let kind = usage.kind.as_ref().map_or("", |k| k.as_str());
        if matches!(kind, "escape" | "yielded") || !usage.element_calls.is_empty() {
            return false;
        }
        let called = usage.called.as_ref().map_or("", |c| c.as_str());
        if called == "*" {
            return true;
        }
        let suffix = format!("#{called}");
        let keys: Vec<&&str> = ARRAY_READS
            .iter()
            .filter(|key| key.ends_with(&suffix))
            .collect();
        !keys.is_empty() && keys.iter().all(|key| !self.registry.blocked(key))
    }

    /// `ObjectStates.never_rewritten?`: no method of `instance` or of its
    /// ancestors but one that runs only while it is built writes `ivar`, as
    /// `may_write` says; an ivar the class does not declare is not known.
    pub(crate) fn never_rewritten(
        &mut self,
        ctx: &Context,
        instance: &str,
        ivar: &str,
    ) -> Res<bool> {
        if self.postconditions.is_empty() || !self.declared_ivar(instance, ivar) {
            return Ok(false);
        }
        let Some(ancestors) = self.builder.factory.builder.ancestor_chain(instance, false) else {
            return Ok(false);
        };
        for (ancestor, _) in ancestors {
            for method in self.postconditions.may_write_methods(&ancestor, ivar) {
                if !self.built_only(ctx, instance, &method)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// `ObjectStates.holds_state?`.
    fn holds_state(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        crate::types::state_in(steep, ty).is_some()
            || (steep.kind(ty) == steep.k.union
                && steep
                    .kids(ty)
                    .iter()
                    .any(|&m| crate::types::state_in(steep, m).is_some()))
    }

    /// `ObjectStates.left` with no method effect: each state `settled`,
    /// with the markers the variable held kept beside it.
    fn state_left(
        &mut self,
        ctx: &Context,
        ty: TypeId,
        current: Option<TypeId>,
        method_name: &str,
        arguments: &[&Tree],
        node: &Tree,
    ) -> Res<TypeId> {
        let steep = &self.builder.factory.steep;
        if steep.kind(ty) == steep.k.union {
            let members = steep.kids(ty).to_vec();
            let mut left = Vec::new();
            for member in members {
                left.push(self.state_left(ctx, member, current, method_name, arguments, node)?);
            }
            return Ok(self.builder.factory.steep.union(&left));
        }
        let Some(state) = crate::types::state_in(steep, ty) else {
            return Ok(ty);
        };
        let back = steep.kids(state)[0];
        let changed = self.changed(ctx, state, method_name, arguments, node)?;
        let markers = current.map_or_else(Vec::new, |current| self.markers_beside(current, back));
        if markers.is_empty() {
            return Ok(changed);
        }
        let mut members = vec![changed];
        members.extend(markers);
        Ok(self.builder.factory.steep.intersection(&members))
    }

    /// The markers `current` holds beside an object of the class `back`,
    /// those every object it may be has.
    fn markers_beside(&self, current: TypeId, back: TypeId) -> Vec<TypeId> {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(current);
        if kind == steep.k.union {
            let mut each = steep
                .kids(current)
                .iter()
                .map(|&member| self.markers_beside(member, back));
            let first = each.next().unwrap_or_default();
            return each.fold(first, |kept, markers| {
                kept.into_iter().filter(|m| markers.contains(m)).collect()
            });
        }
        if kind != steep.k.intersection {
            return Vec::new();
        }
        let objects = [steep.k.object_state, steep.k.union];
        steep
            .kids(current)
            .iter()
            .copied()
            .filter(|&m| !objects.contains(&steep.kind(m)) && m != back)
            .collect()
    }

    /// `Yields.frame_reader`: a call without a receiver to
    /// `Kernel#block_given?`, which reads the frame rather than `self`,
    /// unless the project replaced it.
    pub(crate) fn frame_reader(&mut self, ctx: &Context, node: &Tree) -> Res<bool> {
        const BLOCK_GIVEN: &str = "::Kernel#block_given?";
        if node.kind != "send" || node.node(0).is_some() {
            return Ok(false);
        }
        let name = crate::construction::sym(node.children.get(1)).ok_or("method name")?;
        let self_type = ctx.self_type();
        let keys = self.method_keys(ctx, self_type, &name, true)?;
        Ok(keys == [BLOCK_GIVEN] && !self.registry.blocked(BLOCK_GIVEN))
    }

    /// `ObjectStates.self_exit_or_unchanged`: `self_exit`, or every ivar as
    /// it stands where the call leaves them all as they were.
    fn self_exit_or_unchanged(
        &mut self,
        ctx: &Context,
        node: &Tree,
        on_self: bool,
    ) -> Res<Option<Vec<(String, TypeId)>>> {
        if let Some(exit) = self.self_exit(ctx, node, on_self)? {
            return Ok(Some(exit));
        }
        let call = self.typing.borrow().call_of(node).cloned();
        if !self.keeps_ivars(ctx, node, call.as_ref(), on_self)? {
            return Ok(None);
        }
        Ok(Some(
            ctx.env
                .ivars
                .iter()
                .map(|(name, &ty)| (name.clone(), ty))
                .collect(),
        ))
    }

    /// `ObjectStates.self_moved`: a call on `self`, or one handed `self`,
    /// from a body checked under its receiver's contents leaves them as that
    /// call's own check left them, and where nothing says so, keeps only
    /// what no call can change.
    fn self_moved(&mut self, ctx: Context, exit: Option<&[(String, TypeId)]>) -> Res<Context> {
        let Some(method) = ctx.method.clone() else {
            return Ok(ctx);
        };
        let Some(arguments) = self.specialization_arguments(method.def_node()) else {
            return Ok(ctx);
        };
        let env = ctx.env.clone();
        let mut held: Vec<String> = self
            .exit_left_values(&env, &arguments)
            .into_iter()
            .map(|(ivar, _)| ivar)
            .collect();
        for (ivar, _) in &arguments.self_ivars {
            if !held.contains(ivar) {
                held.push(ivar.clone());
            }
        }
        let left: Vec<(String, TypeId)> = match exit {
            Some(exit) => exit.to_vec(),
            None => {
                let self_type = ctx.self_type();
                let singleton = {
                    let steep = &self.builder.factory.steep;
                    (steep.kind(self_type) == steep.k.singleton)
                        .then(|| steep.types.text(steep.atom(self_type)).to_string())
                };
                let mut kept = Vec::new();
                for ivar in &held {
                    let Some(ty) = env.name(ivar) else { continue };
                    let steep = &self.builder.factory.steep;
                    if !self.fixed(ty) || crate::types::state_in(steep, ty).is_some() {
                        continue;
                    }
                    if steep.kind(ty) == steep.k.nil {
                        if let Some(singleton) = &singleton {
                            let memo = self
                                .value_memos(&ctx, singleton)?
                                .iter()
                                .any(|(memo, _, _)| memo.as_str() == ivar);
                            if memo {
                                continue;
                            }
                        }
                    }
                    kept.push((ivar.clone(), ty));
                }
                kept
            }
        };
        let mut names = held;
        for (ivar, ty) in &left {
            if !names.contains(ivar) && self.state_value(*ty) {
                names.push(ivar.clone());
            }
        }
        let any = self.base_of(|k| k.any);
        let moved: Vec<(String, TypeId)> = names
            .into_iter()
            .map(|ivar| {
                let ty = left
                    .iter()
                    .find(|(name, _)| *name == ivar)
                    .map(|&(_, ty)| ty)
                    .or_else(|| env.declared_ivar(&ivar))
                    .unwrap_or(any);
                (ivar, ty)
            })
            .collect();
        if moved.is_empty() {
            return Ok(ctx);
        }
        let env = env.refine_types(&[], &moved, &[]);
        Ok(ctx.with_env(env))
    }

    /// `HeldIvar.moved`: a call on `self`, or one handed `self`, leaves the
    /// objects `self`'s ivars hold as its exit says, or as what holds under
    /// any name (`settled`).
    fn held_ivars_moved(
        &mut self,
        ctx: Context,
        exit: Option<&[(String, TypeId)]>,
    ) -> Res<Context> {
        let steep = &self.builder.factory.steep;
        if steep.kind(ctx.self_type()) != steep.k.name_instance {
            return Ok(ctx);
        }
        let held: Vec<(String, TypeId)> = ctx
            .env
            .ivars
            .iter()
            .filter(|(_, &ty)| crate::types::state_in(steep, ty).is_some())
            .map(|(name, &ty)| (name.clone(), ty))
            .collect();
        if held.is_empty() {
            return Ok(ctx);
        }
        if let Some(exit) = exit {
            let mut moved = Vec::new();
            for (ivar, value) in held {
                let left = match exit.iter().find(|(name, _)| *name == ivar) {
                    Some(&(_, left)) => left,
                    None => self.settled(&ctx, value)?,
                };
                moved.push((ivar, left));
            }
            let env = ctx.env.refine_types(&[], &moved, &[]);
            return Ok(ctx.with_env(env));
        }
        let mut moved = Vec::new();
        for (ivar, value) in held {
            moved.push((ivar, self.settled(&ctx, value)?));
        }
        let env = ctx.env.refine_types(&[], &moved, &[]);
        Ok(ctx.with_env(env))
    }

    /// `on_self`: a call made on `self`, written or by its class's name,
    /// and not by a frame reader.
    fn on_self(&mut self, ctx: &Context, receiver: Option<&Tree>, frame_reader: bool) -> bool {
        let self_type = ctx.self_type();
        !frame_reader
            && match receiver {
                None => true,
                Some(r) if r.kind == "self" => true,
                Some(r) if r.kind == "const" => {
                    let const_type = self.typing.borrow().type_of(r);
                    const_type.is_some_and(|t| self.builder.factory.steep.same(t, self_type))
                }
                Some(_) => false,
            }
    }

    /// `on_self || ClassStates.hands_self?`: a call made on `self`, or one
    /// handed it.
    fn reaches_self(
        &mut self,
        ctx: &Context,
        receiver: Option<&Tree>,
        arguments: &[&Tree],
        frame_reader: bool,
    ) -> bool {
        if self.on_self(ctx, receiver, frame_reader) {
            return true;
        }
        let self_type = ctx.self_type();
        let typing = self.typing.borrow();
        let steep = &self.builder.factory.steep;
        let values = arguments.iter().flat_map(|argument| {
            if argument.kind == "kwargs" {
                crate::local_assignments::nodes(argument)
                    .filter(|pair| pair.kind == "pair")
                    .filter_map(|pair| pair.node(1))
                    .collect::<Vec<_>>()
            } else {
                vec![*argument]
            }
        });
        if steep.kind(self_type) == steep.k.singleton {
            let name = steep.atom(self_type);
            return values.into_iter().any(|value| {
                typing.type_of(value).is_some_and(|t| {
                    let t = if steep.kind(t) == steep.k.self_type {
                        self_type
                    } else {
                        t
                    };
                    steep.kind(t) == steep.k.singleton && steep.atom(t) == name
                })
            });
        }
        values.into_iter().any(|value| {
            typing
                .type_of(value)
                .is_some_and(|t| steep.kind(t) == steep.k.self_type)
        })
    }

    /// `BlockRun.after`: a block run on another object leaves each ivar it
    /// changes as one pass left it where the method runs it exactly once
    /// before it returns (`runs_once?`), and as it was or as one pass left it
    /// otherwise.
    fn block_run_after(
        &mut self,
        ctx: Context,
        node: &Tree,
        receiver_type: TypeId,
    ) -> Res<Context> {
        if !matches!(node.kind, "block" | "numblock" | "itblock") || node.node(2).is_none() {
            return Ok(ctx);
        }
        let Some(left) = self.typing.borrow().block_exit_of(node) else {
            return Ok(ctx);
        };
        let rebinds = {
            let typing = self.typing.borrow();
            typing.rebinds(node)
                && typing
                    .call_of(node)
                    .is_some_and(|call| call.kind == crate::construction::CallKind::Typed)
        };
        if rebinds {
            return Ok(ctx);
        }
        let method_name = node.node(0).and_then(|send| sym(send.children.get(1)));
        let once = match (&method_name, node.node(2)) {
            (Some(method_name), Some(body)) if !crate::tap::jumps(body) => {
                self.runs_once(receiver_type, method_name)
            }
            _ => false,
        };
        let entered = ctx.env.clone();
        let nil = self.base_of(|k| k.nil);
        let mut refined = Vec::new();
        for (ivar, &after) in &left.ivars {
            let before = entered.ivars.get(ivar).copied();
            if before.is_some_and(|b| self.builder.factory.steep.same(b, after)) {
                continue;
            }
            if once {
                refined.push((ivar.clone(), after));
                continue;
            }
            let before = before
                .or_else(|| entered.declared_ivar(ivar))
                .unwrap_or(nil);
            let either = self.builder.factory.steep.union(&[before, after]);
            refined.push((ivar.clone(), either));
        }
        if refined.is_empty() {
            return Ok(ctx);
        }
        let env = ctx.env.refine_types(&[], &refined, &[]);
        Ok(ctx.with_env(env))
    }

    /// `BlockRun.runs_once?`: the body the call runs on the receiver's class
    /// runs its block once before it returns (`runs_block`).
    pub(crate) fn runs_once(&mut self, receiver_type: TypeId, method_name: &str) -> bool {
        let steep = &self.builder.factory.steep;
        let receiver = crate::types::state_in(steep, receiver_type)
            .map_or(receiver_type, |state| steep.kids(state)[0]);
        let kind = steep.kind(receiver);
        if kind != steep.k.name_instance && kind != steep.k.singleton {
            return false;
        }
        let name = steep.types.text(steep.atom(receiver)).to_string();
        let singleton = kind == steep.k.singleton;
        let Some((owner, _)) = self.resolved_body(&name, singleton, method_name) else {
            return false;
        };
        self.postconditions
            .lookup_instance(&owner, method_name)
            .is_some_and(|entry| entry.runs_block)
    }

    /// `Constants.named_by`: `const_set` answers the object it was handed,
    /// so a local holding it holds, from here on, the class it now names.
    fn named_by(&mut self, ctx: Context, node: &Tree, arguments: &[&Tree]) -> Context {
        let typing = self.typing.borrow();
        let Some(call) = typing.call_of(node) else {
            return ctx;
        };
        if call.kind != crate::construction::CallKind::Typed
            || call.key.as_deref() != Some("::Module#const_set")
            || !self.is_kind(call.return_type, |k| k.singleton)
        {
            return ctx;
        }
        let returned = call.return_type;
        drop(typing);
        match arguments.get(1).filter(|value| value.kind == "lvar") {
            Some(value) => match sym(value.children.first()) {
                Some(name) => {
                    let env = ctx.env.refine_types(&[(name, returned)], &[], &[]);
                    ctx.with_env(env)
                }
                None => ctx,
            },
            None => ctx,
        }
    }

    /// `HeldIvar.self_ivar`: the ivar of `self` `node` reads, as an `ivar`
    /// or a reader called on `self` with no arguments.
    pub(crate) fn self_ivar(&mut self, ctx: &Context, node: &Tree) -> Res<Option<String>> {
        match node.kind {
            "ivar" => Ok(sym(node.children.first())),
            "send" if node.children.len() == 2 && node.node(0).is_none_or(|r| r.kind == "self") => {
                let name = sym(node.children.get(1)).ok_or("method name")?;
                self.reader_ivar(ctx, &name)
            }
            _ => Ok(None),
        }
    }

    /// `HeldIvar.refine`: `ivar` of `self` holding `ty`. What a call on
    /// `self` answered may have been read off it, so none cached holds.
    pub(crate) fn refine_self_ivar(&mut self, ctx: Context, ivar: &str, ty: TypeId) -> Context {
        let steep = &mut self.builder.factory.steep;
        if ctx
            .env
            .name(ivar)
            .is_some_and(|current| steep.same(current, ty))
        {
            return ctx;
        }
        let node = Tree {
            kind: "ivar",
            children: vec![Child::Sym(ivar.as_bytes().to_vec())],
            loc: None,
        };
        let self_calls: Vec<std::rc::Rc<Tree>> = ctx
            .env
            .pure_calls
            .iter()
            .filter(|call| {
                matches!(call.node.kind, "send" | "csend")
                    && call
                        .node
                        .node(0)
                        .is_none_or(|receiver| receiver.kind == "self")
            })
            .map(|call| call.node.clone())
            .collect();
        let mut env = ctx.env.invalidate_pure_node(&node);
        for call in &self_calls {
            env = env.invalidate_pure_node(call);
        }
        let env =
            env.invalidate_self_pure_calls()
                .refine_types(&[], &[(ivar.to_string(), ty)], &[]);
        ctx.with_env(env)
    }

    /// `HashMutation.held_local?`.
    pub(crate) fn held_local(&mut self, ctx: &Context, method: &MethodContext, name: &str) -> bool {
        let analyses = self.analyses(method);
        let held = &analyses.held_locals;
        if held.held_up_to_its_return(name) || self.decided_held(method, &analyses, name) {
            return true;
        }
        if !held.held_but_for_calls_on_it(name) {
            return false;
        }
        held.calls_on_it(name).iter().all(|&call| {
            // SAFETY: a call node of the method body.
            let call = unsafe { &*call };
            let key = self.called_key(ctx, call);
            let is = |list: &[&str]| key.as_deref().is_some_and(|k| list.contains(&k));
            is(READS) || (held.before_a_call_on_it(call) && is(WRITES))
        })
    }

    /// `held.decided(typing)&.held_up_to_its_return?(name)`.
    fn decided_held(&self, method: &MethodContext, analyses: &MethodAnalyses, name: &str) -> bool {
        let typing = self.typing.borrow();
        let steep = &self.builder.factory.steep;
        let decided = |condition: &Tree| -> Option<usize> {
            let ty = typing.type_of(condition)?;
            let kind = steep.kind(ty);
            if kind == steep.k.nil {
                return Some(2);
            }
            if kind != steep.k.literal {
                return None;
            }
            match steep.types.text(steep.atom(ty)) {
                "b:true" => Some(1),
                "b:false" => Some(2),
                _ => None,
            }
        };
        match without_decided_branches(method.def_node(), &decided) {
            Some(pruned) => {
                HeldLocals::of(&pruned, &analyses.reassigned).held_up_to_its_return(name)
            }
            None => false,
        }
    }

    /// `HashMutation.called_key`.
    fn called_key(&self, ctx: &Context, call: &Tree) -> Option<String> {
        if let Some(receiver) = call.node(0).filter(|r| r.kind == "lvar") {
            let local = sym(receiver.children.first())?;
            if ctx
                .env
                .name(&local)
                .is_some_and(|t| self.is_kind(t, |k| k.record))
            {
                return Some(format!("::Hash#{}", sym(call.children.get(1))?));
            }
        }
        self.typing.borrow().call_key(call)
    }

    /// `HashMutation.followed_local?`, with no specialization running.
    pub(crate) fn followed_local(&mut self, ctx: &Context, name: &str) -> bool {
        let Some(method) = ctx.method.clone() else {
            return false;
        };
        self.held_local(ctx, &method, name)
            && (self.specialization_arguments(method.def_node()).is_some()
                || self.analyses(&method).held_locals.written_hash(name))
    }

    /// `HashMutation.handed_back`: what each record a held local hands to a
    /// call holds once it returns: what the body left its parameter holding,
    /// where it was checked under the record; an unknown hash otherwise.
    fn handed_back(&mut self, ctx: Context, node: &Tree, arguments: &[&Tree]) -> Res<Context> {
        let mut values: Vec<&Tree> = arguments.to_vec();
        let keywords: Vec<&Tree> = match values.pop_if(|a| a.kind == "kwargs") {
            Some(kwargs) => crate::local_assignments::nodes(kwargs).collect(),
            None => Vec::new(),
        };
        let name = sym(node.children.get(1)).unwrap_or_default();
        let dispatched = matches!(name.as_str(), "send" | "__send__" | "public_send")
            && self
                .typing
                .borrow()
                .call_of(node)
                .is_some_and(|call| call.method_name != name);
        if dispatched && !values.is_empty() {
            values.remove(0);
        }
        let mut slots: Vec<(String, &Tree)> = values
            .into_iter()
            .enumerate()
            .map(|(index, argument)| (index.to_string(), argument))
            .collect();
        for pair in keywords {
            if pair.kind != "pair" {
                continue;
            }
            if let (Some(key), Some(value)) = (pair.node(0), pair.node(1)) {
                if key.kind == "sym" {
                    slots.push((sym(key.children.first()).unwrap_or_default(), value));
                }
            }
        }
        let mut handed = Vec::new();
        let mut handed_ivars = Vec::new();
        for (slot, argument) in slots {
            if argument.kind == "ivar" && self.entered_with(&ctx, argument) {
                let ivar = sym(argument.children.first()).ok_or("ivar name")?;
                let held = ctx.env.name(&ivar);
                if held.is_some_and(|ty| self.is_kind(ty, |k| k.record)) {
                    handed_ivars.push((slot, argument));
                }
                continue;
            }
            if argument.kind != "lvar" {
                continue;
            }
            let Some(name) = sym(argument.children.first()) else {
                continue;
            };
            if !self.followed_local(&ctx, &name) {
                continue;
            }
            let Some(method) = ctx.method.clone() else {
                continue;
            };
            if !self.held_local(&ctx, &method, &name) {
                continue;
            }
            let record = self
                .typing
                .borrow()
                .type_of(argument)
                .filter(|&t| self.is_kind(t, |k| k.record));
            if record.is_some() {
                handed.push((slot, name));
            }
        }
        if handed.is_empty() && handed_ivars.is_empty() {
            return Ok(ctx);
        }
        let kept = ctx
            .method
            .clone()
            .and_then(|method| self.analyses(&method).value_uses.kept_in(node, false));
        let taken = match ctx.method.clone() {
            Some(method) => self.analyses(&method).value_uses.taken(node),
            None => true,
        };
        let answers_record = self
            .typing
            .borrow()
            .call_of(node)
            .is_some_and(|call| self.record_in(call.return_type));
        let exits = if kept.is_none() && taken && answers_record {
            None
        } else {
            self.records_exit_of(&ctx, node)?.map(|exit| exit.params)
        };
        let left_in = |slot: &str| -> Res<Option<TypeId>> {
            match exits
                .as_ref()
                .and_then(|params| params.iter().find(|(known, _)| known == slot))
            {
                Some((_, crate::specializations::Value::Type(left))) => Ok(Some(*left)),
                Some((_, crate::specializations::Value::Unrepresentable)) => {
                    Err(format!("{UNSUPPORTED} a closed block in a parameter exit"))
                }
                None => Ok(None),
            }
        };
        let hash = self.untyped_hash();
        let mut ctx = ctx;
        for (slot, argument) in handed_ivars {
            let left = match left_in(&slot)? {
                Some(left) => left,
                None => self.unknown_contents(&ctx, argument),
            };
            ctx = self.refined(ctx, argument, left);
        }
        for (slot, name) in handed {
            let left = left_in(&slot)?;
            let left = match (left, &kept) {
                (Some(left), Some(ivar)) => self.kept_in_ivar(&ctx, ivar, left)?,
                _ => left,
            };
            ctx = refine_local(
                ctx,
                &name,
                left.unwrap_or(hash),
                &mut self.builder.factory.steep,
            );
        }
        Ok(ctx)
    }

    /// `HashMutation.answer_taken`: a call whose answer holds a record and is
    /// taken makes every variable holding a nested record forget it.
    fn answer_taken(&mut self, ctx: Context, node: &Tree) -> Res<Context> {
        if let Some(method) = ctx.method.clone() {
            if !self.analyses(&method).value_uses.taken(node) {
                return Ok(ctx);
            }
        }
        let returns = self.typing.borrow().call_of(node).map(|c| c.return_type);
        let Some(returns) = returns else {
            return Ok(ctx);
        };
        if !self.record_in(returns) {
            return Ok(ctx);
        }
        Ok(self.forgotten(ctx))
    }

    fn record_in(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.record {
            return true;
        }
        (kind == steep.k.union || kind == steep.k.intersection || kind == steep.k.tuple)
            && steep.kids(ty).iter().any(|&t| self.record_in(t))
    }

    pub(crate) fn nested_in(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.record {
            return steep.kids(ty).iter().any(|&field| {
                steep
                    .kids(field)
                    .iter()
                    .any(|&v| steep.kind(v) == steep.k.record)
            });
        }
        if kind == steep.k.object_state {
            return crate::types::state_ivars(steep, ty)
                .iter()
                .any(|&(_, value)| self.nested_in(value));
        }
        (kind == steep.k.union || kind == steep.k.intersection)
            && steep.kids(ty).iter().any(|&t| self.nested_in(t))
    }
}

/// `ObjectStates.refine_local`.
pub(crate) fn refine_local(
    ctx: Context,
    name: &str,
    ty: TypeId,
    steep: &mut crate::types::Steep,
) -> Context {
    if ctx
        .env
        .name(name)
        .is_some_and(|current| steep.same(current, ty))
    {
        return ctx;
    }
    let lvar = Tree {
        kind: "lvar",
        children: vec![Child::Sym(name.as_bytes().to_vec())],
        loc: None,
    };
    let env = ctx
        .env
        .invalidate_pure_node(&lvar)
        .refine_types(&[(name.to_string(), ty)], &[], &[]);
    ctx.with_env(env)
}
