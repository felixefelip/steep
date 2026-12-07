//! `ObjectStates::ClassMemos.after_class_call`: what a call made in a
//! class body leaves the class's memos holding. A memo still `nil` that the
//! call may run (`may_set?`), a hash memo it may store into (`may_store?`)
//! and a memo whose object a method it reaches yields to a block move to
//! what the call's own check left them, or their declared type. No call's
//! check is recorded with its receiver's contents (`exit_of` answers nil
//! with no specializations), so what is left is what the env holds where
//! the call keeps every ivar as it was, and the declaration otherwise.

use std::cell::RefCell;
use std::collections::BTreeSet;

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::construction::{CallKind, CallRecord, Construction, Context};
use crate::constructor_bindings::canon::Sym;
use crate::constructor_bindings::registry::{
    ConstructorBindingRegistry, Owners, Reaching, StoringClosure,
};
use crate::constructor_bindings::{Body, Use};
use crate::held_records::elsewhere;

/// `ClassStates::Reach`: the methods a call runs on its receiver, and
/// whether one of them may observe `self` beyond them.
pub(crate) struct Reach {
    pub(crate) methods: BTreeSet<String>,
    pub(crate) observes_self: bool,
    /// The ivars the bodies read, write or answer.
    pub(crate) ivars: BTreeSet<String>,
}

pub(crate) fn typed(call: Option<&CallRecord>) -> Option<&CallRecord> {
    call.filter(|call| call.kind == CallKind::Typed)
}

/// `ReflectionIntrinsics::ENTRIES`' keys.
pub(crate) const REFLECTIONS: &[&str] = &[
    "::Class#allocate",
    "::Module#equal?",
    "::Class.new",
    "::Kernel#singleton_class",
    "::Module#singleton_class?",
    "::Module#instance_method",
    "::Module#public_instance_method",
    "::Kernel#method",
    "::Method#parameters",
    "::UnboundMethod#parameters",
    "::Module#name",
    "::Module#to_s",
    "::Module#const_set",
    "::Module#private_constant",
    "::Module#const_get",
    "::Kernel#respond_to?",
];

/// `MethodIdentity.key` of an error call: its one decl name.
pub(crate) fn sole_key(decl_names: &[String]) -> Option<String> {
    let mut keys: Vec<String> = decl_names
        .iter()
        .map(|name| format!("::{}", name.trim_start_matches("::")))
        .collect();
    keys.dedup();
    (keys.len() == 1).then(|| keys.remove(0))
}

/// Whether `key`, a `Type#method` name, is a core class's.
fn core_key(key: &str) -> bool {
    let owner = key.rsplit_once(['#', '.']).map_or(key, |(owner, _)| owner);
    crate::literal_method_registry::core_class(owner.trim_start_matches("::"))
}

impl Construction<'_, '_> {
    /// The class-body half of `after_call`: `ClassMemos.after_class_call`,
    /// skipped for a call not reaching `self` that only builds an object
    /// (`builds_only?`).
    pub(crate) fn class_call_moved(
        &mut self,
        ctx: Context,
        node: &Tree,
        reaches_self: bool,
        on_self: bool,
        exit: Option<&[(String, TypeId)]>,
    ) -> Res<Context> {
        if ctx.method.is_some() {
            return Ok(ctx);
        }
        let steep = &self.builder.factory.steep;
        if steep.kind(ctx.self_type()) != steep.k.singleton {
            return Ok(ctx);
        }
        let call = self.typing.borrow().call_of(node).cloned();
        if !reaches_self && self.builds_only(call.as_ref()) {
            return Ok(ctx);
        }
        let reach = if reaches_self {
            Some(self.class_reach(&ctx, call.as_ref()))
        } else {
            None
        };
        self.after_class_call(ctx, node, call.as_ref(), reach, reaches_self, on_self, exit)
    }

    #[allow(clippy::too_many_arguments)]
    fn after_class_call(
        &mut self,
        ctx: Context,
        node: &Tree,
        call: Option<&CallRecord>,
        reach: Option<Reach>,
        reaches_self: bool,
        on_self: bool,
        exit: Option<&[(String, TypeId)]>,
    ) -> Res<Context> {
        let steep = &self.builder.factory.steep;
        let singleton = steep.types.text(steep.atom(ctx.self_type())).to_string();
        let hands_self = reaches_self && !on_self;
        let mut moved: Vec<(String, TypeId)> = Vec::new();
        for (ivar, ty) in self.memo_values(&ctx)? {
            let steep = &self.builder.factory.steep;
            let changes = if steep.kind(ty) == steep.k.nil {
                self.may_set(&ctx, &singleton, call, &ivar, reach.as_ref(), hands_self)?
            } else {
                self.hash_held(&ctx, &singleton, &ivar, ty)?
                    && self.may_store(&ctx, &singleton, call, &ivar, ty)?
            };
            if changes {
                moved.push((ivar, ty));
            }
        }
        let mut more = match &reach {
            Some(reach) => self.yielded_memos(&ctx, &singleton, &reach.methods)?,
            None => Vec::new(),
        };
        more.extend(self.yielded_elsewhere(&ctx, &singleton, call)?);
        for (ivar, ty) in more {
            match moved.iter_mut().find(|(name, _)| *name == ivar) {
                Some(slot) => slot.1 = ty,
                None => moved.push((ivar, ty)),
            }
        }
        if moved.is_empty() {
            return Ok(ctx);
        }
        let recorded = match (exit, typed(call)) {
            (Some(exit), _) => Some(exit.to_vec()),
            (None, Some(_)) => self.class_exit_of(&ctx, node, &singleton)?,
            _ => None,
        };
        let any = self.base_of(|k| k.any);
        let refined: Vec<(String, TypeId)> = moved
            .into_iter()
            .map(|(ivar, _)| {
                let left = match &recorded {
                    Some(recorded) => recorded
                        .iter()
                        .find(|(name, _)| *name == ivar)
                        .map(|&(_, ty)| ty)
                        .or_else(|| ctx.env.declared_ivar(&ivar)),
                    None => ctx.env.declared_ivar(&ivar),
                };
                (ivar, left.unwrap_or(any))
            })
            .collect();
        let env = ctx
            .env
            .invalidate_self_pure_calls()
            .refine_types(&[], &refined, &[]);
        Ok(ctx.with_env(env))
    }

    /// `self_exit_or_unchanged` answering the env's own ivars: the call
    /// evaluates a string that only defines methods, is a `super` reaching
    /// a core class's `initialize`, or reaches no ivar: a core method
    /// `LiteralIntrinsics` keys as independent of `self`, or a method of
    /// `self` whose effect only reads. The collection and reflection tables
    /// are not ported.
    pub(crate) fn keeps_ivars(
        &mut self,
        ctx: &Context,
        node: &Tree,
        call: Option<&CallRecord>,
        on_self: bool,
    ) -> Res<bool> {
        let Some(call) = call else { return Ok(false) };
        if self.defines_only(node) {
            return Ok(true);
        }
        if node.kind == "super"
            && call.kind == CallKind::Typed
            && call.method_name == "initialize"
            && call.decl_names.iter().all(|name| core_key(name))
        {
            return Ok(true);
        }
        let resolved =
            matches!(call.kind, CallKind::Typed | CallKind::Error) && !call.decls.is_empty();
        if !resolved {
            return Ok(false);
        }
        let key = call.key.clone().or_else(|| sole_key(&call.decl_names));
        let receiver = self.reflection_receiver_of(ctx, key.as_deref(), call.receiver_type);
        if !on_self {
            let handed = ctx.self_type();
            return Ok(key.as_deref().is_some_and(|key| {
                crate::reflection::reaches_no_ivar(
                    &mut self.builder.factory,
                    self.registry,
                    key,
                    receiver,
                    Some(handed),
                )
            }));
        }
        let mut keys: Vec<String> = call
            .decl_names
            .iter()
            .map(|name| match name.starts_with("::") {
                true => name.clone(),
                false => format!("::{name}"),
            })
            .collect();
        keys.sort();
        keys.dedup();
        let reaches_no_ivar = self.array_elements_only(&keys)
            || (call.kind == CallKind::Typed && self.hash_elements_only(ctx, &keys))
            || (key.as_deref() == Some("::Class#allocate") && !self.allocate_folds(ctx, call))
            || key.as_deref().is_some_and(|key| {
                crate::reflection::reaches_no_ivar(
                    &mut self.builder.factory,
                    self.registry,
                    key,
                    receiver,
                    None,
                )
            })
            || key.as_deref().is_some_and(|key| self.self_independent(key));
        if reaches_no_ivar {
            return Ok(true);
        }
        self.only_reads_self(ctx, &call.method_name)
    }

    /// `Evals.defines_only?`: a string `class_eval` whose text the call
    /// site fixes and only defines methods.
    fn defines_only(&mut self, node: &Tree) -> bool {
        if node.kind != "send" {
            return false;
        }
        let name = crate::local_assignments::sym(node.children.get(1));
        if !matches!(name.as_deref(), Some("class_eval" | "module_eval")) {
            return false;
        }
        let receiver_named = match node.node(0) {
            None => true,
            Some(receiver) if receiver.kind == "self" => true,
            Some(receiver) => {
                let ty = self.typing.borrow().type_of(receiver);
                ty.is_some_and(|ty| self.is_kind(ty, |k| k.singleton))
            }
        };
        let Some(argument) = node.node(2) else {
            return false;
        };
        if !receiver_named || matches!(argument.kind, "block_pass" | "splat") {
            return false;
        }
        let Some(ty) = self.typing.borrow().type_of(argument) else {
            return false;
        };
        let steep = &self.builder.factory.steep;
        if steep.kind(ty) != steep.k.literal {
            return false;
        }
        let Some(text) = steep.types.text(steep.atom(ty)).strip_prefix("s:") else {
            return false;
        };
        let source = crate::literal::unescape(text);
        match steep_syntax::parse(&source, "(eval)") {
            Ok(None) => true,
            Ok(Some(tree)) => {
                let statements: Vec<&Tree> = match tree.kind {
                    "begin" => tree
                        .children
                        .iter()
                        .filter_map(|child| match child {
                            steep_syntax::Child::Node(node) => Some(node),
                            _ => None,
                        })
                        .collect(),
                    _ => vec![&tree],
                };
                statements
                    .iter()
                    .all(|statement| matches!(statement.kind, "def" | "defs"))
            }
            Err(_) => false,
        }
    }

    /// `ArrayMutation.elements_only?`.
    fn array_elements_only(&self, keys: &[String]) -> bool {
        let allowed: Vec<&str> = crate::object_states::ARRAY_READS
            .iter()
            .chain(crate::array_mutation::IN_PLACE)
            .copied()
            .chain(["::Array#concat", crate::array_mutation::DELETE])
            .collect();
        self.only(keys, &allowed)
    }

    /// `HashMutation.elements_only?`: on a hash whose class gives it no
    /// `default`.
    fn hash_elements_only(&mut self, ctx: &Context, keys: &[String]) -> bool {
        let allowed: Vec<&str> = crate::record_fold::KEY_READ
            .iter()
            .chain(crate::record_fold::KEY_QUERY)
            .chain(crate::record_fold::STORES)
            .copied()
            .chain([
                "::Hash#fetch",
                "::Hash#size",
                "::Hash#length",
                "::Hash#empty?",
            ])
            .collect();
        if !self.only(keys, &allowed) {
            return false;
        }
        let self_type = ctx.self_type();
        let steep = &self.builder.factory.steep;
        let singleton = steep.kind(self_type) == steep.k.singleton;
        let name = steep.types.text(steep.atom(self_type)).to_string();
        self.resolved_body(&name, singleton, "default").is_none()
    }

    /// `ReflectionIntrinsics.fold` of `allocate` answering an instance: on
    /// `self`, of the class `self` is.
    fn allocate_folds(&mut self, ctx: &Context, call: &CallRecord) -> bool {
        let receiver = if self.is_kind(call.receiver_type, |k| k.self_type) {
            ctx.self_type()
        } else {
            call.receiver_type
        };
        let key = "::Class#allocate";
        crate::reflection::open(&mut self.builder.factory, self.registry, key, receiver)
            && crate::reflection::fold(
                &mut self.builder.factory,
                self.descendants,
                self.registry,
                key,
                receiver,
                &[],
            )
            .is_some()
    }

    /// `ReflectionIntrinsics.receiver_of`: `self` as the call fixes it, the
    /// class itself for `allocate`, and the class or any subclass for a
    /// constant read or written on it.
    fn reflection_receiver_of(&mut self, ctx: &Context, key: Option<&str>, ty: TypeId) -> TypeId {
        if !self.is_kind(ty, |k| k.self_type) {
            return ty;
        }
        if let Some(exact) = self.exact_self(ctx) {
            return exact;
        }
        match key {
            Some("::Class#allocate") => ctx.self_type(),
            Some("::Module#const_get" | "::Module#const_set") => {
                crate::reflection::self_and_descendants(
                    &mut self.builder.factory,
                    self.descendants,
                    ctx.self_type(),
                )
                .unwrap_or(ty)
            }
            _ => ty,
        }
    }

    /// `MethodEffects.of(constr, constr.self_type, method_name)&.reads_only`.
    fn only_reads_self(&mut self, ctx: &Context, method_name: &str) -> Res<bool> {
        let self_type = ctx.self_type();
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(self_type);
        if kind != steep.k.name_instance && kind != steep.k.singleton {
            return Ok(false);
        }
        let singleton = kind == steep.k.singleton;
        let name = steep.types.text(steep.atom(self_type)).to_string();
        Ok(self
            .method_effect_on(ctx, &name, singleton, method_name, &[])?
            .is_some_and(|effect| effect.reads_only))
    }

    /// `ClassMemos.builds_only?`: `Klass.new` whose `initialize` chain makes
    /// no call and no `yield`.
    pub(crate) fn builds_only(&mut self, call: Option<&CallRecord>) -> bool {
        let Some(call) = typed(call).filter(|call| call.initializes) else {
            return false;
        };
        let steep = &self.builder.factory.steep;
        let instance = crate::types::state_in(steep, call.return_type)
            .map_or(call.return_type, |state| steep.kids(state)[0]);
        if steep.kind(instance) != steep.k.name_instance {
            return false;
        }
        let name = steep.types.text(steep.atom(instance)).to_string();
        let Some(chain) = self.initialize_chain(&name) else {
            return false;
        };
        chain
            .iter()
            .all(|(_, body)| body.as_ref().is_none_or(|body| !body.calls))
    }

    /// `ClassStates.reach`.
    pub(crate) fn class_reach(&mut self, ctx: &Context, call: Option<&CallRecord>) -> Reach {
        let mut reach = Reach {
            methods: BTreeSet::new(),
            observes_self: false,
            ivars: BTreeSet::new(),
        };
        let Some(call) = typed(call) else {
            return reach;
        };
        let steep = &self.builder.factory.steep;
        let mut receiver = call.receiver_type;
        if steep.kind(receiver) == steep.k.self_type {
            receiver = ctx.self_type();
        }
        if let Some(state) = crate::types::state_in(steep, receiver) {
            receiver = steep.kids(state)[0];
        }
        if steep.kind(receiver) == steep.k.literal {
            receiver = self.builder.literal_back_type(receiver);
        }
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(receiver);
        if kind != steep.k.singleton && kind != steep.k.name_instance {
            return reach;
        }
        let name = steep.types.text(steep.atom(receiver)).to_string();
        let singleton = kind == steep.k.singleton;
        reach.methods.insert(call.method_name.clone());
        if let Some((owner, body)) = self.resolved_body(&name, singleton, &call.method_name) {
            self.visit_reach(&name, singleton, &owner, &body, &mut reach);
        }
        reach
    }

    fn visit_reach(
        &mut self,
        name: &str,
        singleton: bool,
        owner: &str,
        body: &Body,
        reach: &mut Reach,
    ) {
        reach.ivars.extend(
            body.ivars
                .iter()
                .flatten()
                .map(|ivar| ivar.as_str().to_string()),
        );
        reach
            .ivars
            .extend(body.writes.iter().map(|ivar| ivar.as_str().to_string()));
        reach
            .ivars
            .extend(body.returns.iter().map(|ivar| ivar.as_str().to_string()));
        reach.observes_self |= body.exposes_self;
        for sent in &body.self_sends {
            if !reach.methods.insert(sent.as_str().to_string()) {
                continue;
            }
            let callee = self.resolved_body(name, singleton, sent.as_str());
            let sent_owner = callee.as_ref().map(|(owner, _)| owner.as_str());
            if self.overridden(name, singleton, owner, sent.as_str(), sent_owner) {
                reach.observes_self = true;
            }
            match &callee {
                Some((sent_owner, callee)) => {
                    self.visit_reach(name, singleton, sent_owner, callee, reach)
                }
                None => reach.observes_self = true,
            }
        }
    }

    /// `ClassStates.overridden?`: `sent`, called on `self` in a method
    /// `owner` defines, runs another body on the receiver than on `owner`.
    fn overridden(
        &mut self,
        receiver: &str,
        singleton: bool,
        owner: &str,
        sent: &str,
        sent_owner: Option<&str>,
    ) -> bool {
        if owner == receiver {
            return false;
        }
        let env = self.builder.factory.builder.env();
        if !env.contains_class(owner) {
            return false;
        }
        let on_class = singleton && !env.is_module(owner);
        let on_owner = self.resolved_body(owner, on_class, sent);
        on_owner.as_ref().map(|(owner, _)| owner.as_str()) != sent_owner
    }

    /// `ClassMemos.may_set?`.
    pub(crate) fn may_set(
        &mut self,
        ctx: &Context,
        singleton: &str,
        call: Option<&CallRecord>,
        ivar: &str,
        reach: Option<&Reach>,
        hands_self: bool,
    ) -> Res<bool> {
        let Some(call) = typed(call) else {
            return Ok(true);
        };
        if hands_self || reach.is_some_and(|reach| reach.observes_self) {
            return Ok(true);
        }
        for (held, owner, method_name) in self.value_memos(ctx, singleton)? {
            if held.as_str() != ivar {
                continue;
            }
            if owner.is_none() {
                return Ok(true);
            }
            let closure = self.with_closures(ctx, |registry, reaching, in_place| {
                registry.running_closure(&method_name, reaching, in_place)
            })?;
            if self.closure_runs(call, closure.as_ref()) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `ClassMemos.may_store?`.
    pub(crate) fn may_store(
        &mut self,
        ctx: &Context,
        singleton: &str,
        call: Option<&CallRecord>,
        ivar: &str,
        ty: TypeId,
    ) -> Res<bool> {
        let Some(call) = typed(call) else {
            return Ok(true);
        };
        for (held, _, method_name) in self.value_memos(ctx, singleton)? {
            if held.as_str() != ivar {
                continue;
            }
            let closure = self.storing_closure(ctx, &held, &method_name, ty)?;
            if self.closure_runs(call, closure.as_ref()) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `ClassMemos.may_yield?`.
    pub(crate) fn may_yield(
        &mut self,
        ctx: &Context,
        singleton: &str,
        call: Option<&CallRecord>,
        ivar: &str,
    ) -> Res<bool> {
        let Some(call) = typed(call) else {
            return Ok(true);
        };
        for (held, _, method_name) in self.value_memos(ctx, singleton)? {
            if held.as_str() != ivar {
                continue;
            }
            let yielders: Vec<Sym> = self
                .bindings
                .borrow()
                .uses_of(method_name.as_str())
                .iter()
                .filter(|usage| {
                    usage
                        .kind
                        .as_ref()
                        .is_some_and(|kind| kind.as_str() == "yielded")
                })
                .filter_map(|usage| usage.called.clone())
                .collect();
            for called in yielders {
                let closure = self.with_closures(ctx, |registry, reaching, in_place| {
                    registry.running_closure(&called, reaching, in_place)
                })?;
                if self.closure_runs(call, closure.as_ref()) {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// `ClassMemos.storing_closure`.
    fn storing_closure(
        &mut self,
        ctx: &Context,
        ivar: &Sym,
        method_name: &Sym,
        ty: TypeId,
    ) -> Res<Option<StoringClosure>> {
        let steep = &self.builder.factory.steep;
        let nested = match crate::types::state_in(steep, ty) {
            Some(state) => {
                let back = steep.kids(state)[0];
                let instance = steep.types.text(steep.atom(back)).to_string();
                self.forwarded_nested(&instance)
            }
            None => None,
        };
        self.with_closures(ctx, |registry, reaching, in_place| match nested {
            Some(_) => registry.forwarded_storing_closure(ivar, reaching, in_place),
            None => registry.storing_closure(method_name, ivar, reaching, in_place),
        })
    }

    /// `ClassMemos.closure_runs?`.
    pub(crate) fn closure_runs(
        &mut self,
        call: &CallRecord,
        closure: Option<&StoringClosure>,
    ) -> bool {
        let Some(closure) = closure else { return true };
        if closure
            .methods
            .iter()
            .any(|name| name.as_str() == call.method_name)
            || (closure.constructs && call.method_name == "new")
        {
            return true;
        }
        closure
            .methods
            .iter()
            .any(|name| self.called_implicitly(name.as_str()))
    }

    /// Runs `run` on the registry with `ClassMemos.reaching` and
    /// `in_place`: a call reaches the owners of a method unless its receiver
    /// can be none of them (`Receivers.reaches?`), and its blocks run in
    /// place where each runs where it is written (`BlockRun.runs_in_place?`).
    /// A block not asked about yet is answered once the run is done, and
    /// the run made again.
    pub(crate) fn with_closures<R>(
        &mut self,
        ctx: &Context,
        mut run: impl FnMut(&mut ConstructorBindingRegistry, Reaching<'_>, &dyn Fn(&Use) -> bool) -> R,
    ) -> Res<R> {
        loop {
            let (result, unknown) = self.closures_once(ctx, &mut run)?;
            if unknown.is_empty() {
                return Ok(result);
            }
            for (site, method_name) in unknown {
                let answer = self.runs_in_place(ctx, &site, &method_name)?;
                self.specializations
                    .in_place
                    .borrow_mut()
                    .insert((site, method_name), answer);
            }
        }
    }

    fn closures_once<R>(
        &mut self,
        ctx: &Context,
        run: &mut impl FnMut(&mut ConstructorBindingRegistry, Reaching<'_>, &dyn Fn(&Use) -> bool) -> R,
    ) -> Res<(R, BTreeSet<(String, String)>)> {
        let bindings = self.bindings;
        let typing = self.typing;
        let underscore_casts = self.underscore_casts;
        let postconditions = self.postconditions;
        let specializations = self.specializations;
        let builder = RefCell::new(&mut *self.builder);
        let failed: RefCell<Option<String>> = RefCell::new(None);
        let unknown: RefCell<BTreeSet<(String, String)>> = RefCell::new(BTreeSet::new());
        let reaching = |usage: &Use, owners: &Owners| {
            owners.is_empty()
                || owners.iter().any(|(class_name, singleton)| {
                    let target = format!("::{}", class_name.trim_start_matches("::"));
                    let mut builder = builder.borrow_mut();
                    match elsewhere(
                        &mut builder,
                        typing,
                        postconditions,
                        specializations,
                        underscore_casts,
                        ctx,
                        usage,
                        &target,
                        *singleton,
                    ) {
                        Ok(elsewhere) => !elsewhere,
                        Err(error) => {
                            failed.borrow_mut().get_or_insert(error);
                            true
                        }
                    }
                })
        };
        let in_place = |usage: &Use| {
            let Some((_, blocks)) = usage.blocks.as_ref() else {
                return true;
            };
            let known = specializations.in_place.borrow();
            blocks.iter().all(|(site, method_name)| {
                let key = (site.clone(), method_name.as_str().to_string());
                match known.get(&key) {
                    Some(&answer) => answer,
                    None => {
                        unknown.borrow_mut().insert(key);
                        false
                    }
                }
            })
        };
        let result = run(&mut bindings.borrow_mut(), &reaching, &in_place);
        match failed.into_inner() {
            Some(error) => Err(error),
            None => Ok((result, unknown.into_inner())),
        }
    }

    /// `BlockRun.runs_in_place?`: the call at `site` runs its block where it
    /// is written, by the type its receiver has there.
    fn runs_in_place(&mut self, ctx: &Context, site: &str, method_name: &str) -> Res<bool> {
        let Some(ty) = self
            .specializations
            .receiver_type(site, &mut self.builder.factory)?
        else {
            return Ok(false);
        };
        let keys = self.method_keys(ctx, ty, method_name, true)?;
        let in_place = !keys.is_empty()
            && keys.iter().all(|key| {
                crate::built::RUNS_IN_PLACE.contains(&key.as_str())
                    || (self
                        .registry
                        .entry_open(crate::literal_method_registry::ITERATION, key)
                        && crate::iterations::intrinsic(key).is_some())
            });
        Ok(in_place || self.runs_once(ty, method_name))
    }

    /// `ClassMemos.yielded_memos`: the memos holding an object that a method
    /// the call reaches yields.
    fn yielded_memos(
        &mut self,
        ctx: &Context,
        singleton: &str,
        reached: &BTreeSet<String>,
    ) -> Res<Vec<(String, TypeId)>> {
        let mut memos = Vec::new();
        for (ivar, _, method_name) in self.value_memos(ctx, singleton)? {
            let Some(ty) = self.held_state(ctx, ivar.as_str()) else {
                continue;
            };
            let bindings = self.bindings.borrow();
            let yields = bindings.uses_of(method_name.as_str()).iter().any(|usage| {
                usage
                    .kind
                    .as_ref()
                    .is_some_and(|kind| kind.as_str() == "yielded")
                    && usage
                        .called
                        .as_ref()
                        .is_some_and(|called| reached.contains(called.as_str()))
            });
            if yields {
                memos.push((ivar.as_str().to_string(), ty));
            }
        }
        Ok(memos)
    }

    /// `ClassMemos.yielded_elsewhere`.
    fn yielded_elsewhere(
        &mut self,
        ctx: &Context,
        singleton: &str,
        call: Option<&CallRecord>,
    ) -> Res<Vec<(String, TypeId)>> {
        let mut memos = Vec::new();
        for (ivar, _, _) in self.value_memos(ctx, singleton)? {
            let Some(ty) = self.held_state(ctx, ivar.as_str()) else {
                continue;
            };
            if self.may_yield(ctx, singleton, call, ivar.as_str())? {
                memos.push((ivar.as_str().to_string(), ty));
            }
        }
        Ok(memos)
    }

    fn held_state(&self, ctx: &Context, ivar: &str) -> Option<TypeId> {
        let ty = ctx.env.name(ivar)?;
        crate::types::state_in(&self.builder.factory.steep, ty).map(|_| ty)
    }
}
