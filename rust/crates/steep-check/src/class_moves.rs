//! `ObjectStates::ClassStates.moved` and `ClassStates.after_call`: what a
//! call leaves of the class states the env knows. No call's check is
//! recorded with its receiver's contents (`exit_of` answers nil with no
//! specializations), so a state a call may change is dropped rather than
//! moved to what the call left.

use std::collections::BTreeSet;
use std::rc::Rc;

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::class_calls::{sole_key, typed};
use crate::construction::{sym, CallKind, CallRecord, Construction, Context, Typing, UNSUPPORTED};
use crate::constructor_bindings::Sym;
use crate::supers::super_call;
use crate::type_env::{ClassState, PureReach};

fn relative(name: &str) -> &str {
    name.trim_start_matches("::")
}

/// `ClassStates.call_arguments`.
fn call_arguments<'t>(typing: &'t Typing, node: &'t Tree) -> Vec<&'t Tree> {
    let skip = match node.kind {
        "block" | "numblock" | "itblock" if super_call(node) => {
            return node
                .node(0)
                .map_or_else(Vec::new, |call| call_arguments(typing, call));
        }
        "zsuper" => {
            return typing
                .explicit_super_of(node)
                .map_or_else(Vec::new, |explicit| call_arguments(typing, explicit));
        }
        "send" | "csend" => 2,
        "super" => 0,
        _ => return Vec::new(),
    };
    node.children
        .iter()
        .skip(skip)
        .filter_map(|child| match child {
            steep_syntax::Child::Node(tree) => Some(tree),
            _ => None,
        })
        .collect()
}

/// `MethodDecl#method_name` read back from `Type#name` / `Type.name`: the
/// relative owner, the method and whether it is a singleton method.
fn decl_method(decl: &str) -> Option<(String, String, bool)> {
    let at = decl.find(['#', '.'])?;
    let (owner, rest) = decl.split_at(at);
    Some((
        relative(owner).to_string(),
        rest[1..].to_string(),
        rest.starts_with('.'),
    ))
}

impl Construction<'_, '_> {
    /// `ClassStates.handed_classes`: the classes handed to a call.
    pub(crate) fn handed_classes(&self, ctx: &Context, arguments: &[&Tree]) -> Vec<String> {
        let typing = self.typing.borrow();
        let steep = &self.builder.factory.steep;
        crate::local_assignments::argument_values(arguments)
            .into_iter()
            .filter_map(|argument| {
                let mut ty = typing.type_of(argument)?;
                if steep.kind(ty) == steep.k.self_type {
                    ty = ctx.self_type();
                }
                (steep.kind(ty) == steep.k.singleton)
                    .then(|| steep.types.text(steep.atom(ty)).to_string())
            })
            .collect()
    }

    /// `ClassStates.moved`.
    pub(crate) fn class_states_moved(
        &mut self,
        ctx: Context,
        node: &Tree,
        receiver_type: TypeId,
        handed: &[String],
    ) -> Res<Context> {
        let states = ctx.env.class_states.clone();
        let receiver = {
            let steep = &self.builder.factory.steep;
            (steep.kind(receiver_type) == steep.k.singleton)
                .then(|| steep.types.text(steep.atom(receiver_type)).to_string())
        };
        let reached = |name: &String| receiver.as_ref() == Some(name) || handed.contains(name);
        let stateful = states.iter().any(|(name, ivars)| {
            let steep = &self.builder.factory.steep;
            reached(name)
                || ivars.iter().any(|&(_, ty)| {
                    let kind = steep.kind(ty);
                    kind == steep.k.record
                        || kind == steep.k.nil
                        || crate::types::state_in(steep, ty).is_some()
                })
        });
        if !stateful {
            return Ok(ctx);
        }
        let call = self.typing.borrow().call_of(node).cloned();
        let mut carried: Option<Vec<String>> = None;
        let mut exit: Option<Option<crate::specializations::Exit>> = None;
        let mut left = indexmap::IndexMap::new();
        for (name, ivars) in &states {
            let kept = if !reached(name) {
                if carried.is_none() {
                    carried = Some(match typed(call.as_ref()) {
                        Some(call) => self.of_call(&ctx, call, node)?,
                        None => Vec::new(),
                    });
                }
                let carried = carried.as_ref().is_some_and(|c| c.contains(name));
                self.stored_through(&ctx, node, name, ivars, call.as_ref(), carried, &mut exit)?
            } else if (receiver.as_ref() == Some(name) && self.builds_only(call.as_ref()))
                || self.reflects_only(
                    &ctx,
                    call.as_ref(),
                    receiver_type,
                    handed.contains(name).then_some(name),
                )
            {
                ivars.clone()
            } else {
                let on_receiver = receiver.as_ref() == Some(name);
                let left_exit = self.exit_left(&ctx, node, &mut exit, name, on_receiver)?;
                let mut moved = self.moved_ivars(&ctx, name, ivars, left_exit)?;
                for (ivar, ty) in ivars {
                    let steep = &self.builder.factory.steep;
                    if steep.kind(*ty) == steep.k.nil && self.kept_unset(&ctx, name, ivar)? {
                        match moved.iter_mut().find(|(held, _)| held == ivar) {
                            Some(slot) => slot.1 = *ty,
                            None => moved.push((ivar.clone(), *ty)),
                        }
                    }
                }
                moved
            };
            left.insert(name.clone(), kept);
        }
        let steep = &mut self.builder.factory.steep;
        let moved: Vec<String> = states
            .iter()
            .filter(|(name, ivars)| !crate::arguments::same_ivars(ivars, &left[*name], steep))
            .map(|(name, _)| name.clone())
            .collect();
        if moved.is_empty() {
            return Ok(ctx);
        }
        let mut env = (*ctx.env).clone();
        env.class_states = left
            .into_iter()
            .filter(|(_, ivars)| !ivars.is_empty())
            .collect();
        self.invalidate_reaching(ctx.with_env(env), &moved)
    }

    /// `CollectionMutation.resolved?(call) && reflects_only?`: a reflection
    /// that reaches no ivar of the class it runs on, nor of `handed`, a
    /// class it was passed.
    fn reflects_only(
        &mut self,
        ctx: &Context,
        call: Option<&CallRecord>,
        receiver_type: TypeId,
        handed: Option<&String>,
    ) -> bool {
        let Some(call) = call else { return false };
        let resolved =
            matches!(call.kind, CallKind::Typed | CallKind::Error) && !call.decls.is_empty();
        let Some(key) = call.key.clone().or_else(|| sole_key(&call.decl_names)) else {
            return false;
        };
        if !resolved {
            return false;
        }
        let receiver = self.reflection_receiver_of(ctx, Some(&key), receiver_type);
        let handed = handed.map(|name| {
            let k = self.builder.factory.steep.k.singleton;
            self.builder.factory.steep.intern(k, name, &[])
        });
        crate::reflection::reaches_no_ivar(
            &mut self.builder.factory,
            self.registry,
            &key,
            receiver,
            handed,
        )
    }

    /// `ClassMemos.stored_through`: an ivar the call may change holds what
    /// its own check left (`exit_left`), where that is still a memo's value,
    /// and is dropped otherwise.
    #[allow(clippy::too_many_arguments)]
    fn stored_through(
        &mut self,
        ctx: &Context,
        node: &Tree,
        singleton: &str,
        ivars: &ClassState,
        call: Option<&CallRecord>,
        carried: bool,
        exit: &mut Option<Option<crate::specializations::Exit>>,
    ) -> Res<ClassState> {
        if !carried {
            return Ok(ivars.clone());
        }
        let mut kept = Vec::new();
        for (ivar, ty) in ivars {
            let unset = {
                let steep = &self.builder.factory.steep;
                steep.kind(*ty) == steep.k.nil
            };
            let held = !unset && self.hash_held(ctx, singleton, ivar, *ty)?;
            let changes = if held {
                self.may_store(ctx, singleton, call, ivar, *ty)?
                    || self.may_rewrite(ctx, singleton, call, ivar)?
            } else if unset {
                self.may_set(ctx, singleton, call, ivar, None, false)?
            } else {
                crate::types::state_in(&self.builder.factory.steep, *ty).is_some()
                    && self.may_yield(ctx, singleton, call, ivar)?
            };
            if !changes || (unset && self.kept_unset(ctx, singleton, ivar)?) {
                kept.push((ivar.clone(), *ty));
                continue;
            }
            let left = self.exit_left(ctx, node, exit, singleton, false)?;
            let Some(value) = left.and_then(|left| {
                left.into_iter()
                    .find(|(name, _)| name == ivar)
                    .map(|(_, value)| value)
            }) else {
                continue;
            };
            let steep = &self.builder.factory.steep;
            let left_unset = steep.kind(value) == steep.k.nil;
            let state = crate::types::state_in(steep, value).is_some();
            if (unset && left_unset)
                || self.hash_held(ctx, singleton, ivar, value)?
                || (!held && state)
            {
                kept.push((ivar.clone(), value));
            }
        }
        Ok(kept)
    }

    /// What the body a call reached left `singleton` holding: its receiver's
    /// ivars or the class states it was handed (`exit_of(under:
    /// :stateful?)`), read once per call.
    fn exit_left(
        &mut self,
        ctx: &Context,
        node: &Tree,
        exit: &mut Option<Option<crate::specializations::Exit>>,
        singleton: &str,
        on_receiver: bool,
    ) -> Res<Option<ClassState>> {
        if exit.is_none() {
            *exit = Some(self.exit_of(ctx, node)?);
        }
        let Some(Some(exit)) = exit.as_ref() else {
            return Ok(None);
        };
        let values = if on_receiver {
            &exit.ivars
        } else {
            match exit.classes.iter().find(|(class, _)| class == singleton) {
                Some((_, ivars)) => ivars,
                None => return Ok(None),
            }
        };
        crate::call_arguments::exit_types(values)
            .map(Some)
            .ok_or_else(|| format!("{UNSUPPORTED} a closed block in an exit"))
    }

    /// `ClassMemos.may_rewrite?`.
    fn may_rewrite(
        &mut self,
        ctx: &Context,
        singleton: &str,
        call: Option<&CallRecord>,
        ivar: &str,
    ) -> Res<bool> {
        let Some(call) = typed(call) else {
            return Ok(true);
        };
        for (_, writer, body) in self.class_side_bodies(singleton).iter() {
            if body
                .as_ref()
                .is_some_and(|body| !body.writes.contains(&Sym::new(ivar)))
            {
                continue;
            }
            if self.while_created(ctx, singleton, writer.as_str(), &mut BTreeSet::new())? {
                continue;
            }
            let closure = self.running_closure(ctx, writer)?;
            if self.closure_runs(call, closure.as_ref()) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `Allocated.kept_unset?`.
    fn kept_unset(&mut self, ctx: &Context, singleton: &str, ivar: &str) -> Res<bool> {
        let bodies = self.class_side_bodies(singleton);
        let memos: Vec<_> = bodies
            .iter()
            .filter(|(_, _, body)| {
                body.as_ref()
                    .and_then(|body| body.memoizes.as_ref())
                    .is_some_and(|memo| memo.as_str() == ivar)
            })
            .collect();
        let [(owner, method_name, Some(body))] = memos.as_slice() else {
            return Ok(false);
        };
        let Some(memo) = &body.memo else {
            return Ok(false);
        };
        if !memo.allocated || !memo.wrappers.is_empty() {
            return Ok(false);
        }
        if !self.memo_fallbacks_falsy(ctx, memo)? {
            return Ok(false);
        }
        if !self.slot_written_only_by(singleton, ivar, Some(owner), Some(method_name.as_str())) {
            return Ok(false);
        }
        let read_elsewhere = bodies.iter().any(|(name, other, read)| {
            !(name == owner && other == method_name)
                && read.as_ref().is_none_or(|read| {
                    read.ivars
                        .as_ref()
                        .is_none_or(|ivars| ivars.contains(&Sym::new(ivar)))
                })
        });
        Ok(!read_elsewhere)
    }

    /// `ObjectStates.moved_ivars`: what the call's own check left, or only
    /// what no call can change.
    fn moved_ivars(
        &mut self,
        ctx: &Context,
        singleton: &str,
        ivars: &ClassState,
        exit: Option<ClassState>,
    ) -> Res<ClassState> {
        if let Some(exit) = exit {
            return Ok(exit);
        }
        let mut kept = Vec::new();
        for (ivar, ty) in ivars {
            let steep = &self.builder.factory.steep;
            if !self.fixed(*ty) || crate::types::state_in(steep, *ty).is_some() {
                continue;
            }
            if steep.kind(*ty) == steep.k.nil
                && self
                    .value_memos(ctx, singleton)?
                    .iter()
                    .any(|(memo, _, _)| memo.as_str() == ivar)
            {
                continue;
            }
            kept.push((ivar.clone(), *ty));
        }
        Ok(kept)
    }

    /// `ClassStates.of_call`'s names: the class states a typed call carries
    /// into the body it runs.
    fn of_call(&mut self, ctx: &Context, call: &CallRecord, node: &Tree) -> Res<Vec<String>> {
        let mut known: Vec<String> = ctx.env.class_states.keys().cloned().collect();
        let self_type = ctx.self_type();
        let singleton = {
            let steep = &self.builder.factory.steep;
            (steep.kind(self_type) == steep.k.singleton)
                .then(|| steep.types.text(steep.atom(self_type)).to_string())
        };
        if let Some(singleton) = singleton {
            let own =
                !self.class_held(ctx, &singleton)?.is_empty() || !self.memo_values(ctx)?.is_empty();
            if (own || self.hook_call(ctx, node)) && !known.contains(&singleton) {
                known.push(singleton);
            }
        }
        let ask = self.asks_classes(ctx, known.is_empty());
        let reaching = self.reaching_names(ctx, call, node, ask);
        Ok(known
            .into_iter()
            .filter(|name| reaching.contains(name))
            .collect())
    }

    /// The class states `ClassStates.of_call` keeps among those it knows:
    /// a class the call's body names, or one its receiver and arguments
    /// reach, each spelled as `class_states` keys it.
    pub(crate) fn reaching_names(
        &mut self,
        ctx: &Context,
        call: &CallRecord,
        node: &Tree,
        ask: bool,
    ) -> BTreeSet<String> {
        let reach = self.pure_reach(
            call.kind == CallKind::Typed,
            &call.decl_names,
            call.receiver_type,
            node,
            node.node(0),
        );
        let (names, reached) = self.reached_by(ctx, &reach);
        if ask {
            let asked = names
                .iter()
                .cloned()
                .chain(reached.iter().map(|name| relative(name).to_string()));
            self.typing.borrow_mut().ask_classes(asked);
        }
        let mut known: BTreeSet<String> = ctx.env.class_states.keys().cloned().collect();
        let self_type = ctx.self_type();
        let steep = &self.builder.factory.steep;
        if steep.kind(self_type) == steep.k.singleton {
            known.insert(steep.types.text(steep.atom(self_type)).to_string());
        }
        known
            .into_iter()
            .filter(|name| reached.contains(name) || names.contains(relative(name)))
            .collect()
    }

    /// Whether `ClassStates.of_call` asks the env for any class: not where
    /// it knows none in a body checked for a call.
    pub(crate) fn asks_classes(&self, ctx: &Context, known_empty: bool) -> bool {
        !known_empty
            || ctx
                .method
                .as_ref()
                .and_then(|method| self.specialization_arguments(method.def_node()))
                .is_none()
    }

    /// `Inherited.hook_call?`.
    pub(crate) fn hook_call(&self, ctx: &Context, node: &Tree) -> bool {
        node.kind == "send"
            && node.children.len() == 4
            && ctx.method.is_none()
            && sym(node.children.get(1)).as_deref() == Some("send")
            && node.node(0).is_some_and(|r| r.kind == "const")
            && node.node(2).is_some_and(|m| {
                m.kind == "sym" && sym(m.children.first()).as_deref() == Some("inherited")
            })
            && node.node(3).is_some_and(|a| a.kind == "self")
    }

    /// What `ClassStates.reached_by` reads of a call: its decls, and its
    /// receiver's and arguments' types as they are typed now.
    pub(crate) fn pure_reach(
        &self,
        typed: bool,
        decl_names: &[String],
        receiver_type: TypeId,
        node: &Tree,
        receiver: Option<&Tree>,
    ) -> Rc<PureReach> {
        let slot_base = self.slot_base(receiver);
        let typing = self.typing.borrow();
        let argument_types =
            crate::local_assignments::argument_values(&call_arguments(&typing, node))
                .into_iter()
                .filter_map(|argument| typing.type_of(argument))
                .collect();
        Rc::new(PureReach {
            typed,
            decl_names: decl_names.to_vec(),
            receiver_type,
            argument_types,
            slot_base,
        })
    }

    /// `ClassStates.reached_by`: the classes a call's methods name, and those
    /// its receiver and arguments reach.
    fn reached_by(
        &mut self,
        ctx: &Context,
        reach: &PureReach,
    ) -> (BTreeSet<String>, BTreeSet<String>) {
        let self_type = ctx.self_type();
        let mut types = Vec::new();
        {
            let steep = &self.builder.factory.steep;
            if reach.typed {
                let receiver = reach.receiver_type;
                if steep.kind(receiver) == steep.k.self_type
                    && steep.kind(self_type) != steep.k.singleton
                {
                    types.push(self_type);
                } else {
                    types.push(receiver);
                }
            }
            for &ty in &reach.argument_types {
                types.push(if steep.kind(ty) == steep.k.self_type {
                    self_type
                } else {
                    ty
                });
            }
        }
        if types.contains(&self_type) {
            let held = self.entered_self_ivars(ctx);
            types.extend(held.into_iter().map(|(_, ty)| ty));
        }
        let names = if reach.typed {
            self.named_classes(&reach.decl_names)
        } else {
            BTreeSet::new()
        };
        let mut found = BTreeSet::new();
        let mut seen = BTreeSet::new();
        for ty in types {
            self.reach_classes(ty, &mut found, &mut seen);
        }
        (names, found)
    }

    /// `ClassStates.invalidate_reaching`: the pure calls reaching a class
    /// whose state moved are forgotten.
    fn invalidate_reaching(&mut self, ctx: Context, moved: &[String]) -> Res<Context> {
        let calls = ctx.env.pure_calls.clone();
        let mut stale = Vec::new();
        for call in calls {
            let Some(reach) = &call.reach else {
                return Err(format!(
                    "{UNSUPPORTED} `ClassStates.invalidate_reaching` of a recorded pure call"
                ));
            };
            let (names, reached) = self.reached_by(&ctx, reach);
            if moved
                .iter()
                .any(|name| reached.contains(name) || names.contains(relative(name)))
            {
                stale.push(call.node.clone());
            }
        }
        if stale.is_empty() {
            return Ok(ctx);
        }
        let env = ctx.env.invalidate_pure_nodes(&stale);
        Ok(ctx.with_env(env))
    }

    /// `ClassStates.reach_classes`.
    fn reach_classes(
        &mut self,
        ty: TypeId,
        found: &mut BTreeSet<String>,
        seen: &mut BTreeSet<TypeId>,
    ) {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        let kids = steep.kids(ty).to_vec();
        if kind == steep.k.singleton {
            found.insert(steep.types.text(steep.atom(ty)).to_string());
        } else if kind == steep.k.name_instance {
            if !seen.insert(ty) {
                return;
            }
            let name = steep.types.text(steep.atom(ty)).to_string();
            found.insert(name.clone());
            for arg in kids {
                self.reach_classes(arg, found, seen);
            }
            for held in self.declared_ivar_types(&name) {
                self.reach_classes(held, found, seen);
            }
        } else if kind == steep.k.object_state {
            let ivars = crate::types::state_ivars(steep, ty);
            self.reach_classes(kids[0], found, seen);
            for (_, held) in ivars {
                self.reach_classes(held, found, seen);
            }
        } else if kind == steep.k.union || kind == steep.k.intersection || kind == steep.k.tuple {
            for member in kids {
                self.reach_classes(member, found, seen);
            }
        } else if kind == steep.k.record {
            let values: Vec<TypeId> = kids.iter().map(|&field| steep.kids(field)[0]).collect();
            for value in values {
                self.reach_classes(value, found, seen);
            }
        }
    }

    /// `ClassStates.declared_ivar_types`.
    fn declared_ivar_types(&mut self, name: &str) -> Vec<TypeId> {
        let Ok(definition) = self.builder.factory.builder.build_instance(&name.into()) else {
            return Vec::new();
        };
        let declared: Vec<TypeId> = definition
            .variable_types()
            .into_iter()
            .filter(|(tag, _, _)| *tag == "IV")
            .map(|(_, _, ty)| ty)
            .collect();
        declared
            .into_iter()
            .map(|ty| self.builder.factory.ty(ty))
            .collect()
    }

    /// `ClassStates.named_classes`: the constants the bodies a call runs
    /// name, followed through the methods they send.
    fn named_classes(&mut self, decl_names: &[String]) -> BTreeSet<String> {
        let mut names = BTreeSet::new();
        if decl_names.len() != 1 {
            return names;
        }
        let Some((owner, method_name, singleton)) = decl_method(&decl_names[0]) else {
            return names;
        };
        let key = (owner, method_name, singleton);
        if let Some(found) = self.bindings.borrow().named_classes.borrow().get(&key) {
            return found.clone();
        }
        self.visit_named(&key.0, &key.1, singleton, &mut names, &mut BTreeSet::new());
        self.bindings
            .borrow()
            .named_classes
            .borrow_mut()
            .insert(key, names.clone());
        names
    }

    /// `ClassStates.visit_named`.
    fn visit_named(
        &mut self,
        owner: &str,
        method_name: &str,
        singleton: bool,
        names: &mut BTreeSet<String>,
        seen: &mut BTreeSet<(String, String, bool)>,
    ) {
        if !seen.insert((owner.to_string(), method_name.to_string(), singleton)) {
            return;
        }
        let body = {
            let bindings = self.bindings.borrow();
            let methods = if singleton {
                bindings.singleton_method_bodies(owner)
            } else {
                bindings.methods_of(owner)
            };
            match methods.and_then(|methods| methods.get(&Sym::new(method_name))) {
                Some(bodies) if bodies.len() == 1 => bodies[0].clone(),
                _ => None,
            }
        };
        let Some(body) = body else { return };
        names.extend(body.consts.iter().cloned());
        let mut selves = vec![owner.to_string()];
        selves.extend(
            self.descendants
                .descendants(&format!("::{owner}"), crate::reflection::MAX_DESCENDANTS)
                .unwrap_or_default()
                .iter()
                .map(|name| relative(name).to_string()),
        );
        let mut callees: Vec<(String, bool, String)> = Vec::new();
        for sent in &body.self_sends {
            for name in &selves {
                callees.extend(self.resolved_owners(name, singleton, sent.as_str()));
            }
        }
        for (constants, sent) in &body.const_sends {
            for name in constants {
                callees.extend(self.resolved_owners(name, true, sent.as_str()));
            }
        }
        for sent in body.other_sends.iter().flatten() {
            let owners = self.bindings.borrow().owners_of(sent);
            callees.extend(
                owners
                    .into_iter()
                    .map(|(name, on_class)| (name, on_class, sent.as_str().to_string())),
            );
        }
        let mut unique = Vec::new();
        for callee in callees {
            if !unique.contains(&callee) {
                unique.push(callee);
            }
        }
        for (name, on_class, sent) in unique {
            self.visit_named(&name, &sent, on_class, names, seen);
        }
    }

    /// `ClassStates.resolved_owners`.
    fn resolved_owners(
        &mut self,
        name: &str,
        singleton: bool,
        sent: &str,
    ) -> Vec<(String, bool, String)> {
        let Some(ancestors) = self
            .builder
            .factory
            .builder
            .ancestor_chain(&format!("::{}", relative(name)), singleton)
        else {
            return Vec::new();
        };
        let bindings = self.bindings.borrow();
        ancestors
            .into_iter()
            .filter_map(|(ancestor, on_class)| {
                let owner = relative(&ancestor).to_string();
                bindings
                    .defines(&owner, sent, on_class)
                    .then(|| (owner, on_class, sent.to_string()))
            })
            .collect()
    }

    /// `ClassStates.after_call`: in a class body, an ivar holding a state a
    /// call may rewrite goes back to its declaration.
    pub(crate) fn class_states_after_call(&mut self, ctx: Context) -> Context {
        let self_type = ctx.self_type();
        let singleton = {
            let steep = &self.builder.factory.steep;
            if ctx.method.is_some() || steep.kind(self_type) != steep.k.singleton {
                return ctx;
            }
            steep.types.text(steep.atom(self_type)).to_string()
        };
        let any = self.base_of(|k| k.any);
        let held: Vec<String> = {
            let steep = &self.builder.factory.steep;
            ctx.env
                .ivars
                .iter()
                .filter(|(_, &ty)| crate::types::state_in(steep, ty).is_some())
                .map(|(ivar, _)| ivar.clone())
                .collect()
        };
        let stale: Vec<(String, TypeId)> = held
            .into_iter()
            .filter(|ivar| self.rewritable(&singleton, ivar))
            .map(|ivar| {
                let declared = ctx.env.declared_ivar(&ivar).unwrap_or(any);
                (ivar, declared)
            })
            .collect();
        if stale.is_empty() {
            return ctx;
        }
        let env = ctx.env.refine_types(&[], &stale, &[]);
        ctx.with_env(env)
    }
}
