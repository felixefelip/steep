//! `ObjectStates.built`: what `Klass.new` answers, read off the
//! `initialize` chain the project writes (`ConstructorBindingRegistry`).

use std::collections::{BTreeMap, BTreeSet};

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::construction::{Construction, Context};
use crate::constructor_bindings::Sym;
use crate::constructor_bindings::{Body, SuperArgs};
use crate::literal_method_registry::ITERATION;

/// `BlockRun::RUNS_IN_PLACE`.
pub(crate) const RUNS_IN_PLACE: &[&str] = &[
    "::String#sub",
    "::String#sub!",
    "::String#gsub",
    "::String#gsub!",
];

/// One `initialize` the chain runs: its owner, and its body, none for a
/// core class's.
pub(crate) type Link = (String, Option<Body>);

fn relative(name: &str) -> &str {
    name.trim_start_matches("::")
}

impl Construction<'_, '_> {
    /// `ObjectStates.built` of a call that runs `initialize`.
    pub(crate) fn built(
        &mut self,
        ctx: &Context,
        node: &Tree,
        return_type: TypeId,
        arguments: &[&Tree],
        call: &crate::construction::CallRecord,
    ) -> Res<TypeId> {
        if self.is_kind(return_type, |k| k.union) {
            let mut built = Vec::new();
            for state in self.union_members(return_type) {
                built.push(self.built(ctx, node, state, arguments, call)?);
            }
            return Ok(self.builder.factory.steep.union(&built));
        }
        let steep = &self.builder.factory.steep;
        let constructed = crate::types::state_in(steep, return_type);
        let instance_type = constructed.map_or(return_type, |state| steep.kids(state)[0]);
        if steep.kind(instance_type) != steep.k.name_instance {
            return Ok(return_type);
        }
        let return_type = instance_type;
        let instance = steep.types.text(steep.atom(return_type)).to_string();
        let Some(chain) = self.initialize_chain(&instance) else {
            return Ok(return_type);
        };
        let fresh = if self.unshared(ctx, node)? {
            let key = if self.specializations.is_empty() {
                None
            } else {
                self.call_site_arguments(ctx, node, call)?
                    .map(|arguments| arguments.key(&self.builder.factory.steep))
            };
            self.fresh_chain(ctx, &instance, &chain, key.as_deref())?
        } else {
            false
        };
        let held = fresh && self.held_value(ctx, node)?;
        let mut rewritten = BTreeSet::new();
        for (_, body) in &chain {
            if let Some(body) = body {
                rewritten.extend(self.callee_writes(
                    &instance,
                    false,
                    body,
                    &["initialize".to_string()],
                ));
            }
        }
        let mut bindings = BTreeMap::new();
        for (ivar, position) in compose(&chain) {
            let bound = if held {
                self.declared_ivar(&instance, ivar.as_str()) && !rewritten.contains(ivar.as_str())
            } else {
                self.never_rewritten(ctx, &instance, ivar.as_str())?
            };
            if bound {
                bindings.insert(ivar, position);
            }
        }
        let plain = arguments.iter().all(|argument| plain_argument(argument));
        let mut ivars = if plain {
            self.bound_values(ctx, &instance, &bindings, arguments, held)?
        } else {
            Vec::new()
        };
        let records = fresh && !held && self.kept_by_its_call(ctx, node, &instance);
        for (ivar, value) in self.constructed_kept(ctx, constructed, held, fresh, records)? {
            match ivars.iter_mut().find(|(name, _)| *name == ivar) {
                Some(slot) => slot.1 = value,
                None => ivars.push((ivar, value)),
            }
        }
        ivars.sort_by(|a, b| a.0.cmp(&b.0));
        if ivars.is_empty() {
            return Ok(self.exact_instance(&instance, return_type));
        }
        let names: Vec<&str> = ivars.iter().map(|(name, _)| name.as_str()).collect();
        let mut kids = vec![return_type];
        kids.extend(ivars.iter().map(|(_, value)| *value));
        let k = self.builder.factory.steep.k.object_state;
        let state = self
            .builder
            .factory
            .steep
            .intern(k, &format!("0|{}", names.join(",")), &kids);
        let composed: BTreeMap<Sym, usize> = compose(&chain).into_iter().collect();
        let state = self.aliases_bound(state, &composed, arguments);
        self.aliases_labeled(ctx, node, state)
    }

    /// `ObjectStates.read`: a reader called with no arguments on an object
    /// whose ivar is known answers what the object holds, where that is a
    /// value the declared return admits.
    pub(crate) fn state_read(
        &mut self,
        ctx: &Context,
        return_type: TypeId,
        receiver_type: TypeId,
        method_name: &str,
        backing_ivar: Option<&str>,
        arguments: &[&Tree],
    ) -> Res<TypeId> {
        let Some(value) =
            self.held_ivar_value(ctx, receiver_type, method_name, backing_ivar, arguments)?
        else {
            return Ok(return_type);
        };
        let steep = &self.builder.factory.steep;
        if steep.kind(value) == steep.k.tuple && steep.kids(value).is_empty() {
            return Ok(return_type);
        }
        if !self.check_relation(ctx, value, return_type)?.success() {
            return Ok(return_type);
        }
        Ok(value)
    }

    /// `ObjectStates.held_value`: what a reader on an object in a known
    /// state answers — the state the receiver is, or what `self`'s ivars
    /// hold (`EnteredSelf.state`).
    pub(crate) fn held_ivar_value(
        &mut self,
        ctx: &Context,
        receiver_type: TypeId,
        method_name: &str,
        backing_ivar: Option<&str>,
        arguments: &[&Tree],
    ) -> Res<Option<TypeId>> {
        if !arguments.is_empty() {
            return Ok(None);
        }
        if self.is_kind(receiver_type, |k| k.union) {
            let mut values = Vec::new();
            for member in self.union_members(receiver_type) {
                let value =
                    self.held_ivar_value(ctx, member, method_name, backing_ivar, arguments)?;
                let Some(value) = value else {
                    return Ok(None);
                };
                values.push(value);
            }
            return Ok(Some(self.builder.factory.steep.union(&values)));
        }
        let steep = &self.builder.factory.steep;
        let held = crate::types::state_in(steep, receiver_type);
        let (back_type, ivars) = match held {
            Some(state) => {
                let ivars = crate::types::state_ivars(steep, state);
                (steep.kids(state)[0], ivars)
            }
            None => {
                let self_type = ctx.self_type();
                if steep.kind(receiver_type) != steep.k.self_type
                    || steep.kind(self_type) != steep.k.name_instance
                {
                    return Ok(None);
                }
                let ivars = self.entered_self_ivars(ctx);
                if ivars.is_empty() {
                    return Ok(None);
                }
                (self_type, ivars)
            }
        };
        let ivar = match backing_ivar {
            Some(ivar) => Some(ivar.to_string()),
            None => {
                let steep = &self.builder.factory.steep;
                let class = steep.types.text(steep.atom(back_type)).to_string();
                self.resolved_body(&class, false, method_name)
                    .and_then(|(_, body)| body.returns)
                    .map(|ivar| ivar.as_str().to_string())
            }
        };
        let Some(ivar) = ivar else {
            return Ok(None);
        };
        let Some(&(_, value)) = ivars.iter().find(|(name, _)| *name == ivar) else {
            return Ok(None);
        };
        Ok(Some(if held.is_some() {
            self.settled(ctx, value)?
        } else {
            value
        }))
    }

    /// `ObjectStates.initialize_chain`: the `initialize` methods
    /// `Klass.new` runs, from the one it calls to the last one a `super`
    /// reaches, where every one of them can be read.
    pub(crate) fn initialize_chain(&mut self, instance: &str) -> Option<Vec<Link>> {
        let definition = self
            .builder
            .factory
            .builder
            .build_instance(&instance.into())
            .ok()?;
        let ancestors: Vec<String> = self
            .builder
            .factory
            .builder
            .ancestor_chain(instance, false)?
            .into_iter()
            .map(|(name, _)| name.to_string())
            .collect();
        let mut method = definition.method_rc("initialize")?;
        let bindings = self.bindings.borrow();
        let mut chain = Vec::new();
        let mut passed = 0;
        loop {
            let owner = method.defs().last()?.implemented_in()?.to_string();
            let index = ancestors.iter().position(|name| *name == owner)?;
            if index < passed {
                return None;
            }
            if ancestors[passed..index]
                .iter()
                .any(|name| !bindings.initializers_for(name).is_empty())
            {
                return None;
            }
            let initializers = bindings.initializers_for(&owner);
            if initializers.is_empty()
                && bindings.unreached(&format!("{}#initialize", relative(&owner)))
            {
                method = method.super_method()?.clone();
                continue;
            }
            if initializers.is_empty() {
                if !crate::literal_method_registry::core_class(relative(&owner)) {
                    return None;
                }
                chain.push((owner, None));
                return Some(chain);
            }
            let [Some(initializer)] = initializers else {
                return None;
            };
            chain.push((owner, Some(initializer.clone())));
            passed = index + 1;
            match &initializer.super_args {
                None => return Some(chain),
                Some(SuperArgs::Opaque) => return None,
                Some(SuperArgs::Positions(_)) => {}
            }
            method = method.super_method()?.clone();
        }
    }

    /// `Constructed.kept`: the ivars of what a `Klass.new` recorded that
    /// hold for the object it answers.
    fn constructed_kept(
        &mut self,
        ctx: &Context,
        state: Option<TypeId>,
        held: bool,
        contents: bool,
        records: bool,
    ) -> Res<Vec<(String, TypeId)>> {
        let Some(state) = state else {
            return Ok(Vec::new());
        };
        let state = if contents {
            state
        } else {
            self.without_contents(state)
        };
        let steep = &self.builder.factory.steep;
        let instance = steep
            .types
            .text(steep.atom(steep.kids(state)[0]))
            .to_string();
        let ivars = crate::types::state_ivars(steep, state);
        if !held {
            let settled = self.settled(ctx, state)?;
            let steep = &self.builder.factory.steep;
            let mut kept = crate::types::state_in(steep, settled)
                .map(|state| crate::types::state_ivars(steep, state))
                .unwrap_or_default();
            if !contents {
                return Ok(kept);
            }
            for (ivar, value) in ivars {
                let steep = &self.builder.factory.steep;
                if !(records || crate::types::contents_state(steep, value)) {
                    continue;
                }
                let known = records && self.fixed(value);
                if known
                    || self
                        .mutation_held(ctx, &instance, &ivar, value, true)?
                        .is_some()
                {
                    match kept.iter_mut().find(|(name, _)| *name == ivar) {
                        Some(slot) => slot.1 = value,
                        None => kept.push((ivar, value)),
                    }
                }
            }
            return Ok(kept);
        }
        let mut kept = Vec::new();
        for (ivar, value) in ivars {
            let tuple =
                self.builder.factory.steep.kind(value) == self.builder.factory.steep.k.tuple;
            if self.fixed(value)
                || tuple
                || self
                    .mutation_held(ctx, &instance, &ivar, value, true)?
                    .is_some()
            {
                kept.push((ivar, value));
            }
        }
        Ok(kept)
    }

    /// `Unshared.kept_by_its_call?`: the call `node` is the receiver of runs
    /// a body of the project that does not return `self`.
    fn kept_by_its_call(&mut self, ctx: &Context, node: &Tree, instance: &str) -> bool {
        let Some(method) = ctx.method.clone() else {
            return false;
        };
        let analyses = self.analyses(&method);
        let Some(call) = analyses.value_uses.receiving_call(node) else {
            return false;
        };
        if !matches!(call.kind, "send" | "csend") {
            return false;
        }
        let Some(name) = crate::construction::sym(call.children.get(1)) else {
            return false;
        };
        self.resolved_body(instance, false, &name)
            .is_some_and(|(_, body)| !body.returns_self)
    }

    /// `ObjectStates.unshared?`: nothing but the call it is the value of
    /// names `node`'s value.
    pub(crate) fn unshared(&mut self, ctx: &Context, node: &Tree) -> Res<bool> {
        if self.held_value(ctx, node)? {
            return Ok(true);
        }
        Ok(match ctx.method.clone() {
            Some(method) => self.analyses(&method).value_uses.receiver(node),
            None => false,
        })
    }

    /// `KeptSelf.fresh_chain?`: no body of the chain hands `self` on.
    pub(crate) fn fresh_chain(
        &mut self,
        ctx: &Context,
        instance: &str,
        chain: &[Link],
        arguments_key: Option<&str>,
    ) -> Res<bool> {
        if let (Some(arguments_key), Some((owner, _))) = (arguments_key, chain.first()) {
            let key = format!("{}.new", owner.trim_start_matches("::"));
            if self.specializations.keeps_self(&key, arguments_key) {
                return Ok(true);
            }
        }
        for (_, body) in chain {
            if let Some(body) = body {
                if self.exposes_self(ctx, instance, false, body, &[Sym::new("initialize")])? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// `ObjectStates.exposes_self?`: whether `self` may reach anything but
    /// a call made on it, here or in a method this calls on `self`.
    pub(crate) fn exposes_self(
        &mut self,
        ctx: &Context,
        instance: &str,
        singleton: bool,
        body: &Body,
        visiting: &[Sym],
    ) -> Res<bool> {
        let in_place =
            !singleton && self.iterations_in_place(ctx, instance, body.iterations.as_deref())?;
        if body.exposes_self && !in_place {
            return Ok(true);
        }
        for name in &body.self_sends {
            if visiting.contains(name) {
                continue;
            }
            let exposes = match self.resolved_body(instance, singleton, name.as_str()) {
                Some((_, callee)) => {
                    let mut deeper = visiting.to_vec();
                    deeper.push(name.clone());
                    self.exposes_self(ctx, instance, singleton, &callee, &deeper)?
                }
                None => !self.answers_from_arguments(ctx, instance, singleton, name.as_str())?,
            };
            if exposes {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `BlockRun.in_place?`: each `[ivar, method]` is, on the type
    /// `instance` declares the ivar with, an iteration of the core's that
    /// runs its block before it returns and keeps nothing of it.
    fn iterations_in_place(
        &mut self,
        ctx: &Context,
        instance: &str,
        iterations: Option<&[(Sym, Sym)]>,
    ) -> Res<bool> {
        let Some(iterations) = iterations.filter(|list| !list.is_empty()) else {
            return Ok(false);
        };
        let Ok(definition) = self
            .builder
            .factory
            .builder
            .build_instance(&instance.into())
        else {
            return Ok(false);
        };
        let declared: BTreeMap<String, TypeId> = definition
            .variable_types()
            .into_iter()
            .filter(|(kind, _, _)| *kind == "IV")
            .map(|(_, name, ty)| (name.to_string(), ty))
            .collect();
        for (ivar, method_name) in iterations {
            let Some(&ty) = declared.get(ivar.as_str()) else {
                return Ok(false);
            };
            let ty = self.builder.factory.ty(ty);
            let keys = self.method_keys(ctx, ty, method_name.as_str(), false)?;
            let in_place = !keys.is_empty()
                && keys.iter().all(|key| {
                    RUNS_IN_PLACE.contains(&key.as_str())
                        || (self.registry.entry_open(ITERATION, key)
                            && crate::iterations::intrinsic(key).is_some())
                });
            if !in_place {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `LiteralIntrinsics.answers_from_arguments?`.
    pub(crate) fn answers_from_arguments(
        &mut self,
        ctx: &Context,
        instance: &str,
        singleton: bool,
        name: &str,
    ) -> Res<bool> {
        let ty = if singleton {
            let k = self.builder.factory.steep.k.singleton;
            self.builder.factory.steep.intern(k, instance, &[])
        } else {
            self.instance(instance)
        };
        let keys = self.method_keys(ctx, ty, name, true)?;
        Ok(keys.len() == 1 && self.self_independent(&keys[0]))
    }

    /// `FreshReturns.of?`: whether the body `method_name` resolves to on a
    /// class or an instance of one returns only values it builds.
    pub(crate) fn fresh_returns(&mut self, receiver_type: TypeId, method_name: &str) -> bool {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(receiver_type);
        let singleton = kind == steep.k.singleton;
        if !singleton && kind != steep.k.name_instance {
            return false;
        }
        let name = steep.types.text(steep.atom(receiver_type)).to_string();
        self.resolved_body(&name, singleton, method_name)
            .is_some_and(|(_, body)| body.fresh_returns == Some(true))
    }

    /// `ObjectStates.resolved_body`: `[owner, body]` for the `method_name`
    /// an instance of `type_name`, or with `singleton` its class object,
    /// runs, as the RBS definition resolves it, down to the ancestor whose
    /// source defines it.
    pub(crate) fn resolved_body(
        &mut self,
        type_name: &str,
        singleton: bool,
        method_name: &str,
    ) -> Option<(String, Body)> {
        let (owner, body) = self.resolved_body_or_owner(type_name, singleton, method_name)?;
        Some((owner, body?))
    }

    /// `resolved_body` keeping the owner of a sole body the registry could
    /// not read.
    pub(crate) fn resolved_body_or_owner(
        &mut self,
        type_name: &str,
        singleton: bool,
        method_name: &str,
    ) -> Option<(String, Option<Body>)> {
        let builder = &mut self.builder.factory.builder;
        let definition = if singleton {
            builder.build_singleton(&type_name.into())
        } else {
            builder.build_instance(&type_name.into())
        }
        .ok()?;
        let owner = definition
            .method(method_name)?
            .defs()
            .last()?
            .implemented_in()?
            .to_string();
        let ancestors = builder.ancestor_chain(type_name, singleton)?;
        let index = ancestors.iter().position(|(name, _)| **name == *owner)?;
        let bindings = self.bindings.borrow();
        let defines = |(name, singleton): &(steep_rbs::definition::Name, bool)| {
            bindings.defines(name, method_name, *singleton)
        };
        if ancestors[..index].iter().any(defines) {
            return None;
        }
        let (source, on_class) = ancestors[index..].iter().find(|a| defines(a))?;
        let methods = if *on_class {
            bindings.singleton_method_bodies(source)
        } else {
            bindings.methods_of(source)
        }?;
        match methods.get(&Sym::new(method_name))?.as_slice() {
            [body] => Some((source.to_string(), body.clone())),
            _ => None,
        }
    }

    /// `ObjectStates.callee_writes`: what the methods `body` calls on `self`
    /// may write, each resolved on `instance`.
    pub(crate) fn callee_writes(
        &mut self,
        instance: &str,
        singleton: bool,
        body: &Body,
        visiting: &[String],
    ) -> BTreeSet<String> {
        let mut writes = BTreeSet::new();
        for name in &body.self_sends {
            if visiting.iter().any(|v| v == name.as_str()) {
                continue;
            }
            let Some((owner, callee)) =
                self.resolved_body_or_owner(instance, singleton, name.as_str())
            else {
                continue;
            };
            if let Some(entry) = self.postconditions.lookup_instance(&owner, name.as_str()) {
                writes.extend(entry.may_write_ivars.iter().cloned());
            }
            if let Some(callee) = callee {
                let mut deeper = visiting.to_vec();
                deeper.push(name.as_str().to_string());
                writes.extend(self.callee_writes(instance, singleton, &callee, &deeper));
            }
        }
        writes
    }

    /// `declared?`: the class declares `ivar`.
    pub(crate) fn declared_ivar(&mut self, instance: &str, ivar: &str) -> bool {
        self.builder
            .factory
            .builder
            .build_instance(&instance.into())
            .is_ok_and(|definition| {
                definition
                    .variable_types()
                    .iter()
                    .any(|(kind, name, _)| *kind == "IV" && name.as_ref() == ivar)
            })
    }

    /// `ObjectStates.bound_values`: the value each bound ivar takes from
    /// the argument at its position, where nothing can change it.
    pub(crate) fn bound_values(
        &mut self,
        ctx: &Context,
        instance: &str,
        bindings: &BTreeMap<Sym, usize>,
        arguments: &[&Tree],
        followed: bool,
    ) -> Res<Vec<(String, TypeId)>> {
        let mut ivars = Vec::new();
        for (ivar, &index) in bindings {
            let Some(&argument) = arguments.get(index) else {
                continue;
            };
            let Some(argument_type) = self.typing.borrow().type_of(argument) else {
                continue;
            };
            if let Some(record) =
                self.held_record(ctx, instance, ivar.as_str(), argument, followed)?
            {
                ivars.push((ivar.as_str().to_string(), record));
                continue;
            }
            let operand = self.literal_operand_type(ctx, Some(argument), argument_type)?;
            let ty = self.settled(ctx, operand)?;
            if self.fixed(ty) || self.frozen_literal(argument, ty) {
                ivars.push((ivar.as_str().to_string(), ty));
            }
        }
        Ok(ivars)
    }

    /// `frozen_literal?`: a string written in a source under
    /// `# frozen_string_literal: true`.
    fn frozen_literal(&self, node: &Tree, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        node.kind == "str"
            && steep.kind(ty) == steep.k.literal
            && steep.types.text(steep.atom(ty)).starts_with("s:")
            && self.source.frozen_strings
    }

    /// `Overrides#exact`: `instance` as the class it was built as, where an
    /// instance of a subclass could run another body.
    fn exact_instance(&mut self, instance: &str, return_type: TypeId) -> TypeId {
        let bindings = self.bindings.borrow();
        let overridden = self
            .descendants
            .primary_subclasses(instance)
            .iter()
            .any(|subclass| bindings.methods_of(subclass).is_some_and(|m| !m.is_empty()));
        drop(bindings);
        if !overridden {
            return return_type;
        }
        let k = self.builder.factory.steep.k.object_state;
        self.builder.factory.steep.intern(k, "0|", &[return_type])
    }
}

/// `plain_argument?`: one argument, one position.
pub(crate) fn plain_argument(argument: &Tree) -> bool {
    !matches!(
        argument.kind,
        "splat" | "kwargs" | "block_pass" | "forwarded_args" | "forwarded_restarg"
    )
}

/// `ObjectStates.compose`: `@ivar => call-site position` for the object
/// the chain leaves behind, composed from the last `initialize` up.
fn compose(chain: &[Link]) -> BTreeMap<Sym, usize> {
    let mut bindings: BTreeMap<Sym, usize> = BTreeMap::new();
    let mut writes: BTreeSet<Sym> = BTreeSet::new();
    for (_, initializer) in chain.iter().rev() {
        let Some(initializer) = initializer else {
            continue;
        };
        let mut inherited = BTreeMap::new();
        if let Some(SuperArgs::Positions(positions)) = &initializer.super_args {
            for (ivar, &position) in &bindings {
                if let Some(Some(source)) = positions.get(position) {
                    if !initializer.writes.contains(ivar) {
                        inherited.insert(ivar.clone(), *source);
                    }
                }
            }
        }
        for (ivar, &position) in &initializer.bindings {
            if !writes.contains(ivar) {
                inherited.insert(ivar.clone(), position);
            }
        }
        bindings = inherited;
        writes.extend(initializer.writes.iter().cloned());
    }
    bindings
}
