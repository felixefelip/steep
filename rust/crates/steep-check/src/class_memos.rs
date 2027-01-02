//! `ObjectStates::ClassMemos`, for a class body's memos: the ivars a memo
//! of the class keeps (`value_memos`) start `nil` where the one class body
//! that runs code begins (`entered_class`), and what the env knows of them
//! where it ends is the class's state (`memo_values`, read by
//! `ClassStates.left`).

use std::collections::BTreeSet;
use std::rc::Rc;

use steep_rbs::definition::Res;
use steep_types::TypeId;

use steep_syntax::Tree;

use crate::construction::{Construction, Context, Pair};
use crate::constructor_bindings::helpers::fresh_object;
use crate::constructor_bindings::registry::{ClassSideBody, INITIALIZERS};
use crate::constructor_bindings::Body;
use crate::constructor_bindings::Sym;
use crate::object_states::READS;
use crate::record_fold::STORES as HASH_STORES;

/// `[ivar, owner, method name]` of a memo the class keeps; no owner for
/// an ivar the class body, or an `inherited` hook, sets.
pub(crate) type ValueMemo = (Sym, Option<String>, Sym);

impl Construction<'_, '_> {
    /// `ObjectStates.class_side_bodies`: `[owner, method name, body]` for
    /// every body on the class object's side of `singleton`'s ancestors.
    pub(crate) fn class_side_bodies(&mut self, singleton: &str) -> Rc<[ClassSideBody]> {
        if let Some(found) = self
            .bindings
            .borrow()
            .class_side_bodies
            .borrow()
            .get(singleton)
        {
            return found.clone();
        }
        let ancestors = self
            .builder
            .factory
            .builder
            .ancestor_chain(singleton, true)
            .unwrap_or_default();
        let bindings = self.bindings.borrow();
        let mut bodies = Vec::new();
        for (name, on_class) in ancestors {
            let methods = if on_class {
                bindings.singleton_method_bodies(&name)
            } else {
                bindings.methods_of(&name)
            };
            for (method, list) in methods.into_iter().flatten() {
                for body in list {
                    bodies.push((name.to_string(), method.clone(), body.clone()));
                }
            }
        }
        let bodies: Rc<[ClassSideBody]> = bodies.into();
        bindings
            .class_side_bodies
            .borrow_mut()
            .insert(singleton.to_string(), bodies.clone());
        bodies
    }

    /// `ClassStates.memo_ivars`: the ivars the memos of `singleton` keep.
    pub(crate) fn memo_ivars(&mut self, singleton: &str) -> BTreeSet<Sym> {
        self.class_side_bodies(singleton)
            .iter()
            .filter_map(|(_, _, body)| body.as_ref()?.memo.as_ref().map(|memo| memo.ivar.clone()))
            .collect()
    }

    /// `ClassMemos.value_memos`, memoized for the check (`Store#memoize`).
    pub(crate) fn value_memos(&mut self, ctx: &Context, singleton: &str) -> Res<Vec<ValueMemo>> {
        if let Some(found) = self.specializations.value_memos.borrow().get(singleton) {
            return Ok(found.clone());
        }
        let memos = self.computed_value_memos(ctx, singleton)?;
        self.specializations
            .value_memos
            .borrow_mut()
            .insert(singleton.to_string(), memos.clone());
        Ok(memos)
    }

    fn computed_value_memos(&mut self, ctx: &Context, singleton: &str) -> Res<Vec<ValueMemo>> {
        let mut memos: Vec<ValueMemo> = self
            .class_side_bodies(singleton)
            .iter()
            .filter_map(|(owner, method, body)| {
                Some((
                    body.as_ref()?.memoizes.clone()?,
                    Some(owner.clone()),
                    method.clone(),
                ))
            })
            .collect();
        let mut born: Vec<Sym> = Vec::new();
        {
            let bindings = self.bindings.borrow();
            let relative = singleton.trim_start_matches("::");
            for table in [&bindings.born_hashes, &bindings.born_objects] {
                for ivar in table
                    .get(relative)
                    .into_iter()
                    .flat_map(|ivars| ivars.keys())
                {
                    if !born.contains(ivar) {
                        born.push(ivar.clone());
                    }
                }
            }
        }
        for ivar in self.inherited_births(ctx, singleton)? {
            if !born.contains(&ivar) {
                born.push(ivar);
            }
        }
        memos.extend(born.into_iter().map(|ivar| (ivar.clone(), None, ivar)));
        Ok(memos)
    }

    /// `Inherited.births`: the ivars the `inherited` hooks of a class's
    /// ancestors set on it, and those a method that runs only while the
    /// class is created writes.
    pub(crate) fn inherited_births(&mut self, ctx: &Context, singleton: &str) -> Res<Vec<Sym>> {
        let mut births: Vec<Sym> = Vec::new();
        for (_, name, body) in self.class_side_bodies(singleton).iter() {
            let Some(body) = body else { continue };
            let mut found: Vec<Sym> = Vec::new();
            if name.as_str() == "inherited" {
                found.extend(
                    body.param_births
                        .iter()
                        .flat_map(|births| births.keys().cloned()),
                );
            }
            if self.while_created(ctx, singleton, name.as_str(), &mut BTreeSet::new())? {
                found.extend(body.writes.iter().cloned());
            }
            for ivar in found {
                if !births.contains(&ivar) {
                    births.push(ivar);
                }
            }
        }
        Ok(births)
    }

    /// `Inherited.while_created?`: `name` runs on a class only as that class
    /// is created.
    pub(crate) fn while_created(
        &mut self,
        ctx: &Context,
        singleton: &str,
        name: &str,
        visiting: &mut BTreeSet<String>,
    ) -> Res<bool> {
        if name == "inherited" || !visiting.insert(name.to_string()) || self.hook_called() {
            return Ok(false);
        }
        let calls = self.calls_on(ctx, name, singleton, true)?;
        if calls.is_empty() {
            return Ok(false);
        }
        for call in calls.iter() {
            if call
                .enclosing
                .as_ref()
                .is_some_and(|e| e.as_str() == "inherited")
                && call.on_param == Some(0)
            {
                continue;
            }
            let Some(enclosing) = call
                .enclosing
                .as_ref()
                .filter(|_| call.on_self == Some(true))
            else {
                return Ok(false);
            };
            if !self.while_created(ctx, singleton, enclosing.as_str(), visiting)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `Inherited.hook_called?`: a call of `inherited` other than Ruby's own.
    fn hook_called(&self) -> bool {
        self.bindings
            .borrow()
            .calls_of("inherited")
            .iter()
            .any(|call| {
                let initializing = call
                    .enclosing
                    .as_ref()
                    .is_some_and(|e| INITIALIZERS.contains(&e.as_str()));
                !(initializing && call.hands_self == Some(true))
            })
    }

    /// `ClassMemos.memo_values`: the memos of `self`'s class whose value the
    /// env knows: still `nil`, a class or module, or a hash a memo keeps.
    pub(crate) fn memo_values(&mut self, ctx: &Context) -> Res<Vec<(String, TypeId)>> {
        let self_type = ctx.self_type();
        let steep = &self.builder.factory.steep;
        if steep.kind(self_type) != steep.k.singleton {
            return Ok(Vec::new());
        }
        let singleton = steep.types.text(steep.atom(self_type)).to_string();
        if self
            .builder
            .factory
            .builder
            .build_singleton(&singleton.as_str().into())
            .is_err()
        {
            return Ok(Vec::new());
        }
        let mut values = Vec::new();
        for (ivar, owner, method_name) in self.value_memos(ctx, &singleton)? {
            let Some(ty) = ctx.env.name(ivar.as_str()) else {
                continue;
            };
            let steep = &self.builder.factory.steep;
            let kind = steep.kind(ty);
            let kept = kind == steep.k.nil
                || kind == steep.k.singleton
                || self.hash_held(ctx, &singleton, ivar.as_str(), ty)?;
            let declared = ctx.env.declared_ivar(ivar.as_str());
            let steep = &mut self.builder.factory.steep;
            if !kept || declared.is_some_and(|declared| steep.same(declared, ty)) {
                continue;
            }
            if values
                .iter()
                .any(|(name, _): &(String, TypeId)| name == ivar.as_str())
            {
                continue;
            }
            if self.written_only_through(ctx, &singleton, &ivar, owner.as_deref(), &method_name)? {
                values.push((ivar.as_str().to_string(), ty));
            }
        }
        Ok(values)
    }

    /// `ClassMemos.written_only_through?`: every method that may write `ivar`
    /// does so only by calling the memo: none but the memo writes it itself,
    /// and every other one's body is readable.
    fn written_only_through(
        &mut self,
        ctx: &Context,
        singleton: &str,
        ivar: &Sym,
        owner: Option<&str>,
        method_name: &Sym,
    ) -> Res<bool> {
        let Some(ancestors) = self.builder.factory.builder.ancestor_chain(singleton, true) else {
            return Ok(false);
        };
        let bodies = self.class_side_bodies(singleton);
        for (ancestor, _) in ancestors {
            for writer in self
                .postconditions
                .may_write_methods(&ancestor, ivar.as_str())
            {
                let memo = owner == Some(ancestor.as_ref()) && writer == method_name.as_str();
                if memo
                    || (owner.is_none()
                        && self.while_created(ctx, singleton, &writer, &mut BTreeSet::new())?)
                {
                    continue;
                }
                let mut found = bodies.iter().filter(|(name, method, _)| {
                    name.as_str() == ancestor.as_ref() && method.as_str() == writer
                });
                let readable = matches!(
                    (found.next(), found.next()),
                    (Some((_, _, Some(body))), None) if !body.writes.contains(ivar)
                );
                if !readable {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// `ClassMemos.hash_held?`: a hash memo's record, itself or kept by the
    /// object a class body set the ivar to.
    pub(crate) fn hash_held(
        &mut self,
        ctx: &Context,
        singleton: &str,
        ivar: &str,
        ty: TypeId,
    ) -> Res<bool> {
        let steep = &self.builder.factory.steep;
        if steep.kind(ty) == steep.k.record {
            return Ok(true);
        }
        if crate::types::state_in(steep, ty).is_none() {
            return Ok(false);
        }
        Ok(self.forwarded_hash(ctx, singleton, ivar)?.is_some())
    }

    /// `ClassMemos.forwarded_hash`: the ivar of an object `born_object`
    /// keeps, where it holds a hash the object forwards to.
    pub(crate) fn forwarded_hash(
        &mut self,
        ctx: &Context,
        singleton: &str,
        ivar: &str,
    ) -> Res<Option<String>> {
        let steep = &self.builder.factory.steep;
        let own = steep.kind(ctx.self_type()) == steep.k.singleton
            && steep.types.text(steep.atom(ctx.self_type())) == singleton;
        let ty = if own {
            ctx.env.name(ivar)
        } else {
            ctx.env
                .class_states
                .get(singleton)
                .and_then(|state| state.iter().find(|(name, _)| name == ivar))
                .map(|&(_, ty)| ty)
        };
        let Some(ty) = ty else { return Ok(None) };
        if self.forwarded_record(ty).is_none() {
            return Ok(None);
        }
        let state = crate::types::state_in(&self.builder.factory.steep, ty);
        let instance = state.map(|state| self.builder.factory.steep.kids(state)[0]);
        Ok(self
            .born_object(ctx, singleton, ivar, instance)?
            .then(|| ivar.to_string()))
    }

    /// `ForwardedHash.nested`: the ivar of `instance` whose hash
    /// `instance#[]` hands back an element of.
    pub(crate) fn forwarded_nested(&mut self, instance: &str) -> Option<Sym> {
        let (_, body) = self.resolved_body(instance, false, "[]")?;
        let memo = body.hands_back_element?.memo;
        memo.as_str().starts_with('@').then_some(memo)
    }

    /// `ForwardedHash.record`: the record the object `ty` is a state of
    /// keeps in its nested hash.
    pub(crate) fn forwarded_record(&mut self, ty: TypeId) -> Option<TypeId> {
        let state = crate::types::state_in(&self.builder.factory.steep, ty)?;
        let back = self.builder.factory.steep.kids(state)[0];
        let class = self.atom_text(back);
        let nested = self.forwarded_nested(&class)?;
        let steep = &self.builder.factory.steep;
        crate::types::state_ivars(steep, state)
            .into_iter()
            .find(|(name, _)| name == nested.as_str())
            .map(|(_, record)| record)
            .filter(|&record| steep.kind(record) == steep.k.record)
    }

    /// `ForwardedHash.store`: `(key index, value index)` where
    /// `method_name` stores into the hash `instance` keeps in `nested`:
    /// itself, or by a `super` in a block handed to a method that runs it
    /// once.
    pub(crate) fn forwarded_store(
        &mut self,
        instance: &str,
        nested: &Sym,
        method_name: &str,
    ) -> Option<(usize, usize)> {
        let (owner, body) = self.resolved_body(instance, false, method_name)?;
        self.forwarded_store_of(instance, nested, method_name, &owner, &body)
    }

    fn forwarded_store_of(
        &mut self,
        instance: &str,
        nested: &Sym,
        method_name: &str,
        owner: &str,
        body: &Body,
    ) -> Option<(usize, usize)> {
        if let Some((ivar, key, value)) = &body.stores_element {
            if ivar == nested {
                return Some((*key, *value));
            }
        }
        let (holder, runner) = body.block_super.clone()?;
        let held = self
            .builder
            .factory
            .builder
            .build_instance(&instance.into())
            .ok()?
            .variable_types()
            .into_iter()
            .find(|(tag, name, _)| *tag == "IV" && name.as_ref() == holder.as_str())
            .map(|(_, _, ty)| ty)?;
        let held = self.builder.factory.ty(held);
        if !self.runs_once(held, runner.as_str()) {
            return None;
        }
        let (owner, body) = self.super_body(instance, owner, method_name)?;
        self.forwarded_store_of(instance, nested, method_name, &owner, &body)
    }

    /// `ForwardedHash.super_body`: the body a `super` in `owner`'s
    /// `method_name` reaches, on `instance`.
    fn super_body(
        &mut self,
        instance: &str,
        owner: &str,
        method_name: &str,
    ) -> Option<(String, Body)> {
        let ancestors = self
            .builder
            .factory
            .builder
            .ancestor_chain(instance, false)?;
        let index = ancestors
            .iter()
            .position(|(name, _)| name.as_ref() == owner)?;
        let bindings = self.bindings.borrow();
        let (source, _) = ancestors[index + 1..]
            .iter()
            .find(|(name, singleton)| bindings.defines(name, method_name, *singleton))?;
        match bindings
            .methods_of(source)?
            .get(&Sym::new(method_name))?
            .as_slice()
        {
            [Some(body)] => Some((source.to_string(), body.clone())),
            _ => None,
        }
    }

    /// `ForwardedHash.store_names`: every method of `instance` that stores
    /// into the hash it keeps in `nested`. A store through a `super` in a
    /// block runs only where the block runs once (`BlockRun.runs_once?`),
    /// which no postcondition says.
    fn store_names(&mut self, instance: &str, nested: &Sym) -> BTreeSet<Sym> {
        let Some(ancestors) = self
            .builder
            .factory
            .builder
            .instance_ancestor_names(instance)
        else {
            return BTreeSet::new();
        };
        let mut names = BTreeSet::new();
        for ancestor in ancestors {
            let methods: Vec<Sym> = self
                .bindings
                .borrow()
                .methods_of(&ancestor)
                .map(|methods| methods.keys().cloned().collect())
                .unwrap_or_default();
            for name in methods {
                if self
                    .forwarded_store(instance, nested, name.as_str())
                    .is_some()
                {
                    names.insert(name);
                }
            }
        }
        names
    }

    /// `ClassMemos.born_object`: an object a statement of the class body
    /// sets `ivar` to with `Klass.new`, kept where nothing else names it.
    fn born_object(
        &mut self,
        ctx: &Context,
        singleton: &str,
        ivar: &str,
        instance: Option<TypeId>,
    ) -> Res<bool> {
        let Some(instance) = instance else {
            return Ok(false);
        };
        let steep = &self.builder.factory.steep;
        if steep.kind(instance) != steep.k.name_instance {
            return Ok(false);
        }
        let class = steep.types.text(steep.atom(instance)).to_string();
        let born = self
            .bindings
            .borrow()
            .born_objects
            .get(singleton.trim_start_matches("::"))
            .is_some_and(|ivars| ivars.contains_key(&Sym::new(ivar)));
        if !born
            && !self
                .inherited_births(ctx, singleton)?
                .contains(&Sym::new(ivar))
        {
            return Ok(false);
        }
        if !self.fresh(ctx, &class)? || !self.slot_written_only_by(singleton, ivar, None, None) {
            return Ok(false);
        }
        let stores = match self.forwarded_nested(&class) {
            Some(nested) => self.store_names(&class, &nested),
            None => BTreeSet::new(),
        };
        self.confined(ctx, singleton, &class, ivar, &BTreeSet::new(), &stores)
    }

    /// `ClassMemos.born`: a class body setting a hash it keeps
    /// (`born_hash`) to `{}` leaves it holding the empty record; one setting
    /// an object it keeps (`born_object`) to `Klass.new`, what `Klass.new`
    /// holds (`fresh_state`).
    pub(crate) fn born(&mut self, (ty, ctx): Pair, ivar: &str, value: &Tree) -> Res<Pair> {
        let steep = &self.builder.factory.steep;
        if ctx.method.is_some() || steep.kind(ctx.self_type()) != steep.k.singleton {
            return Ok((ty, ctx));
        }
        let singleton = steep.types.text(steep.atom(ctx.self_type())).to_string();
        let Some(state) = self.born_state(&ctx, &singleton, ivar, value, ty)? else {
            return Ok((ty, ctx));
        };
        let env = ctx.env.refine_types(&[], &[(ivar.to_string(), state)], &[]);
        Ok((ty, ctx.with_env(env)))
    }

    /// `ClassMemos.born_state`: the empty record a hash the class keeps
    /// (`born_hash`) is set to with `{}`, or what an object it keeps
    /// (`born_object`) holds when set to `Klass.new`.
    pub(crate) fn born_state(
        &mut self,
        ctx: &Context,
        singleton: &str,
        ivar: &str,
        value: &Tree,
        ty: TypeId,
    ) -> Res<Option<TypeId>> {
        if value.kind == "hash"
            && value.children.is_empty()
            && self.born_hash(ctx, singleton, ivar)?
        {
            let steep = &mut self.builder.factory.steep;
            return Ok(Some(steep.intern(steep.k.record, "", &[])));
        }
        if !fresh_object(value) {
            return Ok(None);
        }
        let steep = &self.builder.factory.steep;
        let instance = crate::types::state_in(steep, ty).map_or(ty, |state| steep.kids(state)[0]);
        if !self.born_object(ctx, singleton, ivar, Some(instance))? {
            return Ok(None);
        }
        self.fresh_object_state(ctx, instance)
    }

    /// `ClassMemos.born_hash`: a hash a statement of the class body sets
    /// `ivar` to, written by nothing else, and only read and stored into.
    pub(crate) fn born_hash(&mut self, ctx: &Context, singleton: &str, ivar: &str) -> Res<bool> {
        let born = self
            .bindings
            .borrow()
            .born_hashes
            .get(singleton.trim_start_matches("::"))
            .is_some_and(|ivars| ivars.contains_key(&Sym::new(ivar)));
        if !born || !self.slot_written_only_by(singleton, ivar, None, None) {
            return Ok(false);
        }
        let allowed: Vec<&str> = READS.iter().chain(HASH_STORES).copied().collect();
        let uses = self.uses_on(ctx, ivar, singleton, true)?;
        Ok(uses
            .iter()
            .all(|usage| self.use_within(usage, &allowed, false)))
    }

    /// `ClassMemos.fresh?`: `Klass.new` hands back an object nothing else
    /// holds.
    pub(crate) fn fresh(&mut self, ctx: &Context, instance: &str) -> Res<bool> {
        let Some(chain) = self.initialize_chain(instance) else {
            return Ok(false);
        };
        self.fresh_chain(ctx, instance, &chain, Some("()"))
    }

    /// `MemoSlots.written_only_by?`: no ancestor of the class object has a
    /// method but `owner`'s `method_name` that may write an ivar slot; a
    /// class variable is written by what the registry reads.
    pub(crate) fn slot_written_only_by(
        &mut self,
        singleton: &str,
        slot: &str,
        owner: Option<&str>,
        method_name: Option<&str>,
    ) -> bool {
        if slot.starts_with("@@") {
            return self.class_variable_written_only_by(slot, owner, method_name);
        }
        let builder = &mut self.builder.factory.builder;
        if builder.build_singleton(&singleton.into()).is_err() {
            return false;
        }
        let Some(ancestors) = builder.ancestor_chain(singleton, true) else {
            return false;
        };
        let owner = owner.map(|o| o.trim_start_matches("::"));
        ancestors.iter().all(|(name, _)| {
            let name = name.as_ref().trim_start_matches("::");
            let except = (Some(name) == owner).then_some(method_name).flatten();
            !self.postconditions.may_write(name, slot, except)
        })
    }

    /// `MemoSlots.class_variable_written_only_by?`.
    fn class_variable_written_only_by(
        &mut self,
        cvar: &str,
        owner: Option<&str>,
        method_name: Option<&str>,
    ) -> bool {
        let writes = self
            .bindings
            .borrow()
            .cvar_writes_of(Some(&[Sym::new(cvar)].into_iter().collect()));
        let writes: Vec<_> = writes
            .into_iter()
            .filter(|(class_name, _, _)| self.shares_slot(class_name, owner))
            .collect();
        let method_name = method_name.map(Sym::new);
        let (memos, others): (Vec<_>, Vec<_>) = writes
            .into_iter()
            .partition(|(_, name, memo)| *memo && *name == method_name);
        let bindings = self.bindings.borrow();
        memos.len() == 1
            && others.iter().all(|(_, name, _)| {
                name.as_ref().is_some_and(|name| {
                    Some(name) != method_name.as_ref() && bindings.uses_of(name.as_str()).is_empty()
                })
            })
    }

    /// `MemoSlots.shares_slot?`: one class descends from the other; any
    /// where the name is unknown.
    fn shares_slot(&mut self, class_name: &str, owner: Option<&str>) -> bool {
        let name = format!("::{class_name}");
        let Some(owner) = owner else { return true };
        if !self.builder.factory.builder.env().contains_class(&name) {
            return true;
        }
        let builder = &mut self.builder.factory.builder;
        let descends = |builder: &mut steep_rbs::definition::Builder<'_>, sub: &str, sup: &str| {
            builder
                .instance_ancestor_names(sub)
                .is_none_or(|ancestors| ancestors.iter().any(|a| a.as_ref() == sup))
        };
        descends(builder, &name, owner) || descends(builder, owner, &name)
    }

    /// `ClassMemos.confined?`: every use of `name` whose receiver may be the
    /// class is one this follows.
    pub(crate) fn confined(
        &mut self,
        ctx: &Context,
        singleton: &str,
        instance: &str,
        name: &str,
        forwarders: &BTreeSet<String>,
        stores: &BTreeSet<Sym>,
    ) -> Res<bool> {
        for usage in self.uses_on(ctx, name, singleton, true)? {
            if let Some(forwarder) = &usage.forwarded_by {
                let forwarder = forwarder.as_str();
                if forwarder == name || forwarders.contains(forwarder) {
                    continue;
                }
                let mut deeper = forwarders.clone();
                deeper.insert(name.to_string());
                if !self.confined(ctx, singleton, instance, forwarder, &deeper, stores)? {
                    return Ok(false);
                }
                continue;
            }
            let kind = usage.kind.as_ref().map_or("", Sym::as_str);
            if kind == "escape" {
                return Ok(false);
            }
            let called = usage.called.clone().unwrap_or_else(|| Sym::new(""));
            if kind == "yielded" {
                if !self.bindings.borrow().replayed_everywhere(&called) {
                    return Ok(false);
                }
                continue;
            }
            if forwarders.is_empty() && stores.contains(&called) {
                continue;
            }
            let Some(effect) = self.kept_effect(ctx, instance, false, called.as_str())? else {
                return Ok(false);
            };
            if !(effect.reads_only || (kind == "statement" && forwarders.is_empty())) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether creating `singleton`'s class runs an `inherited` the project
    /// writes: one its superclass answers to, by its own `def self.` or by a
    /// module it extends. What the class itself extends comes later.
    pub(crate) fn superclass_hooks(&mut self, singleton: &str) -> bool {
        let ancestors = self
            .builder
            .factory
            .builder
            .ancestor_chain(singleton, true)
            .unwrap_or_default();
        let bindings = self.bindings.borrow();
        ancestors
            .iter()
            .skip_while(|(_, on_class)| !on_class)
            .skip(1)
            .skip_while(|(_, on_class)| !on_class)
            .take_while(|(name, on_class)| *on_class || name.trim_start_matches("::") != "Class")
            .any(|(name, on_class)| bindings.defines(name, "inherited", *on_class))
    }

    /// `ClassMemos.entered_class`: the memos' ivars start `nil` in the one
    /// class body that runs code, where no `inherited` of the project's has
    /// run on the class first, unless that hook is checked ahead of the body.
    pub(crate) fn entered_class(&mut self, ctx: Context, inherited_runs: bool) -> Res<Context> {
        let steep = &self.builder.factory.steep;
        if steep.kind(ctx.self_type()) != steep.k.singleton {
            return Ok(ctx);
        }
        let singleton = steep.types.text(steep.atom(ctx.self_type())).to_string();
        if self.bindings.borrow().class_body_count(&singleton) > 1 {
            return Ok(ctx);
        }
        let hooked = self.superclass_hooks(&singleton)
            || self
                .bindings
                .borrow()
                .defines(&singleton, "inherited", true);
        if !inherited_runs && hooked {
            return Ok(ctx);
        }
        let mut memos: Vec<Sym> = self
            .class_side_bodies(&singleton)
            .iter()
            .filter_map(|(_, _, body)| body.as_ref()?.memoizes.clone())
            .collect();
        {
            let bindings = self.bindings.borrow();
            let relative = singleton.trim_start_matches("::");
            for table in [&bindings.born_hashes, &bindings.born_objects] {
                for (ivar, how) in table.get(relative).into_iter().flatten() {
                    if how.as_str() == "or_asgn" {
                        memos.push(ivar.clone());
                    }
                }
            }
        }
        if inherited_runs {
            memos.extend(self.inherited_births(&ctx, &singleton)?);
        }
        if memos.is_empty() {
            return Ok(ctx);
        }
        let k = self.builder.factory.steep.k.nil;
        let nil = self.builder.factory.steep.base(k);
        let ivars: Vec<(String, TypeId)> = memos
            .into_iter()
            .map(|ivar| (ivar.as_str().to_string(), nil))
            .collect();
        let env = ctx.env.refine_types(&[], &ivars, &[]);
        Ok(ctx.with_env(env))
    }

    /// `ClassStates.held`: the ivars of the class object whose state the env
    /// knows, kept where a memo keeps them or a class body built them, and
    /// otherwise as they hold under any name.
    pub(crate) fn class_held(
        &mut self,
        ctx: &Context,
        singleton: &str,
    ) -> Res<Vec<(String, TypeId)>> {
        let memos = self.memo_ivars(singleton);
        let held = self.self_ivars(ctx);
        let mut kept = Vec::new();
        for (ivar, ty) in held {
            let state = crate::types::state_in(&self.builder.factory.steep, ty);
            let back = state.map(|state| self.builder.factory.steep.kids(state)[0]);
            let value = if memos.contains(&Sym::new(ivar.as_str()))
                || self.born_object(ctx, singleton, &ivar, back)?
            {
                ty
            } else {
                self.settled(ctx, ty)?
            };
            if crate::types::state_in(&self.builder.factory.steep, value).is_some() {
                kept.push((ivar, value));
            }
        }
        Ok(kept)
    }
}
