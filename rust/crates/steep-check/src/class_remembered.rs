//! `ObjectStates::ClassMemos.remembered`: a memo of a class called on
//! `self` hands back the object its ivar holds, as the env knows it, or,
//! where the ivar is still `nil`, the one it builds (`tracked_memo`); any
//! other call to a memo, the object it settles to (`settled_memo`), and
//! what a hash memo or one of its elements answers (`remembered_hash`,
//! `HashElements`). A call made on what a memo answered moves the object
//! its ivar holds (`remembered_after`).

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::construction::{CallRecord, Construction, Context};
use crate::constructor_bindings::canon::Sym;

fn on_self(node: &Tree) -> bool {
    matches!(node.kind, "send" | "csend") && node.node(0).is_none_or(|r| r.kind == "self")
}

impl Construction<'_, '_> {
    /// `ClassMemos.remembered`: the memo's answer and the env it leaves, or
    /// none where the call is no followed memo's.
    pub(crate) fn remembered(
        &mut self,
        ctx: &Context,
        node: &Tree,
        call: &CallRecord,
    ) -> Res<Option<(TypeId, Option<Context>)>> {
        let (method_name, receiver_type, return_type) = (
            call.method_name.as_str(),
            call.receiver_type,
            call.return_type,
        );
        let steep = &self.builder.factory.steep;
        let singleton = (steep.kind(ctx.self_type()) == steep.k.singleton)
            .then(|| steep.types.text(steep.atom(ctx.self_type())).to_string());
        if let Some(element) = self.hash_element_answered(ctx, node, return_type)? {
            return Ok(Some((element, None)));
        }
        if !on_self(node) {
            return Ok(self
                .settled_memo(ctx, method_name, receiver_type, return_type)?
                .map(|ty| (ty, None)));
        }
        if let Some(singleton) = &singleton {
            if let Some(ivar) = self.tracked_hash_named(ctx, singleton, method_name)? {
                return self.remembered_hash(ctx, method_name, &ivar);
            }
            if self.memo_handed_back(ctx, singleton, method_name, return_type)? {
                return Ok(Some((return_type, None)));
            }
            let instance = self.typing.borrow().nominal_of(node).unwrap_or(return_type);
            let steep = &self.builder.factory.steep;
            let instance =
                crate::types::state_in(steep, instance).map_or(instance, |s| steep.kids(s)[0]);
            if let Some((ivar, instance, wrapped)) =
                self.tracked(ctx, singleton, method_name, instance, None)?
            {
                let current = ctx.env.name(&ivar);
                let steep = &self.builder.factory.steep;
                let unset = current.is_some_and(|c| steep.kind(c) == steep.k.nil);
                let state = match current.and_then(|c| crate::types::state_in(steep, c)) {
                    Some(state) => Some(state),
                    None if unset && !wrapped => self.fresh_object_state(ctx, instance)?,
                    None if unset => self.wrapped_memo_built(ctx, node, call, &ivar)?,
                    None => None,
                };
                if let Some(state) = state {
                    let env = ctx.env.refine_types(&[], &[(ivar, state)], &[]);
                    return Ok(Some((state, Some(ctx.with_env(env)))));
                }
            }
        }
        Ok(self
            .settled_memo(ctx, method_name, receiver_type, return_type)?
            .map(|ty| (ty, None)))
    }

    /// `ClassMemos.built` of a memo whose object is wrapped in calls first:
    /// what the memo's own check, entered with the ivar `nil`, left it
    /// holding.
    fn wrapped_memo_built(
        &mut self,
        ctx: &Context,
        node: &Tree,
        call: &CallRecord,
        ivar: &str,
    ) -> Res<Option<TypeId>> {
        let Some(key) = self.body_key(ctx, call, node)? else {
            return Ok(None);
        };
        let Some(arguments) = self.call_site_arguments(ctx, node, call)? else {
            return Ok(None);
        };
        let Some(exit) = self.recorded_exit(ctx, &key, &arguments)? else {
            return Ok(None);
        };
        let Some(value) = exit
            .ivars
            .iter()
            .find(|(name, _)| name == ivar)
            .map(|(_, value)| *value)
        else {
            return Ok(None);
        };
        match value {
            crate::specializations::Value::Type(ty) => {
                Ok(crate::types::state_in(&self.builder.factory.steep, ty))
            }
            crate::specializations::Value::Unrepresentable => Err(format!(
                "{} a closed block in an exit",
                crate::construction::UNSUPPORTED
            )),
        }
    }

    /// `ClassMemos.fresh_state` as the object state it answers, its ivars
    /// none where nothing is known.
    pub(crate) fn fresh_object_state(
        &mut self,
        ctx: &Context,
        instance: TypeId,
    ) -> Res<Option<TypeId>> {
        let Some(mut ivars) = self.fresh_state(ctx, instance)? else {
            return Ok(None);
        };
        ivars.sort_by(|a, b| a.0.cmp(&b.0));
        let names: Vec<&str> = ivars.iter().map(|(name, _)| name.as_str()).collect();
        let mut kids = vec![instance];
        kids.extend(ivars.iter().map(|(_, ty)| *ty));
        let k = self.builder.factory.steep.k.object_state;
        Ok(Some(self.builder.factory.steep.intern(
            k,
            &format!("0|{}", names.join(",")),
            &kids,
        )))
    }

    /// `ClassMemos.remembered_after`: a call made on what a memo answered
    /// moves the object its ivar holds. Where nothing was known yet, it is
    /// still that one object, so what the call binds is known from here.
    pub(crate) fn remembered_after(
        &mut self,
        ctx: Context,
        receiver: &Tree,
        receiver_type: TypeId,
        method_name: &str,
        arguments: &[&Tree],
        node: &Tree,
    ) -> Res<Context> {
        let ctx = self.hash_elements_after(ctx, receiver, method_name, arguments, node)?;
        if !on_self(receiver) {
            return Ok(ctx);
        }
        let steep = &self.builder.factory.steep;
        if steep.kind(ctx.self_type()) != steep.k.singleton {
            return Ok(ctx);
        }
        let singleton = steep.types.text(steep.atom(ctx.self_type())).to_string();
        let call = self.typing.borrow().call_of(receiver).cloned();
        let Some(call) = call.filter(|call| call.kind == crate::construction::CallKind::Typed)
        else {
            return Ok(ctx);
        };
        let instance = self
            .typing
            .borrow()
            .nominal_of(receiver)
            .unwrap_or(call.return_type);
        let steep = &self.builder.factory.steep;
        let instance =
            crate::types::state_in(steep, instance).map_or(instance, |s| steep.kids(s)[0]);
        let Some((ivar, instance, _)) =
            self.tracked(&ctx, &singleton, &call.method_name, instance, None)?
        else {
            return Ok(ctx);
        };
        let steep = &mut self.builder.factory.steep;
        let state = match crate::types::state_in(steep, receiver_type) {
            Some(state) => state,
            None => {
                let k = steep.k.object_state;
                steep.intern(k, "0|", &[instance])
            }
        };
        let left = self.changed(&ctx, state, method_name, arguments, node)?;
        Ok(self.remembered_as(ctx, receiver, &ivar, left))
    }

    /// `ClassMemos.remembered_hash`: what the env knows the hash memo
    /// holds, or, where the ivar is still `nil`, the empty hash it stores. A
    /// method keyed on one class reads what that class's body, and its
    /// subclasses' bodies, left it holding (`stored_by_class_bodies`).
    fn remembered_hash(
        &mut self,
        ctx: &Context,
        method_name: &str,
        ivar: &str,
    ) -> Res<Option<(TypeId, Option<Context>)>> {
        let Some(current) = ctx.env.name(ivar) else {
            return Ok(None);
        };
        let steep = &mut self.builder.factory.steep;
        let mut state = if steep.kind(current) == steep.k.nil {
            steep.intern(steep.k.record, "", &[])
        } else {
            current
        };
        if steep.kind(state) != steep.k.record {
            if let Some(stored) = self.stored_by_class_bodies(ctx, method_name, ivar)? {
                state = stored;
            }
        }
        let steep = &self.builder.factory.steep;
        if steep.kind(state) != steep.k.record {
            return Ok(None);
        }
        let env = ctx.env.refine_types(&[], &[(ivar.to_string(), state)], &[]);
        Ok(Some((state, Some(ctx.with_env(env)))))
    }

    /// `ClassMemos.stored_by_class_bodies`: what the hash holds in a method
    /// body run on one class, where every store into it is made by a class
    /// body on its own class and no storing method is one the runtime may
    /// call by itself: under each key, what the bodies of the class and of
    /// each subclass left there.
    fn stored_by_class_bodies(
        &mut self,
        ctx: &Context,
        method_name: &str,
        ivar: &str,
    ) -> Res<Option<TypeId>> {
        if ctx.method.is_none() {
            return Ok(None);
        }
        let Some(exact) = self.exact_self(ctx) else {
            return Ok(None);
        };
        let name = {
            let steep = &self.builder.factory.steep;
            let kind = steep.kind(exact);
            if kind != steep.k.singleton && kind != steep.k.name_instance {
                return Ok(None);
            }
            steep.types.text(steep.atom(exact)).to_string()
        };
        let (memo, held) = (Sym::new(method_name), Sym::new(ivar));
        let storing = self.with_closures(ctx, |registry, reaching, in_place| {
            registry.class_body_storing(&memo, &held, reaching, in_place)
        })?;
        let Some(storing) = storing else {
            return Ok(None);
        };
        if self.overrides_class_method(&storing) {
            return Ok(None);
        }
        let Some(descendants) = self
            .descendants
            .descendants(&name, crate::reflection::MAX_DESCENDANTS)
        else {
            return Ok(None);
        };
        let mut records = Vec::new();
        for class in std::iter::once(name).chain(descendants.iter().map(|d| d.to_string())) {
            if self.bindings.borrow().class_body_count(&class) > 1 {
                return Ok(None);
            }
            let left = self.specializations.class_exit(&class, ivar);
            let steep = &mut self.builder.factory.steep;
            let left = match left {
                Some(ty) if steep.kind(ty) != steep.k.nil => ty,
                _ => steep.intern(steep.k.record, "", &[]),
            };
            if steep.kind(left) != steep.k.record {
                return Ok(None);
            }
            records.push(left);
        }
        Ok(Some(self.merged_records(&records)))
    }

    /// `ClassMemos.overrides_class_method?`.
    fn overrides_class_method(&mut self, names: &std::collections::BTreeSet<Sym>) -> bool {
        let builder = &mut self.builder.factory.builder;
        builder
            .build_instance(&"::Class".into())
            .is_ok_and(|definition| {
                names
                    .iter()
                    .any(|name| definition.method(name.as_str()).is_some())
            })
    }

    /// `ClassMemos.merged_records`: each key any record holds, as the union
    /// of what they hold there, required where every one requires it.
    fn merged_records(&mut self, records: &[TypeId]) -> TypeId {
        let fields: Vec<crate::record_fold::Fields> =
            records.iter().map(|&record| self.fields(record)).collect();
        let mut keys: Vec<String> = Vec::new();
        for record in &fields {
            for (key, _, _) in &record.0 {
                if !keys.contains(key) {
                    keys.push(key.clone());
                }
            }
        }
        let mut merged = Vec::new();
        for key in keys {
            let values: Vec<TypeId> = fields
                .iter()
                .filter_map(|record| record.0.iter().find(|(k, _, _)| *k == key).map(|f| f.1))
                .collect();
            let required = fields.iter().all(|record| {
                record
                    .0
                    .iter()
                    .any(|(k, _, required)| *k == key && *required)
            });
            let value = self.builder.factory.steep.union(&values);
            merged.push((key, value, required));
        }
        self.build_record(&crate::record_fold::Fields(merged))
    }

    /// `Allocated.state`: what `Klass.allocate` holds, every ivar the class
    /// declares unset.
    fn allocated_state(&mut self, instance: TypeId) -> Option<TypeId> {
        let class = self.atom_text(instance);
        let definition = self
            .builder
            .factory
            .builder
            .build_instance(&class.as_str().into())
            .ok()?;
        let mut names: Vec<String> = definition
            .variable_types()
            .iter()
            .filter(|(kind, _, _)| *kind == "IV")
            .map(|(_, name, _)| name.to_string())
            .collect();
        names.sort();
        names.dedup();
        let steep = &mut self.builder.factory.steep;
        let nil = steep.base(steep.k.nil);
        let mut kids = vec![instance];
        kids.extend(names.iter().map(|_| nil));
        let k = steep.k.object_state;
        Some(steep.intern(k, &format!("0|{}", names.join(",")), &kids))
    }

    /// `Tap.resolves?`: `method_name` called on `instance` runs
    /// `Kernel#tap`.
    fn tap_resolves(&mut self, ctx: &Context, instance: TypeId, method_name: &str) -> Res<bool> {
        const KEY: &str = "::Kernel#tap";
        let keys = self.method_keys(ctx, instance, method_name, false)?;
        Ok(keys == [KEY] && !self.registry.blocked(KEY))
    }

    /// `ClassMemos.tracked`: `[ivar, instance, wrapped]` for a memo whose
    /// object no code can reach but through a call on it. A memo whose
    /// object is wrapped in calls first builds what its own check left the
    /// ivar holding (`wrapped_memo_built`).
    pub(crate) fn tracked(
        &mut self,
        ctx: &Context,
        singleton: &str,
        method_name: &str,
        instance: TypeId,
        receiver: Option<&str>,
    ) -> Res<Option<(String, TypeId, bool)>> {
        let Some((owner, body)) = self.resolved_body(singleton, true, method_name) else {
            return Ok(None);
        };
        let Some(memo) = body.memo.clone() else {
            return Ok(None);
        };
        let steep = &self.builder.factory.steep;
        if memo.allocated || steep.kind(instance) != steep.k.name_instance {
            return Ok(None);
        }
        let class = steep.types.text(steep.atom(instance)).to_string();
        if !memo
            .names
            .iter()
            .any(|n| n == class.trim_start_matches("::"))
        {
            return Ok(None);
        }
        if memo.by_self && !self.built_here(ctx, &owner, receiver) {
            return Ok(None);
        }
        if !self.fresh(ctx, &class)?
            || !self.slot_written_only_by(
                singleton,
                memo.ivar.as_str(),
                Some(&owner),
                Some(method_name),
            )
        {
            return Ok(None);
        }
        for used in [method_name, memo.ivar.as_str()] {
            if !self.confined(
                ctx,
                singleton,
                &class,
                used,
                &Default::default(),
                &Default::default(),
            )? {
                return Ok(None);
            }
        }
        for wrapper in &memo.wrappers {
            if !self.tap_resolves(ctx, instance, wrapper.as_str())? {
                return Ok(None);
            }
        }
        if !self.memo_fallbacks_falsy(ctx, &memo)? {
            return Ok(None);
        }
        Ok(Some((
            memo.ivar.as_str().to_string(),
            instance,
            !memo.wrappers.is_empty(),
        )))
    }

    /// `ClassMemos.tracked_memo`: the ivar of the memo a call on `self`
    /// reaches, where its object is followed.
    pub(crate) fn tracked_memo(&mut self, ctx: &Context, node: &Tree) -> Res<Option<String>> {
        let steep = &self.builder.factory.steep;
        if steep.kind(ctx.self_type()) != steep.k.singleton {
            return Ok(None);
        }
        let singleton = steep.types.text(steep.atom(ctx.self_type())).to_string();
        let call = self.typing.borrow().call_of(node).cloned();
        let Some(call) = call.filter(|call| call.kind == crate::construction::CallKind::Typed)
        else {
            return Ok(None);
        };
        let instance = self
            .typing
            .borrow()
            .nominal_of(node)
            .unwrap_or(call.return_type);
        let steep = &self.builder.factory.steep;
        let instance =
            crate::types::state_in(steep, instance).map_or(instance, |s| steep.kids(s)[0]);
        Ok(self
            .tracked(ctx, &singleton, &call.method_name, instance, None)?
            .map(|(ivar, _, _)| ivar))
    }

    /// `ClassMemos.on_class`: `[class, ivar, object]` for a call on
    /// another class object to a memo of it, as the env knows that class,
    /// where the memo is followed.
    pub(crate) fn class_memo_on_class(
        &mut self,
        ctx: &Context,
        node: &Tree,
    ) -> Res<Option<(String, String, TypeId)>> {
        let Some(singleton) = self.other_class_receiver(ctx, node) else {
            return Ok(None);
        };
        let Some(method_name) = crate::construction::sym(node.children.get(1)) else {
            return Ok(None);
        };
        let Some(memo) = self
            .resolved_body(&singleton, true, &method_name)
            .and_then(|(_, body)| body.memo)
        else {
            return Ok(None);
        };
        let ivar = memo.ivar.as_str().to_string();
        let steep = &self.builder.factory.steep;
        let Some(state) = crate::hash_elements::class_ivar(ctx, &singleton, &ivar)
            .and_then(|held| crate::types::state_in(steep, held))
        else {
            return Ok(None);
        };
        let back = steep.kids(state)[0];
        let tracked = self.tracked(ctx, &singleton, &method_name, back, Some(&singleton))?;
        Ok(tracked.map(|_| (singleton, ivar, state)))
    }

    /// `ClassMemos.built_here?`.
    pub(crate) fn built_here(&self, ctx: &Context, owner: &str, receiver: Option<&str>) -> bool {
        let steep = &self.builder.factory.steep;
        let exact = match receiver {
            Some(receiver) => Some(receiver.to_string()),
            None => self
                .exact_self(ctx)
                .filter(|&ty| steep.kind(ty) == steep.k.singleton)
                .map(|ty| steep.types.text(steep.atom(ty)).to_string()),
        };
        exact.is_some_and(|name| name == owner)
    }

    /// `ClassMemos.settled_memo`.
    fn settled_memo(
        &mut self,
        ctx: &Context,
        method_name: &str,
        receiver_type: TypeId,
        return_type: TypeId,
    ) -> Res<Option<TypeId>> {
        let steep = &self.builder.factory.steep;
        let self_receiver = steep.kind(receiver_type) == steep.k.self_type;
        let singleton = if self_receiver {
            ctx.self_type()
        } else {
            receiver_type
        };
        if steep.kind(singleton) != steep.k.singleton
            || steep.kind(return_type) != steep.k.name_instance
        {
            return Ok(None);
        }
        let singleton = steep.types.text(steep.atom(singleton)).to_string();
        let class = steep.types.text(steep.atom(return_type)).to_string();
        let Some((owner, body)) = self.resolved_body(&singleton, true, method_name) else {
            return Ok(None);
        };
        let Some(memo) = body.memo.clone() else {
            return Ok(None);
        };
        if !memo.wrappers.is_empty()
            || !memo
                .names
                .iter()
                .any(|n| n == class.trim_start_matches("::"))
        {
            return Ok(None);
        }
        let receiver = (!self_receiver).then_some(singleton.as_str());
        if memo.by_self && !self.built_here(ctx, &owner, receiver) {
            return Ok(None);
        }
        if !self.slot_written_only_by(
            &singleton,
            memo.ivar.as_str(),
            Some(&owner),
            Some(method_name),
        ) {
            return Ok(None);
        }
        if !self.memo_fallbacks_falsy(ctx, &memo)? {
            return Ok(None);
        }
        let state = if memo.allocated {
            self.allocated_state(return_type)
        } else {
            self.fresh_object_state(ctx, return_type)?
        };
        let state = state.unwrap_or(return_type);
        let settled = self.settled(ctx, state)?;
        let steep = &self.builder.factory.steep;
        Ok((steep.kind(settled) == steep.k.object_state).then_some(settled))
    }

    /// `ClassMemos.tracked_hash_named`.
    pub(crate) fn tracked_hash_named(
        &mut self,
        ctx: &Context,
        singleton: &str,
        method_name: &str,
    ) -> Res<Option<String>> {
        if method_name.starts_with('@') {
            if self.born_hash(ctx, singleton, method_name)? {
                return Ok(Some(method_name.to_string()));
            }
            return self.forwarded_hash(ctx, singleton, method_name);
        }
        let Some((owner, body)) = self.resolved_body(singleton, true, method_name) else {
            return Ok(None);
        };
        let Some(ivar) = body.memoized_hash.clone() else {
            return Ok(None);
        };
        if !self.slot_written_only_by(singleton, ivar.as_str(), Some(&owner), Some(method_name)) {
            return Ok(None);
        }
        let allowed: Vec<&str> = crate::object_states::READS
            .iter()
            .chain(crate::record_fold::STORES)
            .copied()
            .collect();
        for name in [method_name, ivar.as_str()] {
            let uses = self.uses_on(ctx, name, singleton, true)?;
            if !uses
                .iter()
                .all(|usage| self.use_within(usage, &allowed, false))
            {
                return Ok(None);
            }
        }
        Ok(Some(ivar.as_str().to_string()))
    }

    /// `ClassMemos.handed_back?`: a method whose every value is one of the
    /// class's tracked memos.
    fn memo_handed_back(
        &mut self,
        ctx: &Context,
        singleton: &str,
        method_name: &str,
        return_type: TypeId,
    ) -> Res<bool> {
        let steep = &self.builder.factory.steep;
        let Some(state) = crate::types::state_in(steep, return_type) else {
            return Ok(false);
        };
        let back = steep.kids(state)[0];
        let Some((_, body)) = self.resolved_body(singleton, true, method_name) else {
            return Ok(false);
        };
        let Some(names) = body.hands_back.clone() else {
            return Ok(false);
        };
        for name in names {
            if self
                .tracked(ctx, singleton, name.as_str(), back, None)?
                .is_none()
            {
                return Ok(false);
            }
        }
        Ok(true)
    }
}
