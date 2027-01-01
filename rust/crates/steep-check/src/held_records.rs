//! `HashMutation.held_record`: the record a hash handed to `Klass.new` is,
//! where `initialize` keeps it in an ivar and nothing but the object can
//! change it — read off what the project's methods do with the ivar
//! (`HashMutation.writes_to`), what runs only while an object is built
//! (`Specializations::RunsWhileBuilt`) and what nothing calls
//! (`Specializations::UnreachedMethods`).
//!
//! No specialization is recorded, so no receiver site has a type
//! (`Specializations::Receivers.receiver_of`): only an escaping use names
//! the class it may run on.

use std::collections::BTreeSet;

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use std::cell::RefCell;

use crate::builder::{Builder, Config};
use crate::construction::{Construction, Context, Typing, UNSUPPORTED};
use crate::constructor_bindings::registry::INITIALIZERS;
use crate::constructor_bindings::Sym;
use crate::constructor_bindings::{Body, Use};
use crate::logic::Interpreter;
use crate::object_states::{READS, WRITES};

fn kind_is(usage: &Use, kind: &str) -> bool {
    usage.kind.as_ref().is_some_and(|k| k.as_str() == kind)
}

fn called(usage: &Use) -> &str {
    usage.called.as_ref().map_or("", Sym::as_str)
}

/// `HashMutation.use_within?`.
pub(crate) fn use_within(
    registry: &crate::literal_method_registry::LiteralMethodRegistry,
    usage: &Use,
    allowed: &[&str],
    elements: bool,
) -> bool {
    if kind_is(usage, "escape") || (!elements && !usage.element_calls.is_empty()) {
        return false;
    }
    let suffix = format!("#{}", called(usage));
    let names: Vec<&&str> = allowed
        .iter()
        .filter(|key| key.ends_with(&suffix))
        .collect();
    !names.is_empty()
        && names
            .iter()
            .all(|key| !crate::record_fold::hash_blocked(registry, key))
}

/// `HashMutation.confined?`: each use only reads the hash or stores into it.
pub(crate) fn confined(
    registry: &crate::literal_method_registry::LiteralMethodRegistry,
    uses: &[&Use],
) -> bool {
    let allowed: Vec<&str> = crate::object_states::READS
        .iter()
        .chain(crate::record_fold::STORES)
        .copied()
        .collect();
    uses.iter()
        .all(|usage| use_within(registry, usage, &allowed, false))
}

impl Construction<'_, '_> {
    /// `HashMutation.held_record` of a state built where one local holds
    /// it (`followed`).
    pub(crate) fn held_record(
        &mut self,
        ctx: &Context,
        instance: &str,
        ivar: &str,
        argument: &Tree,
        followed: bool,
    ) -> Res<Option<TypeId>> {
        let record = match argument.kind {
            "hash" => self.site_written_record(argument, None)?,
            "lvar" => self.held_local_record(ctx, argument),
            _ => None,
        };
        let Some(record) = record else {
            return Ok(None);
        };
        let Some(record) = self.storable(record) else {
            return Ok(None);
        };
        self.mutation_held(ctx, instance, ivar, record, followed)
    }

    /// `HashMutation.held_local_record`.
    pub(crate) fn held_local_record(&mut self, ctx: &Context, node: &Tree) -> Option<TypeId> {
        let name = crate::local_assignments::sym(node.children.first())?;
        let method = ctx.method.clone()?;
        if !self.held_local(ctx, &method, &name) {
            return None;
        }
        let ty = self.typing.borrow().type_of(node)?;
        let steep = &self.builder.factory.steep;
        (steep.kind(ty) == steep.k.record).then_some(ty)
    }

    /// `HashMutation.storable`: `record` as a state may hold it.
    pub(crate) fn storable(&mut self, record: TypeId) -> Option<TypeId> {
        let fields = self.builder.factory.steep.kids(record).to_vec();
        let mut stored = Vec::new();
        for field in fields {
            let steep = &self.builder.factory.steep;
            let (kind, atom, value) = (steep.kind(field), steep.atom(field), steep.kids(field)[0]);
            let value = self.storable_value(value)?;
            stored.push(
                self.builder
                    .factory
                    .steep
                    .types
                    .intern(kind, atom, &[value]),
            );
        }
        let k = self.builder.factory.steep.k.record;
        Some(self.builder.factory.steep.intern(k, "", &stored))
    }

    /// `HashMutation.held`: the record a state may hold in `ivar`, where every
    /// value it holds is one a state may hold and the project's methods only
    /// read the ivar's hash or write it by key. One a local holds
    /// (`followed`) is the record itself; any other, the record each of
    /// those writes may or may not have changed.
    pub(crate) fn mutation_held(
        &mut self,
        ctx: &Context,
        instance: &str,
        ivar: &str,
        held: TypeId,
        followed: bool,
    ) -> Res<Option<TypeId>> {
        let steep = &self.builder.factory.steep;
        let state = crate::types::contents_state(steep, held).then_some(held);
        let record = state.map_or(held, |state| steep.kids(state)[1]);
        if steep.kind(record) != steep.k.record {
            return Ok(None);
        }
        let values: Vec<TypeId> = steep
            .kids(record)
            .iter()
            .map(|&f| steep.kids(f)[0])
            .collect();
        if !values.iter().all(|&value| self.record_value(value)) {
            return Ok(None);
        }
        let Some(writes) = self.writes_to(ctx, instance, ivar, false)? else {
            return Ok(None);
        };
        let mut record = record;
        if !followed {
            let value = self.declared_value(instance, ivar);
            for usage in &writes {
                let Some(widened) = self.widened_by(record, usage, value) else {
                    return Ok(None);
                };
                record = widened;
            }
        }
        Ok(Some(match state {
            Some(state) => {
                let steep = &mut self.builder.factory.steep;
                let back = steep.kids(state)[0];
                let ivars = crate::types::state_ivars(steep, state);
                crate::types::object_state(steep, back, Some(record), ivars)
            }
            None => record,
        }))
    }

    /// `HashMutation.declared_value`: the value type the ivar's declared
    /// hash holds, `untyped` for any other.
    fn declared_value(&mut self, instance: &str, ivar: &str) -> TypeId {
        let k = self.builder.factory.steep.k.name_instance;
        let back = self.builder.factory.steep.intern(k, instance, &[]);
        let declared = self.declared_on(back, ivar);
        let steep = &self.builder.factory.steep;
        if steep.kind(declared) == steep.k.name_instance
            && steep.types.text(steep.atom(declared)) == "::Hash"
            && steep.kids(declared).len() == 2
        {
            return steep.kids(declared)[1];
        }
        self.base_of(|k| k.any)
    }

    /// `HashMutation.kept_in_ivar`: a record a local holds, kept in `ivar` of
    /// `self` too by a call that answers it, as the writes any body may make
    /// through the ivar leave it; `None` where one is not a literal-key write.
    pub(crate) fn kept_in_ivar(
        &mut self,
        ctx: &Context,
        ivar: &str,
        record: TypeId,
    ) -> Res<Option<TypeId>> {
        let steep = &self.builder.factory.steep;
        if steep.kind(record) != steep.k.record
            || !steep
                .kids(record)
                .iter()
                .all(|&field| self.record_value(steep.kids(field)[0]))
        {
            return Ok(None);
        }
        let mut instance = ctx.self_type();
        if steep.kind(instance) == steep.k.object_state {
            instance = steep.kids(instance)[0];
        }
        if steep.kind(instance) != steep.k.name_instance {
            return Ok(None);
        }
        let instance = steep.types.text(steep.atom(instance)).to_string();
        let Some(below) = self
            .descendants
            .descendants(&instance, crate::reflection::MAX_DESCENDANTS)
        else {
            return Ok(None);
        };
        let names: Vec<String> = std::iter::once(instance.clone())
            .chain(below.iter().map(|name| name.to_string()))
            .collect();
        let mut writes = Vec::new();
        for name in &names {
            match self.writes_to(ctx, name, ivar, true)? {
                Some(made) => writes.extend(made),
                None => return Ok(None),
            }
        }
        let value = self.declared_value(&instance, ivar);
        let mut held = record;
        for usage in &writes {
            let Some(widened) = self.widened_by(held, usage, value) else {
                return Ok(None);
            };
            held = widened;
        }
        Ok(Some(held))
    }

    /// `HashMutation.built_only?`: a method that writes nothing on an object
    /// once it is built, running only while it is (`RunsWhileBuilt.only?`)
    /// or on no call the project makes (`UnreachedMethods.unreached?`).
    pub(crate) fn built_only(&mut self, ctx: &Context, instance: &str, name: &str) -> Res<bool> {
        Ok(
            self.runs_while_built(ctx, instance, name, &BTreeSet::new())?
                || self.method_unreached(ctx, instance, false, name, &BTreeSet::new())?,
        )
    }

    /// Whether the project writes a call that may run `name`, or Ruby runs it.
    pub(crate) fn may_run(&mut self, name: &str) -> bool {
        INITIALIZERS.contains(&name)
            || self.called_implicitly(name)
            || self.bindings.borrow().may_call(&Sym::new(name))
    }

    /// `HashMutation.writes_to`: the writes made to `ivar`'s hash, where no
    /// method of `instance` but `initialize` assigns `ivar` or lets its hash
    /// out, and every other use only reads it or writes it by key. `kept`:
    /// the writes a hash kept in the ivar meets, construction's included.
    pub(crate) fn writes_to(
        &mut self,
        ctx: &Context,
        instance: &str,
        ivar: &str,
        kept: bool,
    ) -> Res<Option<Vec<Use>>> {
        let Some(ancestors) = self.builder.factory.builder.ancestor_chain(instance, false) else {
            return Ok(None);
        };
        let ancestors: Vec<String> = ancestors
            .into_iter()
            .map(|(name, _)| name.to_string())
            .collect();
        let mut writes = Vec::new();
        for (index, ancestor) in ancestors.iter().enumerate() {
            let bodies = self.bindings.borrow().possible_bodies(ancestor);
            for (name, bodies) in bodies {
                let initializing =
                    self.runs_while_built(ctx, instance, name.as_str(), &BTreeSet::new())?;
                if (initializing && !kept)
                    || self.copies_source_body(&ancestors[index..], name.as_str())
                    || (!initializing
                        && self.method_unreached(
                            ctx,
                            instance,
                            false,
                            name.as_str(),
                            &BTreeSet::new(),
                        )?)
                {
                    continue;
                }
                for body in &bodies {
                    let made = self.body_writes(
                        ctx,
                        instance,
                        ivar,
                        name.as_str(),
                        body.as_ref(),
                        kept,
                        initializing,
                    )?;
                    match made {
                        Some(made) => writes.extend(made),
                        None => return Ok(None),
                    }
                }
            }
        }
        Ok(Some(writes))
    }

    /// `HashMutation.body_writes`.
    #[allow(clippy::too_many_arguments)]
    fn body_writes(
        &mut self,
        ctx: &Context,
        instance: &str,
        ivar: &str,
        name: &str,
        body: Option<&Body>,
        kept: bool,
        assigns: bool,
    ) -> Res<Option<Vec<Use>>> {
        let Some(body) = body else {
            return Ok(None);
        };
        let ivar = Sym::new(ivar);
        if body.returns.as_ref() == Some(&ivar) {
            let uses = if kept {
                let every = self.bindings.borrow().every_use_of(name).to_vec();
                self.not_elsewhere(ctx, every, instance, false)?
            } else {
                self.uses_on(ctx, name, instance, false)?
            };
            return Ok(self.reader_writes(&uses, name, kept));
        }
        if body.handed.contains(&ivar) || (body.writes.contains(&ivar) && !assigns) {
            return Ok(None);
        }
        let own = body.ivar_uses.get(&ivar).cloned().unwrap_or_default();
        let allowed: Vec<&str> = READS.iter().chain(WRITES).copied().collect();
        if !own
            .iter()
            .all(|usage| !kind_is(usage, "yielded") && self.use_within(usage, &allowed, false))
        {
            return Ok(None);
        }
        if body.exposes_self_besides_return
            && !own
                .iter()
                .all(|usage| self.reading_use(usage, &BTreeSet::new(), kept))
        {
            return Ok(None);
        }
        Ok(Some(
            own.into_iter()
                .filter(|usage| self.use_within(usage, WRITES, false))
                .collect(),
        ))
    }

    /// `HashMutation.reader_writes`: the direct writes by key made on what
    /// the reader answers, where every other use of it only reads the hash.
    fn reader_writes(&self, uses: &[Use], name: &str, every: bool) -> Option<Vec<Use>> {
        let (writes, rest): (Vec<Use>, Vec<Use>) = uses.iter().cloned().partition(|usage| {
            usage.at.is_some()
                && usage.direct == Some(true)
                && self.use_within(usage, WRITES, false)
        });
        self.reading_uses(&rest, name, &BTreeSet::new(), every)
            .then_some(writes)
    }

    /// `HashMutation.reading_uses?`.
    fn reading_uses(
        &self,
        uses: &[Use],
        name: &str,
        forwarders: &BTreeSet<String>,
        every: bool,
    ) -> bool {
        if forwarders.contains(name) {
            return true;
        }
        let mut forwarders = forwarders.clone();
        forwarders.insert(name.to_string());
        uses.iter()
            .all(|usage| self.reading_use(usage, &forwarders, every))
    }

    /// `HashMutation.reading_use?`. `every`: a forwarder's uses include
    /// those of a reader the registry does not index (`every_use_of`).
    pub(crate) fn reading_use(
        &self,
        usage: &Use,
        forwarders: &BTreeSet<String>,
        every: bool,
    ) -> bool {
        if let Some(forwarded_by) = &usage.forwarded_by {
            let bindings = self.bindings.borrow();
            let uses = if every {
                bindings.every_use_of(forwarded_by.as_str())
            } else {
                bindings.uses_of(forwarded_by.as_str())
            }
            .to_vec();
            drop(bindings);
            return self.reading_uses(&uses, forwarded_by.as_str(), forwarders, every);
        }
        if let Some(handed) = &usage.handed {
            return handed
                .iter()
                .all(|each| self.reading_use(each, forwarders, every));
        }
        !kind_is(usage, "yielded") && self.use_within(usage, READS, true)
    }

    /// `HashMutation.use_within?`.
    pub(crate) fn use_within(&self, usage: &Use, allowed: &[&str], elements: bool) -> bool {
        use_within(self.registry, usage, allowed, elements)
    }

    /// `HashMutation.copies_source_body?`: `name` is an alias the first of
    /// `ancestors` makes of a body one of them defines.
    fn copies_source_body(&self, ancestors: &[String], name: &str) -> bool {
        let bindings = self.bindings.borrow();
        let Some(copied) = bindings.aliased(&ancestors[0], name) else {
            return false;
        };
        ancestors
            .iter()
            .any(|ancestor| bindings.defines(ancestor, copied.as_str(), false))
    }

    /// `Specializations::RunsWhileBuilt.only?`: `name` runs only while an
    /// object of `target` is built.
    fn runs_while_built(
        &mut self,
        ctx: &Context,
        target: &str,
        name: &str,
        visiting: &BTreeSet<String>,
    ) -> Res<bool> {
        if INITIALIZERS.contains(&name) || self.bindings.borrow().initializing(&Sym::new(name)) {
            return Ok(true);
        }
        if visiting.contains(name) || !self.bindings.borrow().used_name(name) {
            return Ok(false);
        }
        let calls = self.calls_on(ctx, name, target, false)?;
        if calls.is_empty() {
            return Ok(false);
        }
        let mut deeper = visiting.clone();
        deeper.insert(name.to_string());
        for call in calls.iter() {
            let owner = call.owner.clone().unwrap_or_default();
            let related = self.related_classes(&owner);
            let related = |class_name: &str| related.contains(class_name);
            if self
                .bindings
                .borrow()
                .literal_receiver_related(call, &related)
            {
                continue;
            }
            let on_self = call.on_self == Some(true) && call.singleton != Some(true);
            let Some(enclosing) = call.enclosing.as_ref().filter(|_| on_self) else {
                return Ok(false);
            };
            if !self.runs_while_built(ctx, target, enclosing.as_str(), &deeper)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The classes the registry keys bodies by that `RunsWhileBuilt.related_to`
    /// relates to `owner`: two classes can share an ivar where one descends
    /// from the other.
    pub(crate) fn related_classes(
        &mut self,
        owner: &str,
    ) -> steep_types::collections::HashSet<String> {
        let names: BTreeSet<String> = {
            let bindings = self.bindings.borrow();
            bindings
                .methods
                .keys()
                .chain(bindings.singleton_methods.keys())
                .chain(bindings.class_body_ivars.keys())
                .cloned()
                .collect()
        };
        if owner.is_empty() {
            return names.into_iter().collect();
        }
        let ancestors = &mut self.builder.factory.builder;
        let owner = format!("::{owner}");
        let owner_ancestors = ancestors.instance_ancestor_set(&owner);
        names
            .into_iter()
            .filter(|name| {
                let name = format!("::{name}");
                ancestors
                    .instance_ancestor_set(&name)
                    .is_none_or(|of_name| of_name.contains(owner.as_str()))
                    || owner_ancestors
                        .as_ref()
                        .is_none_or(|of_owner| of_owner.contains(name.as_str()))
            })
            .collect()
    }

    /// `Specializations::UnreachedMethods.unreached?`: no call of the
    /// project may run `name` on a value of `target`.
    fn method_unreached(
        &mut self,
        ctx: &Context,
        target: &str,
        singleton: bool,
        name: &str,
        visiting: &BTreeSet<(String, String, bool)>,
    ) -> Res<bool> {
        if self.called_implicitly(name) {
            return Ok(false);
        }
        let (calls_empty, may_call) = {
            let bindings = self.bindings.borrow();
            (
                bindings.calls_of(name).is_empty(),
                bindings.may_call(&Sym::new(name)),
            )
        };
        if !may_call {
            return Ok(true);
        }
        if calls_empty {
            return Ok(false);
        }
        for call in self.calls_on(ctx, name, target, singleton)?.iter() {
            if !self.inside_unreached(ctx, call, visiting)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `UnreachedMethods.inside_unreached?`.
    pub(crate) fn inside_unreached(
        &mut self,
        ctx: &Context,
        call: &Use,
        visiting: &BTreeSet<(String, String, bool)>,
    ) -> Res<bool> {
        let Some(method) = call.enclosing.as_ref().map(|m| m.as_str().to_string()) else {
            return Ok(false);
        };
        let owner = call.owner.clone().unwrap_or_default();
        let singleton = call.singleton == Some(true);
        let initializing = INITIALIZERS.contains(&method.as_str())
            || self
                .bindings
                .borrow()
                .initializing(&Sym::new(method.as_str()));
        if owner.is_empty() || initializing || self.checked_here(ctx, call, &method, &owner) {
            return Ok(false);
        }
        let key = (owner.clone(), method.clone(), singleton);
        if visiting.contains(&key) {
            return Ok(true);
        }
        if !self
            .builder
            .factory
            .builder
            .env()
            .contains_class(&format!("::{owner}"))
        {
            return Ok(false);
        }
        let mut deeper = visiting.clone();
        deeper.insert(key);
        self.method_unreached(ctx, &format!("::{owner}"), singleton, &method, &deeper)
    }

    /// `UnreachedMethods.checked_here?`: the call is made in the method
    /// being checked.
    fn checked_here(&self, ctx: &Context, call: &Use, method: &str, owner: &str) -> bool {
        let Some(context) = &ctx.method else {
            return false;
        };
        let steep = &self.builder.factory.steep;
        context.name == method
            && (call.singleton == Some(true)) == (steep.kind(ctx.self_type()) == steep.k.singleton)
            && ctx
                .class_name
                .as_deref()
                .map_or("", |name| name.trim_start_matches("::"))
                == owner
    }

    /// `ClassMemos.called_implicitly?`: a method of `Class` itself, or one
    /// an interface the environment declares at the top level names.
    pub(crate) fn called_implicitly(&mut self, name: &str) -> bool {
        let builder = &mut self.builder.factory.builder;
        if builder
            .build_instance(&"::Class".into())
            .is_ok_and(|definition| definition.method(name).is_some())
        {
            return true;
        }
        builder.top_level_interface_method_names().contains(name)
    }

    /// `Receivers.uses_on`: the uses of `name` whose receiver may be a value
    /// of `target`.
    pub(crate) fn uses_on(
        &mut self,
        ctx: &Context,
        name: &str,
        target: &str,
        singleton: bool,
    ) -> Res<Vec<Use>> {
        let uses = self.bindings.borrow().uses_of(name).to_vec();
        self.not_elsewhere(ctx, uses, target, singleton)
    }

    pub(crate) fn not_elsewhere(
        &mut self,
        ctx: &Context,
        uses: Vec<Use>,
        target: &str,
        singleton: bool,
    ) -> Res<Vec<Use>> {
        let mut kept = Vec::new();
        for usage in uses {
            if !self.elsewhere(ctx, &usage, target, singleton)? {
                kept.push(usage);
            }
        }
        Ok(kept)
    }

    /// `Receivers.elsewhere?`: the use's receiver can be no value of
    /// `target`.
    fn elsewhere(
        &mut self,
        ctx: &Context,
        usage: &Use,
        target: &str,
        singleton: bool,
    ) -> Res<bool> {
        elsewhere(
            self.builder,
            self.typing,
            self.postconditions,
            self.specializations,
            self.underscore_casts,
            ctx,
            usage,
            target,
            singleton,
        )
    }
}

/// `Receivers.elsewhere?`: the use's receiver can be no value of `target`.
/// Only an escaping use of a class's names a receiver.
#[allow(clippy::too_many_arguments)]
pub(crate) fn elsewhere(
    builder: &mut Builder<'_>,
    typing: &RefCell<Typing>,
    postconditions: &crate::postconditions::Store,
    specializations: &crate::specializations::Reader,
    underscore_casts: bool,
    ctx: &Context,
    usage: &Use,
    target: &str,
    singleton: bool,
) -> Res<bool> {
    let ty = if let Some(site) = usage.at.as_ref().or(usage.self_at.as_ref()) {
        let Some(ty) = specializations.receiver_type(site, &mut builder.factory)? else {
            return Ok(false);
        };
        let steep = &builder.factory.steep;
        let any = |t: TypeId| steep.kind(t) == steep.k.any;
        if any(ty) || (steep.kind(ty) == steep.k.union && steep.kids(ty).iter().any(|&t| any(t))) {
            return Ok(true);
        }
        ty
    } else {
        if !kind_is(usage, "escape") {
            return Ok(false);
        }
        let Some(owner) = usage.owner.as_ref().filter(|owner| !owner.is_empty()) else {
            return Ok(false);
        };
        let name = format!("::{owner}");
        if !builder.factory.builder.env().contains_class(&name) {
            return Ok(false);
        }
        builder.factory.instance_type(&name)
    };
    let target = if singleton {
        let k = builder.factory.steep.k.singleton;
        builder.factory.steep.intern(k, target, &[])
    } else {
        builder.factory.instance_type(target)
    };
    let config = Config {
        self_type: Some(ctx.self_type()),
        class_type: ctx.module_type,
        instance_type: ctx.instance_type,
        variable_bounds: ctx.upper_bounds().collect(),
    };
    let typing = typing.borrow();
    let mut interpreter = Interpreter {
        builder,
        typing: &*typing,
        config: &config,
        underscore_casts,
        self_type: Some(ctx.self_type()),
        logic_envs: &typing.logic_envs,
        postconditions,
    };
    match interpreter.type_case_select0(ty, target) {
        Ok((truthy, _)) => Ok(truthy.is_empty()),
        Err(error) if error.starts_with(UNSUPPORTED) => Err(error),
        Err(_) => Ok(false),
    }
}
