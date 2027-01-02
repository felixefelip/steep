//! `Specializations.specialized_call`: what a call returns under the
//! argument tuple its site supplies, as the specializations store recorded
//! it, and what a call that may run several bodies returns.

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::arguments::Arguments;
use crate::construction::{CallRecord, Construction, Context, UNSUPPORTED};
use crate::types::Substitution;

impl Construction<'_, '_> {
    /// The return type `specialized_call` gives a typed call made where
    /// `ctx` holds, `None` to keep its own.
    pub(crate) fn specialized_return(
        &mut self,
        ctx: &Context,
        node: &Tree,
        receiver: Option<&Tree>,
        call: &CallRecord,
        block: bool,
    ) -> Res<Option<TypeId>> {
        if is_setter_name(&call.method_name) {
            return Ok(None);
        }
        if let Some(calls) = self.per_receiver(call) {
            let mut types = Vec::new();
            for call in &calls {
                match self.specialized_return(ctx, node, receiver, call, block)? {
                    Some(ty) => types.push(ty),
                    None => return Ok(None),
                }
            }
            return Ok(Some(self.builder.factory.steep.union(&types)));
        }
        let Some(runs) = self.runs(ctx, node, receiver, call.receiver_type, &call.decl_names)?
        else {
            return Ok(None);
        };
        if runs.len() > 1 {
            return self.overridden_call(ctx, node, call, &runs, block);
        }
        if self.specializations.is_empty() {
            return Ok(None);
        }
        let key = runs[0].0.clone();
        let Some(arguments) = self.returned_arguments(ctx, node, call, block)? else {
            return Ok(None);
        };
        let Some(ty) = self.recorded_return(ctx, &key, &arguments)? else {
            return Ok(None);
        };
        let steep = &self.builder.factory.steep;
        if steep.is(ty, steep.k.any) && steep.open_union(call.return_type) {
            return Ok(Some(ty));
        }
        if self.used_as_untyped(ty) {
            return Ok(None);
        }
        if call.initializes {
            let mut built = Vec::new();
            for state in self.union_members(ty) {
                let kept = self.constructed_contents(ctx, node, state, &arguments)?;
                built.push(self.constructed(kept, call.return_type));
            }
            return Ok(Some(self.builder.factory.steep.union(&built)));
        }
        let mut ty = ty;
        if self.builder.factory.steep.mentions_self(ty) {
            if let Some(receiver) = self.receiver_left(ctx, call, &key, &arguments)? {
                ty = self.builder.factory.steep.apply(
                    ty,
                    &Substitution {
                        dictionary: Vec::new(),
                        instance_type: None,
                        module_type: None,
                        self_type: Some(receiver),
                    },
                );
            }
        }
        self.instantiated(call, &key, ty).map(Some)
    }

    /// `CallSiteUnions.body_answer`: what the body of `def_node` answers in
    /// place of its own type, where every call of the method was answered.
    pub(crate) fn body_answer(&mut self, def_node: *const Tree) -> Res<Option<TypeId>> {
        if self.specializations.is_empty() {
            return Ok(None);
        }
        let Some(key) = self.definition_key(def_node) else {
            return Ok(None);
        };
        self.specializations
            .declaration_type(&key, &mut self.builder.factory)
    }

    /// The key `Collector.definitions` gives `def_node` in this file.
    pub(crate) fn definition_key(&mut self, def_node: *const Tree) -> Option<String> {
        let known = self.source.definitions.borrow().clone();
        let keys = match known {
            Some(keys) => keys,
            None => {
                let keys = std::rc::Rc::new(crate::collector::definition_keys(
                    self.source.tree,
                    &self.source.annotations,
                ));
                *self.source.definitions.borrow_mut() = Some(keys.clone());
                keys
            }
        };
        keys.get(&def_node).cloned()
    }

    /// `CallSiteUnions.body_selves`: the `self`s every call runs the body
    /// of `def_node` on, where it is checked on another one.
    pub(crate) fn body_selves(
        &mut self,
        ctx: &Context,
        def_node: *const Tree,
    ) -> Res<Option<Vec<TypeId>>> {
        if self.specializations.is_empty() {
            return Ok(None);
        }
        let Some(key) = self.definition_key(def_node) else {
            return Ok(None);
        };
        let Some(selves) = self
            .specializations
            .selves(&key, &mut self.builder.factory)?
        else {
            return Ok(None);
        };
        Ok((!selves.contains(&ctx.self_type())).then_some(selves))
    }

    /// `Specializations.overridden_call`: what any of the bodies a call may
    /// run returns for its arguments, the receiver's own as the call
    /// resolved it; a body without a record returns what its class declares.
    fn overridden_call(
        &mut self,
        ctx: &Context,
        node: &Tree,
        call: &CallRecord,
        runs: &[(String, TypeId)],
        block: bool,
    ) -> Res<Option<TypeId>> {
        if call.initializes {
            return Ok(None);
        }
        let arguments = if self.specializations.is_empty() {
            None
        } else {
            self.returned_arguments(ctx, node, call, block)?
        };
        let runs = self.answered_first(ctx, runs, arguments.as_ref())?;
        let mut types = Vec::new();
        for (index, (key, receiver)) in runs.iter().enumerate() {
            let recorded = match &arguments {
                Some(arguments) => self
                    .recorded_return(ctx, key, arguments)?
                    .filter(|&ty| !self.builder.factory.steep.mentions_self(ty)),
                None => None,
            };
            let untyped = {
                let steep = &self.builder.factory.steep;
                recorded.filter(|&ty| steep.is(ty, steep.k.any))
            };
            let ty = match recorded {
                Some(ty) if untyped.is_none() => ty,
                _ => {
                    let declared = if index == 0 {
                        Some(call.return_type)
                    } else {
                        self.declared_return(ctx, *receiver, &call.method_name)?
                    };
                    let Some(declared) = declared else {
                        return Ok(None);
                    };
                    untyped
                        .filter(|_| self.builder.factory.steep.open_union(declared))
                        .unwrap_or(declared)
                }
            };
            types.push(ty);
        }
        let own = types[0];
        let mut kept = vec![own];
        for &other in &types[1..] {
            if !self.check_relation(ctx, other, own)?.success() {
                kept.push(other);
            }
        }
        Ok(Some(self.builder.factory.steep.union(&kept)))
    }

    /// `answered_first`: of a method a block defines and the body it
    /// overrides (`Overrides#before_defined`), the method once the run has
    /// an answer for it, and the overridden body until then.
    pub(crate) fn answered_first(
        &mut self,
        ctx: &Context,
        runs: &[(String, TypeId)],
        arguments: Option<&Arguments>,
    ) -> Res<Vec<(String, TypeId)>> {
        let [own, inherited] = runs else {
            return Ok(runs.to_vec());
        };
        if self.before_defined(&own.0) != [own.0.clone(), inherited.0.clone()] {
            return Ok(runs.to_vec());
        }
        let answered = match arguments {
            Some(arguments) => self.recorded_return(ctx, &own.0, arguments)?.is_some(),
            None => false,
        };
        Ok(vec![if answered { own } else { inherited }.clone()])
    }

    /// `Specializations.returned_arguments`: the arguments a call's return
    /// is recorded under, a block it writes by the value it returns unless
    /// the block is closed.
    fn returned_arguments(
        &mut self,
        ctx: &Context,
        node: &Tree,
        call: &CallRecord,
        block: bool,
    ) -> Res<Option<Arguments>> {
        let Some(arguments) = self.call_site_arguments(ctx, node, call)? else {
            return Ok(None);
        };
        Ok(if block && !arguments.closed_block {
            arguments.yielded()
        } else {
            Some(arguments)
        })
    }

    /// `Store#call_return_type`: what the body returned for each choice the
    /// arguments leave open, under its receiver's class or without it, or
    /// under any block.
    fn recorded_return(
        &mut self,
        ctx: &Context,
        key: &str,
        arguments: &Arguments,
    ) -> Res<Option<TypeId>> {
        let steep = &self.builder.factory.steep;
        if arguments.stateful() || arguments.hands_records(steep) {
            self.recorded_exit(ctx, key, arguments)?;
        }
        let alternatives = arguments.alternatives(&self.builder.factory.steep);
        let mut types = Vec::new();
        for alternative in alternatives {
            let steep = &mut self.builder.factory.steep;
            let mut keys = vec![alternative.key(steep)];
            if alternative.self_type.is_some() {
                keys.push(alternative.without_self().key(steep));
            }
            if let Some(any) = alternative.any_block(steep) {
                keys.push(any.key(steep));
            }
            let mut found = None;
            for argument_key in keys {
                found = self.specializations.return_type(
                    key,
                    &argument_key,
                    &mut self.builder.factory,
                )?;
                if found.is_some() {
                    break;
                }
            }
            match found {
                Some(ty) => types.push(ty),
                None => return Ok(None),
            }
        }
        Ok(Some(self.builder.factory.steep.union(&types)))
    }

    /// `Specializations.receiver_left`: the receiver as the body left it.
    fn receiver_left(
        &mut self,
        ctx: &Context,
        call: &CallRecord,
        key: &str,
        arguments: &Arguments,
    ) -> Res<Option<TypeId>> {
        let steep = &self.builder.factory.steep;
        let Some(state) = crate::types::state_in(steep, call.receiver_type) else {
            return Ok(None);
        };
        let back = steep.kids(state)[0];
        let Some(exit) = self.recorded_exit(ctx, key, arguments)? else {
            return Ok(None);
        };
        let Some(ivars) = crate::call_arguments::exit_types(&exit.ivars) else {
            return Err(format!("{UNSUPPORTED} a closed block in an exit"));
        };
        let instance = self
            .builder
            .factory
            .steep
            .types
            .text(self.builder.factory.steep.atom(back))
            .to_string();
        let mut kept = Vec::new();
        for (ivar, value) in ivars {
            let tuple =
                self.builder.factory.steep.kind(value) == self.builder.factory.steep.k.tuple;
            if !tuple || self.collection_confined(ctx, &instance, &ivar)? {
                kept.push((ivar, value));
            }
        }
        Ok(Some(crate::types::object_state(
            &mut self.builder.factory.steep,
            back,
            None,
            kept,
        )))
    }

    /// `Specializations.instantiated`: an answer spelled in the type
    /// parameters of the class the body is defined in, read as the receiver
    /// instantiates them.
    fn instantiated(&mut self, call: &CallRecord, key: &str, ty: TypeId) -> Res<TypeId> {
        let params = crate::specializations::Parser {
            factory: &mut self.builder.factory,
        }
        .owner_type_params(key);
        if params.is_empty() {
            return Ok(ty);
        }
        let mut free = Vec::new();
        crate::send::free_var_names(&self.builder.factory.steep, ty, &mut free);
        let steep = &self.builder.factory.steep;
        if !free
            .iter()
            .any(|&var| params.iter().any(|param| param == steep.types.text(var)))
        {
            return Ok(ty);
        }
        let receiver = crate::types::state_in(steep, call.receiver_type)
            .map_or(call.receiver_type, |state| steep.kids(state)[0]);
        let owner = format!(
            "::{}",
            key.rsplit_once(['#', '.']).map_or(key, |(owner, _)| owner)
        );
        let args = self.owner_args(receiver, &owner, params.len());
        let steep = &mut self.builder.factory.steep;
        let vars: Vec<steep_types::Symbol> = params.iter().map(|p| steep.types.symbol(p)).collect();
        let mut subst = steep_types::Subst::default();
        for (var, arg) in vars.into_iter().zip(args) {
            subst.add(var, arg);
        }
        Ok(steep.subst(ty, &subst))
    }

    /// `Specializations.owner_args`: the arguments `receiver` gives
    /// `owner`'s type parameters, `untyped` where it names none.
    fn owner_args(&mut self, receiver: TypeId, owner: &str, size: usize) -> Vec<TypeId> {
        let any = self.any();
        let untyped = vec![any; size];
        let steep = &self.builder.factory.steep;
        if steep.kind(receiver) != steep.k.name_instance {
            return untyped;
        }
        let name = steep.types.text(steep.atom(receiver)).to_string();
        let receiver_args = steep.kids(receiver).to_vec();
        let Some(ancestor_args) = self
            .builder
            .factory
            .builder
            .instance_ancestor_args(&name, owner)
        else {
            return untyped;
        };
        if ancestor_args.len() != size {
            return untyped;
        }
        let own = crate::specializations::Parser {
            factory: &mut self.builder.factory,
        }
        .owner_type_params(&format!("{}#_", name.trim_start_matches("::")));
        if !receiver_args.is_empty() && receiver_args.len() != own.len() {
            return untyped;
        }
        let bound: Vec<TypeId> = if receiver_args.is_empty() {
            vec![any; own.len()]
        } else {
            receiver_args
        };
        let steep = &mut self.builder.factory.steep;
        let mut subst = steep_types::Subst::default();
        for (param, arg) in own.iter().zip(bound) {
            let var = steep.types.symbol(param);
            subst.add(var, arg);
        }
        ancestor_args
            .into_iter()
            .map(|arg| {
                let ty = self.builder.factory.ty(arg);
                self.builder.factory.steep.subst(ty, &subst)
            })
            .collect()
    }

    /// `Specializations.constructed_contents`: a constructor's recorded
    /// answer, without what its hashes hold where that cannot be kept.
    fn constructed_contents(
        &mut self,
        ctx: &Context,
        node: &Tree,
        ty: TypeId,
        arguments: &Arguments,
    ) -> Res<TypeId> {
        let steep = &self.builder.factory.steep;
        let instance = crate::types::state_in(steep, ty).map(|state| steep.kids(state)[0]);
        let instance = instance.filter(|&back| steep.kind(back) == steep.k.name_instance);
        let kept = match instance {
            Some(back) => {
                let name = steep.types.text(steep.atom(back)).to_string();
                match self.initialize_chain(&name) {
                    Some(chain) => {
                        let key = arguments.key(&self.builder.factory.steep);
                        self.unshared(ctx, node)?
                            && self.fresh_chain(ctx, &name, &chain, Some(&key))?
                    }
                    None => false,
                }
            }
            None => false,
        };
        Ok(if kept { ty } else { self.without_contents(ty) })
    }

    /// `Unshared.without_contents`: what each hash a state holds forgotten.
    pub(crate) fn without_contents(&mut self, ty: TypeId) -> TypeId {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.object_state {
            let back = steep.kids(ty)[0];
            let ivars = crate::types::state_ivars(steep, ty);
            let ivars: Vec<(String, TypeId)> = ivars
                .into_iter()
                .map(|(ivar, value)| (ivar, self.without_contents(value)))
                .collect();
            return state_of(&mut self.builder.factory.steep, back, ivars);
        }
        if kind == steep.k.union {
            let members = steep.kids(ty).to_vec();
            let members: Vec<TypeId> = members
                .into_iter()
                .map(|member| self.without_contents(member))
                .collect();
            return self.builder.factory.steep.union(&members);
        }
        ty
    }

    pub(crate) fn union_members(&self, ty: TypeId) -> Vec<TypeId> {
        let steep = &self.builder.factory.steep;
        if steep.kind(ty) == steep.k.union {
            steep.kids(ty).to_vec()
        } else {
            vec![ty]
        }
    }

    /// `Specializations.constructed`: what `Klass.new` recorded under the
    /// class whose `initialize` it runs answers for the class it builds.
    fn constructed(&mut self, ty: TypeId, built: TypeId) -> TypeId {
        let steep = &self.builder.factory.steep;
        if steep.kind(built) != steep.k.name_instance {
            return ty;
        }
        let Some(state) = crate::types::state_in(steep, ty) else {
            return built;
        };
        let ivars = crate::types::state_ivars(steep, state);
        state_of(&mut self.builder.factory.steep, built, ivars)
    }
}

/// `/\w=\z/`.
fn is_setter_name(name: &str) -> bool {
    name.strip_suffix('=')
        .and_then(|rest| rest.chars().last())
        .is_some_and(|c| c.is_alphanumeric() || c == '_')
}

/// `ObjectState.new(back_type:, ivars:)`: its ivars sorted by name, kept
/// however few.
fn state_of(
    steep: &mut crate::types::Steep,
    back: TypeId,
    mut ivars: Vec<(String, TypeId)>,
) -> TypeId {
    ivars.sort_by(|a, b| a.0.cmp(&b.0));
    let names: Vec<&str> = ivars.iter().map(|(name, _)| name.as_str()).collect();
    let mut kids = vec![back];
    kids.extend(ivars.iter().map(|(_, value)| *value));
    let k = steep.k.object_state;
    steep.intern(k, &format!("0|{}", names.join(",")), &kids)
}
