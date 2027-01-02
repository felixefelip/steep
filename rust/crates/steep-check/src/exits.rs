//! `ObjectStates.record_exit` and what it reads: what a body checked under
//! a call's arguments leaves its receiver, the class states and the records
//! it was handed holding (`Exits`), what an `initialize` leaves the object
//! it builds (`Constructed.record`), and whether the body kept `self`
//! (`KeptSelf`).

use std::collections::BTreeSet;
use std::rc::Rc;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::arguments::Arguments;
use crate::construction::{sym, CallKind, CallRecord, Construction, Context, Pair};
use crate::local_assignments::each_node;
use crate::specializations::{Exit, Value};
use crate::type_env::TypeEnv;

/// `TypeConstruction::READ_OPERANDS`.
const READ_OPERANDS: &[&str] = &[
    "lvar", "ivar", "cvar", "gvar", "const", "self", "sym", "str", "int", "float", "nil", "true",
    "false",
];

/// `ObjectStates.pair_body`.
pub(crate) fn pair_body(def_node: &Tree) -> Option<&Tree> {
    if def_node.kind == "defs" {
        def_node.node(3)
    } else {
        def_node.node(2)
    }
}

fn values(ivars: Vec<(String, TypeId)>) -> Vec<(String, Value)> {
    ivars
        .into_iter()
        .map(|(name, ty)| (name, Value::Type(ty)))
        .collect()
}

/// `Exits.common`: what every one of `exits` holds alike.
fn common(exits: &[Vec<(String, TypeId)>]) -> Vec<(String, TypeId)> {
    let Some((first, rest)) = exits.split_first() else {
        return Vec::new();
    };
    first
        .iter()
        .filter(|(name, ty)| {
            rest.iter()
                .all(|other| other.iter().any(|(n, t)| n == name && t == ty))
        })
        .cloned()
        .collect()
}

impl Construction<'_, '_> {
    /// `Specializations::Evals::Flow#dead?`.
    pub(crate) fn flow_dead(&self, node: &Tree) -> bool {
        let Some(range) = node.loc.as_ref().and_then(|l| l.expression) else {
            return false;
        };
        let typing = self.typing.borrow();
        typing.dead_nodes().into_iter().any(|dead| {
            // SAFETY: a node of the tree being checked.
            let dead = unsafe { &*dead };
            dead.loc
                .as_ref()
                .and_then(|l| l.expression)
                .is_some_and(|other| other.begin <= range.begin && range.end <= other.end)
        })
    }

    /// `Exits.returned`: the env at each `return` the checker reached,
    /// `None` where one has none.
    fn returned_envs(&self, body: &Tree) -> Option<Vec<Rc<TypeEnv>>> {
        let mut returns = Vec::new();
        crate::returned_values::each_return(body, &mut |node| returns.push(node));
        let mut envs = Vec::new();
        for node in returns {
            if self.flow_dead(node) {
                continue;
            }
            envs.push(self.typing.borrow().jump_env_of(node)?);
        }
        Some(envs)
    }

    /// `Exits.assigned?`.
    pub(crate) fn exit_assigned(&self, env: &TypeEnv, arguments: &Arguments, ivar: &str) -> bool {
        !arguments.self_ivars.iter().any(|(name, _)| name == ivar)
            && env.name(ivar).is_some_and(|ty| self.state_value(ty))
            && env.declared_ivar(ivar) != env.name(ivar)
    }

    /// `Exits.left_values`.
    pub(crate) fn exit_left_values(
        &self,
        env: &TypeEnv,
        arguments: &Arguments,
    ) -> Vec<(String, TypeId)> {
        let mut left: Vec<(String, TypeId)> = env
            .ivars
            .iter()
            .filter(|(ivar, _)| self.exit_assigned(env, arguments, ivar))
            .map(|(ivar, ty)| (ivar.clone(), *ty))
            .collect();
        for (ivar, _) in &arguments.self_ivars {
            let Some(ty) = env.name(ivar) else { continue };
            if !self.state_value(ty) {
                continue;
            }
            match left.iter_mut().find(|(known, _)| known == ivar) {
                Some(known) => known.1 = ty,
                None => left.push((ivar.clone(), ty)),
            }
        }
        left
    }

    /// What each of `envs` types the ivars of an object the body was entered
    /// knowing, for those not among the `known` ones it leaves.
    fn exit_typed(
        &mut self,
        ctx: &Context,
        envs: &[Rc<TypeEnv>],
        arguments: &Arguments,
        known: &[(String, TypeId)],
    ) -> Res<Vec<(String, TypeId)>> {
        let mut typed = Vec::new();
        if envs.is_empty() || !self.is_kind(ctx.self_type(), |k| k.name_instance) {
            return Ok(typed);
        }
        for (ivar, _) in &arguments.self_ivars {
            if known.iter().any(|(name, _)| name == ivar) {
                continue;
            }
            let Some(declared) = ctx.env.declared_ivar(ivar) else {
                continue;
            };
            let left: Option<Vec<TypeId>> = envs.iter().map(|env| env.name(ivar)).collect();
            let Some(left) = left else { continue };
            let ty = self.builder.factory.steep.union(&left);
            let ty = self.settled(ctx, ty)?;
            if !self.builder.factory.steep.mentions_self(ty)
                && self.check_relation(ctx, ty, declared)?.success()
                && self.check_relation(ctx, declared, ty)?.failure()
            {
                typed.push((ivar.clone(), ty));
            }
        }
        Ok(typed)
    }

    /// `ObjectStates.record_exit`: what a body checked under its receiver's
    /// contents, or handed records, leaves them holding.
    pub(crate) fn record_exit(&mut self, new: &Context, def_node: &Tree, pair: &Pair) -> Res<()> {
        let Some(arguments) = self.specialization_arguments(def_node) else {
            return Ok(());
        };
        let body = pair_body(def_node);
        let Some(jumps) = (match body {
            Some(body) => self.returned_envs(body),
            None => Some(Vec::new()),
        }) else {
            return Ok(());
        };
        let env = pair.1.env.clone();
        let params = self.param_exits(new, def_node, &arguments, &env)?;
        let constructor = self.constructor(new, def_node);
        let plain = if constructor {
            arguments.class_states.is_empty()
        } else {
            !arguments.stateful() && params.is_empty()
        };
        if plain {
            if jumps.is_empty() && !constructor {
                if let Some(name_error) = self.name_error_of_body(new, body, pair.0)? {
                    self.typing.borrow_mut().add_exit_ivars(
                        def_node,
                        Exit {
                            ivars: Vec::new(),
                            typed: Vec::new(),
                            classes: Vec::new(),
                            params: Vec::new(),
                            keeps_self: false,
                            name_error: Some(name_error),
                            writes: None,
                        },
                    );
                    return Ok(());
                }
            }
            if jumps.is_empty() {
                self.constructed_record(new, def_node, &pair.1, params)?;
            }
            return Ok(());
        }
        if !jumps.is_empty() && !params.is_empty() {
            return Ok(());
        }
        let bot = self.is_kind(pair.0, |k| k.bot);
        let mut envs: Vec<Rc<TypeEnv>> = Vec::new();
        if !bot {
            envs.push(env);
        }
        envs.extend(jumps);
        let left: Vec<Vec<(String, TypeId)>> = envs
            .iter()
            .map(|left| self.exit_left_values(left, &arguments))
            .collect();
        let ivars = common(&left);
        let typed = self.exit_typed(new, &envs, &arguments, &ivars)?;
        let mut classes = Vec::new();
        for (name, _) in &arguments.class_states {
            let states: Vec<Vec<(String, TypeId)>> = envs
                .iter()
                .map(|left| left.class_states.get(name).cloned().unwrap_or_default())
                .collect();
            classes.push((name.clone(), values(common(&states))));
        }
        let keeps_self = self.kept_self(new, def_node)?.unwrap_or(false);
        let name_error = self.name_error_of_body(new, body, pair.0)?;
        let writes = self.ivars_written(new, def_node)?;
        self.typing.borrow_mut().add_exit_ivars(
            def_node,
            Exit {
                ivars: values(ivars),
                typed: values(typed),
                classes,
                params: params
                    .into_iter()
                    .map(|(slot, ty)| (slot, Value::Type(ty)))
                    .collect(),
                keeps_self,
                name_error,
                writes,
            },
        );
        Ok(())
    }

    /// `Constructed.constructor?`.
    fn constructor(&self, ctx: &Context, def_node: &Tree) -> bool {
        let steep = &self.builder.factory.steep;
        sym(def_node.children.first()).as_deref() == Some("initialize")
            && steep.kind(ctx.self_type()) == steep.k.name_instance
    }

    /// `HashMutation.param_exits`: what each record a parameter was handed
    /// holds where the body leaves.
    fn param_exits(
        &mut self,
        ctx: &Context,
        def_node: &Tree,
        arguments: &Arguments,
        env: &TypeEnv,
    ) -> Res<Vec<(String, TypeId)>> {
        let Some(method) = ctx.method.clone() else {
            return Ok(Vec::new());
        };
        let params = crate::arguments::def_params(def_node).unwrap_or_default();
        let positional: Vec<Option<String>> = params
            .iter()
            .filter(|p| matches!(p.kind, "arg" | "optarg"))
            .map(|p| sym(p.children.first()))
            .collect();
        let keyword: Vec<String> = params
            .iter()
            .filter(|p| matches!(p.kind, "kwarg" | "kwoptarg"))
            .filter_map(|p| sym(p.children.first()))
            .collect();
        let mut slots: Vec<(String, Option<String>, TypeId)> = arguments
            .positionals
            .iter()
            .enumerate()
            .map(|(index, &ty)| {
                (
                    index.to_string(),
                    positional.get(index).cloned().flatten(),
                    ty,
                )
            })
            .collect();
        slots.extend(arguments.keywords.iter().map(|(name, ty)| {
            (
                name.clone(),
                keyword.contains(name).then(|| name.clone()),
                *ty,
            )
        }));
        let mut exits = Vec::new();
        for (slot, name, arrived) in slots {
            let Some(name) = name else { continue };
            if !self.is_kind(arrived, |k| k.record) || !self.held_local(ctx, &method, &name) {
                continue;
            }
            if let Some(left) = env.name(&name).filter(|&ty| self.is_kind(ty, |k| k.record)) {
                exits.push((slot, left));
            }
        }
        Ok(exits)
    }

    /// `Constructed.record`: what an `initialize` checked under a call
    /// leaves the object it builds holding.
    fn constructed_record(
        &mut self,
        ctx: &Context,
        def_node: &Tree,
        left: &Context,
        params: Vec<(String, TypeId)>,
    ) -> Res<()> {
        if !self.constructor(ctx, def_node) {
            return Ok(());
        }
        let Some(arguments) = self.specialization_arguments(def_node) else {
            return Ok(());
        };
        let steep = &self.builder.factory.steep;
        let instance = steep.types.text(steep.atom(ctx.self_type())).to_string();
        let written = self.written_ivars(&instance);
        let mut assigned = Vec::new();
        for (ivar, _) in &arguments.self_ivars {
            let Some(mut value) = left.env.name(ivar) else {
                continue;
            };
            if self.is_kind(value, |k| k.record) {
                let Some(stored) = self.storable(value) else {
                    continue;
                };
                value = stored;
            }
            if self.state_value(value)
                && (written.contains(ivar) || !self.is_kind(value, |k| k.nil))
            {
                assigned.push((ivar.clone(), value));
            }
        }
        let keeps_self = self.kept_self(ctx, def_node)?.unwrap_or(false);
        let writes = self.ivars_written(ctx, def_node)?;
        self.typing.borrow_mut().add_exit_ivars(
            def_node,
            Exit {
                ivars: values(assigned),
                typed: Vec::new(),
                classes: Vec::new(),
                params: params
                    .into_iter()
                    .map(|(slot, ty)| (slot, Value::Type(ty)))
                    .collect(),
                keeps_self,
                name_error: None,
                writes,
            },
        );
        Ok(())
    }

    /// `Constructed.written_ivars`.
    fn written_ivars(&mut self, instance: &str) -> BTreeSet<String> {
        let mut written = BTreeSet::new();
        for (_, body) in self.initialize_chain(instance).unwrap_or_default() {
            let Some(body) = body else { continue };
            written.extend(body.writes.iter().map(|w| w.as_str().to_string()));
            written.extend(self.callee_writes(instance, false, &body, &["initialize".to_string()]));
        }
        written
    }

    /// `NameErrors.of_body`: the outcome of a body that is one call.
    fn name_error_of_body(
        &mut self,
        ctx: &Context,
        body: Option<&Tree>,
        ty: TypeId,
    ) -> Res<Option<String>> {
        match body {
            Some(body) => self.name_error_of_call(ctx, body, ty),
            None => Ok(None),
        }
    }

    /// `NameErrors.of_call`: whether the call at `node` certainly raises
    /// `NameError`, certainly does not, or may do either.
    pub(crate) fn name_error_of_call(
        &mut self,
        ctx: &Context,
        node: &Tree,
        ty: TypeId,
    ) -> Res<Option<String>> {
        if node.kind != "send" {
            return Ok(None);
        }
        let Some(call) = self.typing.borrow().call_of(node).cloned() else {
            return Ok(None);
        };
        let resolved = self.is_kind(ty, |k| k.method_object)
            || (self.is_kind(ty, |k| k.singleton)
                && call.kind == CallKind::Typed
                && call.key.as_deref() == Some("::Module#const_get"));
        let outcome = if self.raising_reflection(ctx, node)? {
            Some("raises".to_string())
        } else if resolved {
            Some("resolves".to_string())
        } else {
            self.name_error_through_body(ctx, &call, node)?
        };
        let read_operands = node
            .node(0)
            .into_iter()
            .chain(crate::local_assignments::nodes(node).skip(usize::from(node.node(0).is_some())))
            .all(|operand| READ_OPERANDS.contains(&operand.kind));
        Ok(outcome.filter(|outcome| outcome != "resolves" || read_operands))
    }

    /// `NameErrors.through_body`.
    fn name_error_through_body(
        &mut self,
        ctx: &Context,
        call: &crate::construction::CallRecord,
        node: &Tree,
    ) -> Res<Option<String>> {
        if call.kind != CallKind::Typed || call.decl_names.len() != 1 {
            return Ok(None);
        }
        let Some(arguments) = self.recorded_arguments(node, call)? else {
            return Ok(None);
        };
        let Some(key) = self.body_key(ctx, call, node)? else {
            return Ok(None);
        };
        Ok(self
            .recorded_exit(ctx, &key, &arguments)?
            .and_then(|exit| exit.name_error))
    }

    /// `KeptSelf.kept?`: `Some(true)` where no node the check reached hands
    /// `self` on while the text says one may.
    pub(crate) fn kept_self(&mut self, ctx: &Context, def_node: &Tree) -> Res<Option<bool>> {
        let Some(body) = pair_body(def_node) else {
            return Ok(None);
        };
        for exposure in self.exposures(body)? {
            if !self.flow_dead(exposure) {
                return Ok(None);
            }
        }
        let mut found = Vec::new();
        crate::constructor_bindings::helpers::self_exposures(Some(body), None, &mut found);
        let mut narrowed = !found.is_empty();
        let mut calls = Vec::new();
        each_node(body, &mut |node| {
            if self_call(node) {
                calls.push(node as *const Tree);
            }
        });
        for call in calls {
            // SAFETY: a node of the body.
            let node = unsafe { &*call };
            if self.flow_dead(node) || self.typing.borrow().types_reaching(node).is_empty() {
                narrowed = narrowed || self.exposed(ctx, node)?;
                continue;
            }
            if self.kept_where_run(ctx, node)? {
                narrowed = true;
                continue;
            }
            if self.exposed(ctx, node)? {
                return Ok(None);
            }
        }
        Ok(narrowed.then_some(true))
    }

    /// `KeptSelf.exposures`.
    fn exposures<'t>(&mut self, node: &'t Tree) -> Res<Vec<&'t Tree>> {
        let mut found = Vec::new();
        crate::constructor_bindings::helpers::self_exposures(Some(node), None, &mut found);
        let mut exposures = Vec::new();
        for exposure in found {
            if matches!(exposure.kind, "block" | "numblock") {
                if !self.reaches_self_through(exposure.node(2)) {
                    continue;
                }
                if self.in_place(exposure) {
                    if let Some(body) = exposure.node(2) {
                        exposures.extend(self.exposures(body)?);
                    }
                    continue;
                }
            }
            exposures.push(exposure);
        }
        Ok(exposures)
    }

    /// `KeptSelf.in_place?`: a block the check resolved to a core
    /// iteration.
    fn in_place(&self, node: &Tree) -> bool {
        let typing = self.typing.borrow();
        typing
            .calls_reaching(node)
            .into_iter()
            .all(|call| call.is_some_and(|call| self.iterates_in_place(call)))
    }

    fn iterates_in_place(&self, call: &CallRecord) -> bool {
        let resolved = matches!(call.kind, CallKind::Typed)
            || (matches!(call.kind, CallKind::Error) && !call.decl_names.is_empty());
        resolved
            && call.decl_names.iter().all(|name| {
                let key = if name.starts_with("::") {
                    name.clone()
                } else {
                    format!("::{name}")
                };
                self.registry
                    .entry_open(crate::literal_method_registry::ITERATION, &key)
                    && crate::iterations::intrinsic(&key).is_some()
            })
    }

    /// `KeptSelf.reaches_self?`: a block's body names `self`, calls a
    /// method on it with no receiver, or reaches one of its ivars; not by
    /// handing it to a closed block that never reads the parameter it lands
    /// in.
    fn reaches_self_through(&self, node: Option<&Tree>) -> bool {
        let Some(node) = node else { return false };
        if matches!(node.kind, "self" | "ivar" | "ivasgn" | "super" | "zsuper")
            || (matches!(node.kind, "send" | "csend") && node.node(0).is_none())
        {
            return true;
        }
        let unread = (node.kind == "send" && sym(node.children.get(1)).as_deref() == Some("call"))
            .then(|| self.unread_params(node.node(0)))
            .flatten();
        node.children.iter().enumerate().any(|(index, child)| {
            let Child::Node(child) = child else {
                return false;
            };
            let skipped = child.kind == "self"
                && unread
                    .as_ref()
                    .is_some_and(|unread| index >= 2 && unread.contains(&(index - 2)));
            !skipped && self.reaches_self_through(Some(child))
        })
    }

    /// `KeptSelf.unread_params`: the positions of the parameters no closed
    /// block `receiver` may hold reads, wherever the check reached it.
    fn unread_params(&self, receiver: Option<&Tree>) -> Option<BTreeSet<usize>> {
        let receiver = receiver.filter(|receiver| receiver.kind == "lvar")?;
        let types = self.typing.borrow().types_reaching(receiver);
        let mut common: Option<BTreeSet<usize>> = None;
        for ty in types {
            let unread = self.unread_of(ty?)?;
            common = Some(match common {
                Some(known) => known.intersection(&unread).copied().collect(),
                None => unread,
            });
        }
        common
    }

    /// `KeptSelf.unread_of`: of a closed proc, the positions of the
    /// parameters its block never reads.
    fn unread_of(&self, proc: TypeId) -> Option<BTreeSet<usize>> {
        let steep = &self.builder.factory.steep;
        let closed = steep
            .closed_proc_digest(proc)
            .and_then(|digest| steep.closed_sources.get(digest))?;
        let (block, names) =
            crate::yields::closed_block(&closed.source, &closed.captures).unwrap_or_default();
        let Some(block) = block else {
            return Some(BTreeSet::new());
        };
        let mut read = BTreeSet::new();
        if let Some(body) = block.node(2) {
            each_node(body, &mut |node| {
                if node.kind == "lvar" {
                    if let Some(name) = sym(node.children.first()) {
                        read.insert(name);
                    }
                }
            });
        }
        Some(
            (0..names.len())
                .filter(|&index| !read.contains(&names[index]))
                .collect(),
        )
    }

    /// `KeptSelf.kept_where_run?`.
    fn kept_where_run(&mut self, ctx: &Context, node: &Tree) -> Res<bool> {
        Ok(self.exit_of(ctx, node)?.is_some_and(|exit| exit.keeps_self))
    }

    /// `KeptSelf.exposed?`: the text's answer for the body a call on `self`
    /// or a `super` reaches.
    fn exposed(&mut self, ctx: &Context, node: &Tree) -> Res<bool> {
        let steep = &self.builder.factory.steep;
        let instance = ctx.self_type();
        let kind = steep.kind(instance);
        if kind != steep.k.name_instance && kind != steep.k.singleton {
            return Ok(true);
        }
        let name = steep.types.text(steep.atom(instance)).to_string();
        let singleton = kind == steep.k.singleton;
        if !matches!(node.kind, "super" | "zsuper") {
            let method = sym(node.children.get(1)).unwrap_or_default();
            return self.reached_exposes(ctx, &name, singleton, &name, &method);
        }
        let Some(call) = self.typing.borrow().call_of(node).cloned() else {
            return Ok(true);
        };
        let owners: Vec<(String, String)> = call
            .decl_names
            .iter()
            .filter_map(|decl| {
                decl.rsplit_once(['#', '.'])
                    .map(|(owner, method)| (owner.to_string(), method.to_string()))
            })
            .collect();
        let core_initializer = node.kind == "super"
            && call.kind == CallKind::Typed
            && call.method_name == "initialize"
            && owners.iter().all(|(owner, _)| {
                crate::literal_method_registry::core_class(owner.trim_start_matches("::"))
            });
        if core_initializer {
            return Ok(false);
        }
        if call.kind != CallKind::Typed || singleton {
            return Ok(true);
        }
        for (owner, method) in owners {
            if self.reached_exposes(ctx, &name, false, &owner, &method)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn reached_exposes(
        &mut self,
        ctx: &Context,
        instance: &str,
        singleton: bool,
        owner: &str,
        method: &str,
    ) -> Res<bool> {
        match self.resolved_body(owner, singleton, method) {
            Some((_, callee)) => self.exposes_self(
                ctx,
                instance,
                singleton,
                &callee,
                &[crate::constructor_bindings::Sym::new(method)],
            ),
            None => Ok(!self.answers_from_arguments(ctx, owner, singleton, method)?),
        }
    }
}

/// `KeptSelf.self_call?`.
fn self_call(node: &Tree) -> bool {
    matches!(node.kind, "super" | "zsuper")
        || (matches!(node.kind, "send" | "csend")
            && node.node(0).is_none_or(|receiver| receiver.kind == "self"))
}
