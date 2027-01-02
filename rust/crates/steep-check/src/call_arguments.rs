//! `Specializations::Arguments.from_send` and the readers built on it: the
//! argument types a call site keys the specializations store on, and the
//! exit the store recorded for the body a call runs under them.

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::arguments::Arguments;
use crate::construction::{CallKind, CallRecord, Construction, UNSUPPORTED};
use crate::local_assignments::nodes;
use crate::specializations::{Exit, Value};
use crate::types::Substitution;

/// `Accumulators::LAMBDA_BODIES`.
const LAMBDA_BODIES: &[&str] = &["block", "numblock", "itblock"];

/// `TypeConstruction::SEND_SPELLINGS`.
const SEND_SPELLINGS: &[&str] = &["send", "__send__", "public_send"];

/// What `Arguments.recorded` reads of the call's site.
pub(crate) struct Site {
    pub receiver_ivars: Vec<(String, TypeId)>,
    pub receiver_contents: Option<TypeId>,
    pub class_states: Vec<(String, crate::type_env::ClassState)>,
    pub self_type: Option<TypeId>,
    pub exact_self: Option<TypeId>,
    pub forwarded: Option<Arguments>,
    pub handed_self: Option<TypeId>,
}

impl Construction<'_, '_> {
    /// `ObjectStates.exit_of(under: :stateful?)`: what the body a call
    /// reached left, where it was checked under its receiver's contents.
    pub(crate) fn exit_of(
        &mut self,
        ctx: &crate::construction::Context,
        node: &Tree,
    ) -> Res<Option<Exit>> {
        self.exit_under(ctx, node, |arguments, _| arguments.stateful())
    }

    /// `ObjectStates.exit_of(under: :hands_records?)`: what the body left
    /// the records it was handed holding.
    pub(crate) fn records_exit_of(
        &mut self,
        ctx: &crate::construction::Context,
        node: &Tree,
    ) -> Res<Option<Exit>> {
        self.exit_under(ctx, node, |arguments, steep| arguments.hands_records(steep))
    }

    fn exit_under(
        &mut self,
        ctx: &crate::construction::Context,
        node: &Tree,
        under: impl Fn(&Arguments, &crate::types::Steep) -> bool,
    ) -> Res<Option<Exit>> {
        if !self.specializations.has_exits() {
            return Ok(None);
        }
        if !matches!(node.kind, "send" | "csend" | "super") && !LAMBDA_BODIES.contains(&node.kind) {
            return Ok(None);
        }
        let Some(call) = self.typing.borrow().call_of(node).cloned() else {
            return Ok(None);
        };
        self.exit_of_call(ctx, node, &call, under)
    }

    /// `exit_of`, where the receiver is the object holding `state`, one of
    /// those it may be.
    pub(crate) fn exit_on(
        &mut self,
        ctx: &crate::construction::Context,
        node: &Tree,
        state: TypeId,
    ) -> Res<Option<Exit>> {
        let call = self.typing.borrow().call_of(node).cloned();
        let each = call.and_then(|call| self.per_receiver(&call));
        let Some(each) = each.filter(|_| self.specializations.has_exits()) else {
            return self.exit_of(ctx, node);
        };
        let steep = &self.builder.factory.steep;
        let on = |call: &CallRecord| crate::types::state_in(steep, call.receiver_type);
        let Some(call) = each.into_iter().find(|call| on(call) == Some(state)) else {
            return Ok(None);
        };
        self.exit_of_call(ctx, node, &call, |arguments, _| arguments.stateful())
    }

    fn exit_of_call(
        &mut self,
        ctx: &crate::construction::Context,
        node: &Tree,
        call: &CallRecord,
        under: impl Fn(&Arguments, &crate::types::Steep) -> bool,
    ) -> Res<Option<Exit>> {
        if call.kind != CallKind::Typed || call.decl_names.len() != 1 {
            return Ok(None);
        }
        let Some(arguments) = self.recorded_arguments(node, call)? else {
            return Ok(None);
        };
        if !under(&arguments, &self.builder.factory.steep) {
            return Ok(None);
        }
        let Some(key) = self.exit_key(ctx, call, node, &arguments)? else {
            return Ok(None);
        };
        self.recorded_exit(ctx, &key, &arguments)
    }

    /// `ObjectStates.self_exit`: the ivars of `self` a call's own check
    /// left, made on `self` or handed it.
    pub(crate) fn self_exit(
        &mut self,
        ctx: &crate::construction::Context,
        node: &Tree,
        on_self: bool,
    ) -> Res<Option<Vec<(String, TypeId)>>> {
        let Some(exit) = self.exit_of(ctx, node)? else {
            return Ok(None);
        };
        let values = if on_self {
            exit.ivars.into_iter().chain(exit.typed).collect()
        } else {
            let self_type = ctx.self_type();
            let steep = &self.builder.factory.steep;
            if steep.kind(self_type) != steep.k.singleton {
                return Ok(None);
            }
            let name = steep.types.text(steep.atom(self_type));
            match exit.classes.into_iter().find(|(class, _)| class == name) {
                Some((_, ivars)) => ivars,
                None => return Ok(None),
            }
        };
        exit_types(&values)
            .map(Some)
            .ok_or_else(|| format!("{UNSUPPORTED} a closed block in an exit"))
    }

    /// The ivars a call's own check left `singleton` holding
    /// (`exit_of(...).classes[singleton]`).
    pub(crate) fn class_exit_of(
        &mut self,
        ctx: &crate::construction::Context,
        node: &Tree,
        singleton: &str,
    ) -> Res<Option<Vec<(String, TypeId)>>> {
        let Some(exit) = self.exit_of(ctx, node)? else {
            return Ok(None);
        };
        match exit
            .classes
            .into_iter()
            .find(|(class, _)| class == singleton)
        {
            Some((_, ivars)) => exit_types(&ivars)
                .map(Some)
                .ok_or_else(|| format!("{UNSUPPORTED} a closed block in an exit")),
            None => Ok(None),
        }
    }

    /// `Store#exit_ivars` in a check that specializes nothing: the exit
    /// recorded under the arguments, or under any block's.
    pub(crate) fn recorded_exit(
        &mut self,
        ctx: &crate::construction::Context,
        key: &str,
        arguments: &Arguments,
    ) -> Res<Option<Exit>> {
        let in_checked_body = ctx
            .method
            .as_ref()
            .is_some_and(|method| self.specialization_arguments(method.def_node()).is_some());
        self.specializations
            .exit_ivars(self.builder, key, arguments, in_checked_body)
    }

    /// `Specializations.body_key`: the one body the call runs.
    pub(crate) fn body_key(
        &mut self,
        ctx: &crate::construction::Context,
        call: &CallRecord,
        node: &Tree,
    ) -> Res<Option<String>> {
        let Some(runs) = self.call_runs(ctx, call, node)? else {
            return Ok(None);
        };
        Ok((runs.len() == 1).then(|| runs[0].0.clone()))
    }

    /// `Specializations.exit_key`: the body whose exit the call leaves
    /// under `arguments`, the one `answered_first` picks of a method a
    /// block defines and the body it overrides.
    fn exit_key(
        &mut self,
        ctx: &crate::construction::Context,
        call: &CallRecord,
        node: &Tree,
        arguments: &Arguments,
    ) -> Res<Option<String>> {
        let Some(runs) = self.call_runs(ctx, call, node)? else {
            return Ok(None);
        };
        let runs = self.answered_first(ctx, &runs, Some(arguments))?;
        Ok((runs.len() == 1).then(|| runs[0].0.clone()))
    }

    fn call_runs(
        &mut self,
        ctx: &crate::construction::Context,
        call: &CallRecord,
        node: &Tree,
    ) -> Res<Option<Vec<(String, TypeId)>>> {
        let receiver = if node.kind == "super" {
            None
        } else {
            node.node(0)
        };
        self.runs(ctx, node, receiver, call.receiver_type, &call.decl_names)
    }

    /// `Arguments.at_call`: the arguments of `call`, being typed at `node`,
    /// keyed under what the checker knows where `ctx` holds.
    pub(crate) fn call_site_arguments(
        &mut self,
        ctx: &crate::construction::Context,
        node: &Tree,
        call: &CallRecord,
    ) -> Res<Option<Arguments>> {
        let receiver_type = if node.kind == "super" {
            self.builder
                .factory
                .steep
                .base(self.builder.factory.steep.k.self_type)
        } else {
            call.receiver_type
        };
        let self_ivars = self.call_ivars(ctx, call)?;
        let class_states = self.class_states_of_call(ctx, call, node)?;
        let self_type = self.keyed_self(ctx, call, node)?;
        let exact_self = self.exact_self(ctx);
        let steep = &self.builder.factory.steep;
        let site = Site {
            receiver_ivars: receiver_ivars(steep, receiver_type, &self_ivars, &class_states),
            receiver_contents: crate::types::state_in(steep, receiver_type)
                .and_then(|state| crate::types::state_contents(steep, state)),
            class_states: callee_class_states(steep, call, class_states),
            self_type,
            exact_self,
            forwarded: self.forwarded_arguments(ctx, node),
            handed_self: self.handed_self(ctx, call, node)?,
        };
        let block_self = exact_self.or(Some(ctx.self_type()));
        self.arguments_of_send(node, call, site, block_self)
    }

    /// `Arguments.recorded`: the arguments of the call recorded at `node`,
    /// keyed under what the checker knew there.
    pub(crate) fn recorded_arguments(
        &mut self,
        node: &Tree,
        call: &CallRecord,
    ) -> Res<Option<Arguments>> {
        if node.kind == "zsuper" {
            let explicit = self
                .typing
                .borrow()
                .explicit_super_of(node)
                .map(|explicit| explicit as *const Tree);
            let Some(explicit) = explicit else {
                return Ok(None);
            };
            // SAFETY: a node the typing keeps.
            let explicit = unsafe { &*explicit };
            let Some(call) = self.typing.borrow().call_of(explicit).cloned() else {
                return Ok(None);
            };
            return self.recorded_arguments(explicit, &call);
        }
        let facts = self
            .typing
            .borrow()
            .facts_of(node)
            .map(|facts| facts.on_receiver(call.receiver_type));
        let (self_ivars, class_states, self_type, exact_self, block_self) = match &facts {
            Some(facts) => (
                facts.self_ivars.clone(),
                facts.class_states.clone(),
                facts.keyed_self,
                facts.exact_self,
                facts.exact_self.or(Some(facts.self_type)),
            ),
            None => (Vec::new(), Vec::new(), None, None, None),
        };
        let receiver_type = if node.kind == "super" {
            self.builder
                .factory
                .steep
                .base(self.builder.factory.steep.k.self_type)
        } else {
            call.receiver_type
        };
        let steep = &self.builder.factory.steep;
        let site = Site {
            receiver_ivars: receiver_ivars(steep, receiver_type, &self_ivars, &class_states),
            receiver_contents: crate::types::state_in(steep, receiver_type)
                .and_then(|state| crate::types::state_contents(steep, state)),
            class_states: callee_class_states(steep, call, class_states),
            self_type,
            exact_self,
            handed_self: facts.as_ref().and_then(|facts| facts.handed_self),
            forwarded: facts.and_then(|facts| facts.forwarded),
        };
        self.arguments_of_send(node, call, site, block_self)
    }

    /// `Arguments.from_send`: the argument types of `node`, or `None` where
    /// the call has a shape no tuple describes.
    pub(crate) fn arguments_of_send(
        &mut self,
        node: &Tree,
        call: &CallRecord,
        site: Site,
        block_self: Option<TypeId>,
    ) -> Res<Option<Arguments>> {
        let (block, node) = if LAMBDA_BODIES.contains(&node.kind) {
            (Some(node), node.node(0).ok_or("a block's call")?)
        } else {
            (None, node)
        };
        let checked = self.typing.borrow().checked_call_node(node);
        // SAFETY: the node itself, or one the typing keeps.
        let node = unsafe { &*checked };
        let mut args: Vec<&Tree> = if node.kind == "super" {
            nodes(node).collect()
        } else {
            node.children
                .iter()
                .skip(2)
                .filter_map(|child| match child {
                    Child::Node(tree) => Some(tree),
                    _ => None,
                })
                .collect()
        };
        let name = crate::construction::sym(node.children.get(1)).unwrap_or_default();
        if node.kind != "super"
            && SEND_SPELLINGS.contains(&name.as_str())
            && call.method_name != name
            && !args.is_empty()
        {
            args.remove(0);
        }
        let mut block_key = None;
        let mut closed_block = false;
        let mut block_return = None;
        let mut block_node = None;
        let mut block_captures = Vec::new();
        let mut block_source = None;
        if let Some(block) = block {
            let captures = self.captures(block, block_self);
            block_node = Some(block as *const Tree);
            let source = crate::yields::block_source(block, self.source.code);
            closed_block =
                crate::yields::params_under(block, self.source.code, &captures).is_some();
            if closed_block {
                block_source = source.clone();
            }
            block_key = Some(match source {
                Some(source) if closed_block => {
                    format!(
                        "{{{}}}",
                        self.builder.factory.steep.closed_digest(&source, &captures)
                    )
                }
                _ => self.positioned(block),
            });
            block_return = self.block_return(block);
            block_captures = captures;
        }
        if let Some(pass) = args.pop_if(|arg| arg.kind == "block_pass") {
            match self.passed_block(pass) {
                None => return Ok(None),
                Some(false) => {}
                Some(true) => {
                    let ty = self.typing.borrow().type_of(pass);
                    let steep = &self.builder.factory.steep;
                    block_key = Some(match ty.and_then(|ty| steep.closed_proc_digest(ty)) {
                        Some(digest) => {
                            closed_block = true;
                            if let Some(closed) = steep.closed_sources.get(digest) {
                                block_source = Some(closed.source.clone());
                                block_captures = closed.captures.clone();
                            }
                            format!("{{{digest}}}")
                        }
                        None => self.positioned(pass),
                    });
                }
            }
        }
        let mut keywords: Vec<(String, TypeId)> = Vec::new();
        if let Some(kwargs) = args.pop_if(|arg| arg.kind == "kwargs") {
            for pair in nodes(kwargs) {
                if pair.kind != "pair" {
                    return Ok(None);
                }
                let (Some(key), Some(value)) = (pair.node(0), pair.node(1)) else {
                    return Ok(None);
                };
                if key.kind != "sym" || !self.typed(value) {
                    return Ok(None);
                }
                let name = crate::construction::sym(key.children.first()).unwrap_or_default();
                let ty = self.site_argument_type(value, site.exact_self, site.handed_self)?;
                keywords.push((name, ty));
            }
        }
        let mut positionals = Vec::new();
        for arg in args {
            if arg.kind == "forwarded_args" {
                let Some(mut forwarded) = site.forwarded.clone() else {
                    return Ok(None);
                };
                positionals.append(&mut forwarded.positionals);
                keywords.append(&mut forwarded.keywords);
                block_key = forwarded.block;
                block_return = forwarded.block_return;
                closed_block = forwarded.closed_block;
                block_node = forwarded.block_node;
                block_source = forwarded.block_source;
                block_captures = forwarded.captures;
                continue;
            }
            if arg.kind == "splat" {
                match self.splatted(arg.node(0).ok_or("a splat's value")?, site.exact_self)? {
                    Some(types) => positionals.extend(types),
                    None => return Ok(None),
                }
                continue;
            }
            if !self.typed(arg) {
                return Ok(None);
            }
            let ty = match self.site_written_array(arg) {
                Some(ty) => ty,
                None => self.site_argument_type(arg, site.exact_self, site.handed_self)?,
            };
            positionals.push(ty);
        }
        let handed_self = Substitution {
            self_type: self.instance_handing_itself(node, call, block_self),
            ..Substitution::default()
        };
        let mut argument = |ty: TypeId| {
            let ty = self.builder.factory.steep.apply(ty, &handed_self);
            self.unsolved_as_untyped(ty)
        };
        let positionals: Vec<TypeId> = positionals.into_iter().map(&mut argument).collect();
        let keywords: Vec<(String, TypeId)> = keywords
            .into_iter()
            .map(|(name, ty)| (name, argument(ty)))
            .collect();
        let narrows_classes = self.narrows_classes(call, &positionals, &keywords);
        let (keywords, keyword_rest) = self.split_keyword_rest(call, keywords);
        Ok(Some(Arguments {
            positionals,
            keywords,
            keyword_rest,
            self_type: site.self_type,
            block: block_key,
            block_return,
            self_ivars: site.receiver_ivars,
            self_contents: site.receiver_contents,
            class_states: site.class_states,
            narrows_classes,
            closed_block,
            block_node,
            captures: block_captures,
            block_source,
            ..Arguments::default()
        }))
    }

    /// The type of the `self` a call hands on, where its body runs on another
    /// object and would read it as its own. A class handing itself on stays
    /// `self`: its type would say it is no subclass.
    pub(crate) fn instance_handing_itself(
        &self,
        node: &Tree,
        call: &CallRecord,
        self_type: Option<TypeId>,
    ) -> Option<TypeId> {
        let steep = &self.builder.factory.steep;
        let on_self =
            crate::evals::on_self(node) || steep.kind(call.receiver_type) == steep.k.self_type;
        self_type.filter(|&ty| !on_self && steep.kind(ty) == steep.k.name_instance)
    }

    /// `Specializations.block_return`: what a block written at a call
    /// returns, as its body was typed; `None` for a value that names the
    /// caller's type variables or `self`.
    fn block_return(&mut self, block: &Tree) -> Option<TypeId> {
        let Some(body) = block.node(2) else {
            return Some(
                self.builder
                    .factory
                    .steep
                    .base(self.builder.factory.steep.k.nil),
            );
        };
        let ty = self.typing.borrow().type_of(body)?;
        (!self.builder.factory.steep.has_free_variables(ty)).then_some(ty)
    }

    fn typed(&self, node: &Tree) -> bool {
        self.typing.borrow().type_of(node).is_some()
    }

    /// `Arguments#block_key` of a block whose body is not known here: where
    /// it is written, which no store keeps (`persistable_key?`), so the file
    /// it is written in is left out.
    fn positioned(&self, node: &Tree) -> String {
        let begin = self
            .source
            .char_offset(crate::local_assignments::expression_begin(node).unwrap_or(0));
        format!("{}:{begin}", self.source.path)
    }

    /// `Arguments.passed_block`: whether `&value` hands the callee a block,
    /// `None` where it may or may not.
    fn passed_block(&self, pass: &Tree) -> Option<bool> {
        let ty = self.typing.borrow().type_of(pass)?;
        let steep = &self.builder.factory.steep;
        if steep.kind(ty) == steep.k.nil {
            return Some(false);
        }
        let may_be_nil = steep.kind(ty) == steep.k.union
            && steep.kids(ty).iter().any(|&t| steep.kind(t) == steep.k.nil);
        (!may_be_nil).then_some(true)
    }

    /// What the `...` a call passes stands for, in a body checked under one
    /// call: what that call passes after the parameters the method names.
    pub(crate) fn forwarded_arguments(
        &mut self,
        ctx: &crate::construction::Context,
        node: &Tree,
    ) -> Option<Arguments> {
        if !nodes(node).any(|arg| arg.kind == "forwarded_args") {
            return None;
        }
        let def_node = ctx.method.as_ref()?.def_node();
        let arguments = self.specialization_arguments(def_node)?;
        let steep = &mut self.builder.factory.steep;
        if arguments.hands_self(steep) {
            return None;
        }
        arguments.forwarded(steep, def_node)
    }

    /// `Arguments.splatted`: `*value` as the arguments it spreads into,
    /// where its type says how many.
    fn splatted(&mut self, node: &Tree, exact_self: Option<TypeId>) -> Res<Option<Vec<TypeId>>> {
        if !self.typed(node) {
            return Ok(None);
        }
        let ty = match self.site_written_array(node) {
            Some(ty) => ty,
            None => self.site_argument_type(node, exact_self, None)?,
        };
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.tuple {
            return Ok(Some(steep.kids(ty).to_vec()));
        }
        if kind == steep.k.nil {
            return Ok(Some(Vec::new()));
        }
        if kind == steep.k.literal {
            let atom = steep.types.text(steep.atom(ty));
            if atom.starts_with("s:") || atom.starts_with("y:") || atom.starts_with("i:") {
                return Ok(Some(vec![ty]));
            }
        }
        Ok(None)
    }

    /// `Arguments.written_array`: an array written out of literals.
    pub(crate) fn site_written_array(&mut self, arg: &Tree) -> Option<TypeId> {
        let arg = self.decided_arm(arg);
        if arg.kind != "array" {
            return None;
        }
        let mut elements = Vec::new();
        for element in nodes(arg) {
            elements.push(self.written_literal(element)?);
        }
        let k = self.builder.factory.steep.k.tuple;
        Some(self.builder.factory.steep.intern(k, "", &elements))
    }

    /// `Arguments.decided_arm`: the arm a conditional evaluates to where the
    /// checker computed its condition.
    fn decided_arm<'n>(&self, node: &'n Tree) -> &'n Tree {
        if node.kind != "if" {
            return node;
        }
        let Some(condition) = node.node(0).and_then(|c| self.typing.borrow().type_of(c)) else {
            return node;
        };
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(condition);
        if kind != steep.k.literal && kind != steep.k.nil {
            return node;
        }
        let truthy =
            kind == steep.k.literal && steep.types.text(steep.atom(condition)) != "b:false";
        match node.node(if truthy { 1 } else { 2 }) {
            Some(arm) => self.decided_arm(arm),
            None => node,
        }
    }

    /// `Arguments.written_record`: a hash written at the argument, as the
    /// record it is.
    pub(crate) fn site_written_record(
        &mut self,
        arg: &Tree,
        exact_self: Option<TypeId>,
    ) -> Res<Option<TypeId>> {
        if arg.kind != "hash" {
            return Ok(None);
        }
        let mut fields = Vec::new();
        for pair in nodes(arg) {
            if pair.kind != "pair" {
                return Ok(None);
            }
            let (Some(key), Some(value)) = (pair.node(0), pair.node(1)) else {
                return Ok(None);
            };
            let atom = match crate::literal::written_literal(key) {
                Some(atom) if matches!(key.kind, "sym" | "str" | "int") => atom,
                _ => return Ok(None),
            };
            if !self.typed(value) {
                return Ok(None);
            }
            let ty = self.site_argument_type(value, exact_self, None)?;
            fields.push((atom, ty));
        }
        let steep = &mut self.builder.factory.steep;
        let kids: Vec<TypeId> = fields
            .into_iter()
            .map(|(atom, ty)| {
                let k = steep.k.field;
                steep.intern(k, &atom, &[ty])
            })
            .collect();
        let k = steep.k.record;
        Ok(Some(steep.intern(k, "", &kids)))
    }

    /// `Arguments.argument_type`: the type a call site keys an argument on.
    fn site_argument_type(
        &mut self,
        arg: &Tree,
        exact_self: Option<TypeId>,
        handed_self: Option<TypeId>,
    ) -> Res<TypeId> {
        if let Some(written) = self.written_literal(arg) {
            return Ok(written);
        }
        if let Some(written) = self.site_written_record(arg, exact_self)? {
            return Ok(written);
        }
        let ty = self
            .typing
            .borrow()
            .type_of(arg)
            .ok_or("an argument's type")?;
        if arg.kind == "self" {
            if let Some(handed) = handed_self {
                return Ok(handed);
            }
            if let Some(exact) = exact_self {
                let steep = &self.builder.factory.steep;
                if steep.kind(exact) == steep.k.name_instance {
                    let k = steep.k.object_state;
                    return Ok(self.builder.factory.steep.intern(k, "0|", &[exact]));
                }
            }
        }
        let steep = &self.builder.factory.steep;
        if steep.kind(ty) == steep.k.proc && arg.kind == "block" {
            let captures = self.captures(arg, exact_self);
            if crate::yields::params_under(arg, self.source.code, &captures).is_some() {
                if let Some(source) = crate::yields::block_source(arg, self.source.code) {
                    return Ok(self
                        .builder
                        .factory
                        .steep
                        .closed_proc(ty, &source, captures));
                }
            }
        }
        let ty = match exact_self {
            Some(exact) => self.builder.factory.steep.apply(
                ty,
                &Substitution {
                    dictionary: Vec::new(),
                    instance_type: None,
                    module_type: None,
                    self_type: Some(exact),
                },
            ),
            None => ty,
        };
        let vouched = self.typing.borrow().vouched_of(arg);
        if let Some(vouched) = vouched {
            if arg.kind == "lvar" || vouched == ty {
                return Ok(vouched);
            }
        }
        let steep = &mut self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.tuple {
            if arg.kind == "array" {
                return Ok(ty);
            }
            let members = steep.kids(ty).to_vec();
            let element = union_or_untyped(steep, &members);
            let k = steep.k.name_instance;
            return Ok(steep.intern(k, "::Array", &[element]));
        }
        if kind == steep.k.record {
            let fields = steep.kids(ty).to_vec();
            let keys: Vec<TypeId> = fields
                .iter()
                .map(|&field| {
                    let atom = steep.types.text(steep.atom(field)).to_string();
                    steep.record_key_type(&atom)
                })
                .collect();
            let values: Vec<TypeId> = fields.iter().map(|&field| steep.kids(field)[0]).collect();
            let key = union_or_untyped(steep, &keys);
            let value = union_or_untyped(steep, &values);
            let k = steep.k.name_instance;
            return Ok(steep.intern(k, "::Hash", &[key, value]));
        }
        Ok(ty)
    }

    /// `Specializations.unsolved_as_untyped`: the variables a check made up
    /// for a call's type arguments, as `untyped`.
    fn unsolved_as_untyped(&mut self, ty: TypeId) -> TypeId {
        let mut variables = Vec::new();
        crate::send::free_var_names(&self.builder.factory.steep, ty, &mut variables);
        let steep = &mut self.builder.factory.steep;
        let mut subst = steep_types::Subst::default();
        let any = steep.base(steep.k.any);
        for variable in variables {
            let name = steep.types.text(variable);
            let fresh = name
                .strip_suffix(')')
                .and_then(|rest| rest.rsplit_once('('))
                .is_some_and(|(_, digits)| {
                    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
                });
            if fresh {
                subst.add(variable, any);
            }
        }
        steep.subst(ty, &subst)
    }

    /// `Arguments.narrows_classes?`: an argument is an instance of a class
    /// narrower than the parameter it lands in.
    fn narrows_classes(
        &mut self,
        call: &CallRecord,
        positionals: &[TypeId],
        keywords: &[(String, TypeId)],
    ) -> bool {
        let Some(params) = self.actual_params(call) else {
            return false;
        };
        let mut pairs: Vec<(TypeId, Option<TypeId>)> = Vec::new();
        let mut declared = Vec::new();
        for (kind, ty) in &params.positionals {
            if *kind == crate::iface::Pos::Rest {
                break;
            }
            declared.push(*ty);
        }
        for (index, &ty) in positionals.iter().enumerate() {
            pairs.push((ty, declared.get(index).copied()));
        }
        for (name, ty) in keywords {
            let steep = &self.builder.factory.steep;
            let param = params
                .keywords
                .requireds
                .iter()
                .chain(params.keywords.optionals.iter())
                .find(|(key, _)| steep.types.text(*key) == name)
                .map(|(_, ty)| *ty);
            pairs.push((*ty, param));
        }
        let steep = &self.builder.factory.steep;
        pairs.iter().any(|&(ty, declared)| {
            let Some(declared) = declared else {
                return false;
            };
            let ty = crate::types::state_in(steep, ty).map_or(ty, |state| steep.kids(state)[0]);
            if steep.kind(ty) != steep.k.name_instance {
                return false;
            }
            let kind = steep.kind(declared);
            if kind == steep.k.union {
                declared != ty
            } else if kind == steep.k.name_instance {
                steep.atom(declared) != steep.atom(ty)
            } else {
                false
            }
        })
    }

    /// `Arguments.split_keyword_rest`: the keywords no parameter names, as
    /// the record a keyword rest parameter collects.
    fn split_keyword_rest(
        &mut self,
        call: &CallRecord,
        keywords: Vec<(String, TypeId)>,
    ) -> (Vec<(String, TypeId)>, Option<TypeId>) {
        let Some(params) = self.actual_params(call) else {
            return (keywords, None);
        };
        if params.keywords.rest.is_none() {
            return (keywords, None);
        }
        let steep = &self.builder.factory.steep;
        let names = |list: &Vec<(steep_types::Symbol, TypeId)>, name: &str| {
            list.iter().any(|(key, _)| steep.types.text(*key) == name)
        };
        let (named, rest): (Vec<_>, Vec<_>) = keywords.into_iter().partition(|(name, _)| {
            names(&params.keywords.requireds, name) || names(&params.keywords.optionals, name)
        });
        let steep = &mut self.builder.factory.steep;
        let kids: Vec<TypeId> = rest
            .into_iter()
            .map(|(name, ty)| {
                let k = steep.k.field;
                steep.intern(
                    k,
                    &format!("y:{}", crate::literal::escape(name.as_bytes())),
                    &[ty],
                )
            })
            .collect();
        let k = steep.k.record;
        let record = steep.intern(k, "", &kids);
        (named, Some(record))
    }

    /// The parameters of the method type a typed call took.
    fn actual_params(&self, call: &CallRecord) -> Option<crate::iface::Params> {
        if call.kind != CallKind::Typed {
            return None;
        }
        let method_type = call.actual_method_type?;
        self.builder
            .factory
            .steep
            .read_method_type(method_type)
            .function
            .params
    }
}

fn union_or_untyped(steep: &mut crate::types::Steep, types: &[TypeId]) -> TypeId {
    if types.is_empty() {
        steep.base(steep.k.any)
    } else {
        steep.union(types)
    }
}

/// `Arguments.receiver_ivars`: the ivars of the object the call is made on
/// whose contents are known.
fn receiver_ivars(
    steep: &crate::types::Steep,
    receiver_type: TypeId,
    self_ivars: &[(String, TypeId)],
    class_states: &[(String, crate::type_env::ClassState)],
) -> Vec<(String, TypeId)> {
    let kind = steep.kind(receiver_type);
    if kind == steep.k.self_type {
        return self_ivars.to_vec();
    }
    if kind == steep.k.singleton {
        let name = steep.types.text(steep.atom(receiver_type));
        return class_states
            .iter()
            .find(|(class, _)| class == name)
            .map(|(_, ivars)| ivars.clone())
            .unwrap_or_default();
    }
    let state = if kind == steep.k.intersection {
        steep
            .kids(receiver_type)
            .iter()
            .copied()
            .find(|&t| steep.kind(t) == steep.k.object_state)
    } else {
        Some(receiver_type)
    };
    match state {
        Some(state) if steep.kind(state) == steep.k.object_state => {
            crate::types::state_ivars(steep, state)
        }
        _ => Vec::new(),
    }
}

/// `Arguments.callee_class_states`: the class states a callee is checked
/// under, but its receiver's own.
fn callee_class_states(
    steep: &crate::types::Steep,
    call: &CallRecord,
    class_states: Vec<(String, crate::type_env::ClassState)>,
) -> Vec<(String, crate::type_env::ClassState)> {
    let receiver = call.receiver_type;
    if call.kind == CallKind::Typed && steep.kind(receiver) == steep.k.singleton {
        let name = steep.types.text(steep.atom(receiver));
        return class_states
            .into_iter()
            .filter(|(class, _)| class != name)
            .collect();
    }
    class_states
}

/// The `Value`s an exit holds, as types; `None` where one is a type the
/// port has no form for.
pub(crate) fn exit_types(values: &[(String, Value)]) -> Option<Vec<(String, TypeId)>> {
    values
        .iter()
        .map(|(name, value)| match value {
            Value::Type(ty) => Some((name.clone(), *ty)),
            Value::Unrepresentable => None,
        })
        .collect()
}
