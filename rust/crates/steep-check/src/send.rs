//! A method call without a block: `TypeConstruction#type_send`,
//! `type_send_interface`, `type_method_call`, `try_method_type` and
//! `type_check_args`, with `SendArgs`' positional and keyword pairing.

use std::cell::RefCell;
use std::rc::Rc;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::{Symbol, TypeId};

use crate::blocks::BlockCall;
use crate::construction::{
    CallDecls, CallKind, CallRecord, Construction, Context, DeclLocation, Pair,
};
use crate::iface::{MethodType, Params, Pos};
use crate::shape::{Entry, MethodDef, Overload};
use crate::subtyping::{Constraints, Variance};
use crate::supers::is_super;
use crate::type_env::{PureCall, TypeEnv};
use crate::types::Substitution;

/// `MethodCall::MethodDecl#method_name`, as `Type#name` or `Type.name`.
pub(crate) fn decl_names(overload: &Overload, method_name: &str) -> Vec<String> {
    overload
        .defs
        .iter()
        .map(|def| {
            let type_name = def.implemented_in.as_ref().unwrap_or(&def.defined_in);
            if method_name == "new" && def.member_name.as_deref() == Some("initialize") {
                format!("{type_name}.{method_name}")
            } else if def.singleton_member {
                format!("{}.{method_name}", def.defined_in)
            } else {
                format!("{}#{method_name}", def.defined_in)
            }
        })
        .collect()
}

pub(crate) fn decl_locations(overload: &Overload) -> Vec<Option<DeclLocation>> {
    overload
        .defs
        .iter()
        .map(|def| def.location.clone())
        .collect()
}

/// Whether the method may answer a `nil` its declaration does not say.
fn leaves_nil_out(overload: &Overload) -> bool {
    let mut annotations = overload.defs.iter().flat_map(|def| def.annotations.iter());
    annotations.any(|annotation| &**annotation == "implicitly-returns-nil")
}

/// Whether every decl of an overload is an attribute.
fn attrs(overload: &Overload) -> bool {
    !overload.defs.is_empty() && overload.defs.iter().all(|def| def.attr_ivar.is_some())
}

/// `ObjectStates.initialize_call?` of an overload's decls.
fn initializes(overload: &Overload) -> bool {
    !overload.defs.is_empty()
        && overload
            .defs
            .iter()
            .all(|def| def.member_name.as_deref() == Some("initialize"))
}

/// What `dispatch_send` leaves: the call's type and constr, the receiver's
/// type before and after `widen_receiver`, and the name a by-name send
/// dispatched to.
type Dispatched = (TypeId, Context, Option<TypeId>, Option<String>, TypeId);

/// A send `dispatch_send` typed, one it typed as the delegation it
/// forwards to, or one it typed a branch of the receiver at a time.
enum Sent {
    Dispatched(Dispatched),
    Inlined(Pair),
    Correlated(Pair, TypeId),
}

/// A call as `try_method_type` answers it.
pub(crate) struct Call {
    pub(crate) kind: CallKind,
    pub(crate) return_type: TypeId,
    /// `MethodCall::Typed#pure?`: no decl is annotated `%a{impure}`.
    pure: bool,
    decl_names: Vec<String>,
    /// The method type of the overload the call took, for the
    /// `LogicTypeInterpreter` (`method_decls`).
    decl_types: Vec<TypeId>,
    /// Where each decl's method type is written: `defn.type.location`.
    decl_locations: Vec<Option<DeclLocation>>,
    /// `deprecated_send?`: the message of the first decl deprecated.
    deprecated: Option<Option<String>>,
    /// `attr_method_backing_ivar(method_decls)`.
    pub(crate) backing_ivar: Option<String>,
    /// `ObjectStates.initialize_call?`: every decl is an `initialize`.
    initializes: bool,
    /// Every decl is an attribute.
    attrs: bool,
    leaves_nil_out: bool,
    /// The method type the call was typed with, its solution applied.
    actual_method_type: Option<TypeId>,
    /// `MethodCall::Special`: a typing rule of its own answered it.
    special: bool,
    pub(crate) errors: Vec<crate::construction::Pending>,
}

impl Construction<'_, '_> {
    /// `record_vouched_arguments`: each record a held local hands on
    /// (`HashMutation.vouch_held_records`), and each array an accumulator
    /// built for an argument, as what the argument holds.
    pub(crate) fn record_vouched_arguments(
        &mut self,
        ctx: &Context,
        arguments: &[&Tree],
    ) -> Res<()> {
        for &argument in arguments {
            if argument.kind != "lvar" {
                continue;
            }
            let Some(name) = sym(argument.children.first()) else {
                continue;
            };
            if !self.followed_local(ctx, &name) {
                continue;
            }
            if let Some(record) = self.held_local_record(ctx, argument) {
                self.typing.borrow_mut().add_vouched(argument, record);
            }
        }
        if self.source.accumulators.at_args.is_empty() {
            return Ok(());
        }
        for &argument in arguments {
            let values: Vec<&Tree> = if argument.kind == "kwargs" {
                crate::local_assignments::nodes(argument)
                    .filter(|pair| pair.kind == "pair")
                    .filter_map(|pair| pair.node(1))
                    .collect()
            } else {
                vec![argument]
            };
            for value in values {
                let Some(elements) = self
                    .source
                    .accumulators
                    .at_args
                    .get(&(value as *const Tree))
                    .cloned()
                else {
                    continue;
                };
                let Some(types) = self.contents_types(ctx, &elements, None)? else {
                    continue;
                };
                let k = self.builder.factory.steep.k.tuple;
                let tuple = self.builder.factory.steep.intern(k, "", &types);
                self.typing.borrow_mut().add_vouched(value, tuple);
            }
        }
        Ok(())
    }
}

/// The record `add_call` keeps of a call `try_method_type` answered.
fn call_record(call: &Call, method_name: &str, receiver_type: TypeId) -> CallRecord {
    CallRecord {
        kind: call.kind,
        pure: call.pure,
        method_name: method_name.to_string(),
        return_type: call.return_type,
        receiver_type,
        key: None,
        decls: call.decl_types.clone(),
        decl_locations: call.decl_locations.clone(),
        backing_ivar: call.backing_ivar.clone(),
        decl_names: call.decl_names.clone(),
        initializes: call.initializes,
        attrs: call.attrs,
        leaves_nil_out: call.leaves_nil_out,
        actual_method_type: call.actual_method_type,
        special: call.special,
    }
}

pub(crate) fn sym(child: Option<&Child>) -> Option<String> {
    match child {
        Some(Child::Sym(name)) => Some(String::from_utf8_lossy(name).into_owned()),
        _ => None,
    }
}

fn arguments(node: &Tree) -> Vec<&Tree> {
    node.children
        .iter()
        .skip(2)
        .filter_map(|c| match c {
            Child::Node(t) => Some(t),
            _ => None,
        })
        .collect()
}

/// `NodeHelper#value_node?`.
fn value_node(node: &Tree) -> bool {
    let children = || {
        node.children.iter().filter_map(|c| match c {
            Child::Node(t) => Some(t),
            _ => None,
        })
    };
    match node.kind {
        "self" | "true" | "false" | "str" | "sym" | "int" | "float" | "nil" | "lvar" | "ivar" => {
            true
        }
        "const" => children().all(|c| c.kind == "cbase" || value_node(c)),
        "array" | "dstr" | "begin" => children().all(value_node),
        "hash" => children().all(|pair| {
            pair.children.iter().all(|c| match c {
                Child::Node(t) => value_node(t),
                _ => true,
            })
        }),
        _ => false,
    }
}

impl Construction<'_, '_> {
    /// `type_send` of a `:send` with no block.
    pub(crate) fn type_send(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        self.type_send_with(ctx, node, node, None, hint)
    }

    /// `type_send`: `node` is the call, `send_node` the `:send` it writes,
    /// and `block` the block it is given, if any.
    pub(crate) fn type_send_with(
        &mut self,
        ctx: &Context,
        node: &Tree,
        send_node: &Tree,
        block: Option<BlockCall<'_>>,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        if let (true, Some(block)) = (is_super(send_node), block) {
            return self.super_with_block(ctx, send_node, block, hint);
        }
        let (ty, ctx, unwidened, dispatched, receiver_type) =
            match self.dispatch_send(ctx, node, send_node, block, hint)? {
                Sent::Dispatched(dispatched) => dispatched,
                Sent::Inlined(pair) => return Ok(pair),
                Sent::Correlated((ty, ctx), receiver_type) => {
                    let arguments = arguments(send_node);
                    let ctx =
                        self.after_call(ctx, node, send_node.node(0), receiver_type, &arguments)?;
                    return Ok((ty, ctx));
                }
            };
        let all_arguments = arguments(send_node);
        let (method_name, arguments) = match &dispatched {
            Some(name) => (name.clone(), all_arguments[1..].to_vec()),
            None => (
                sym(send_node.children.get(1)).ok_or("method name")?,
                all_arguments,
            ),
        };
        let (ty, ctx) = match (send_node.node(0), unwidened, block) {
            (Some(receiver), Some(unwidened), None) => {
                let private = receiver.kind == "self";
                self.fold_in_place(
                    ctx,
                    node,
                    receiver,
                    unwidened,
                    &method_name,
                    &arguments,
                    ty,
                    private,
                )?
            }
            _ => (ty, ctx),
        };
        let ctx = self.after_call(ctx, node, send_node.node(0), receiver_type, &arguments)?;
        Ok((ty, ctx))
    }

    /// `type_send` up to `ObjectStates.after_call`.
    fn dispatch_send(
        &mut self,
        ctx: &Context,
        node: &Tree,
        send_node: &Tree,
        block: Option<BlockCall<'_>>,
        hint: Option<TypeId>,
    ) -> Res<Sent> {
        let receiver = send_node.node(0);
        let method_name = sym(send_node.children.get(1)).ok_or("method name")?;
        let arguments = arguments(send_node);
        let (mut recv_type, constr) = match receiver {
            Some(receiver) => self.synthesize(ctx, receiver, None, false)?,
            None => (self.self_kind(), ctx.clone()),
        };
        if send_node.kind == "csend" {
            recv_type = match self.builder.factory.unwrap_optional(recv_type)? {
                Some(unwrapped) => unwrapped,
                None => self.base_of(|k| k.bot),
            };
        }
        let mut receiver_type = self
            .builder
            .factory
            .deep_expand_alias(recv_type)?
            .ok_or("a receiver whose alias does not expand")?;
        let self_type = constr.self_type();
        if self.is_kind(receiver_type, |k| k.self_type) && self.untyped(self_type) {
            receiver_type = self_type;
        }
        let (receiver_type, constr) = match receiver {
            Some(receiver) => self.read_through(constr, receiver, receiver_type, &method_name)?,
            None => (receiver_type, constr),
        };
        let private = receiver.is_none_or(|r| r.kind == "self");
        let dispatch = self.send_dispatch(&constr, receiver_type, &method_name, &arguments)?;
        let (constr, method_name, arguments, private) = match &dispatch {
            Some((name_node, dispatched, reaches_private)) => {
                let constr = self.synthesize(&constr, name_node, None, false)?.1;
                (
                    constr,
                    dispatched.clone(),
                    arguments[1..].to_vec(),
                    *reaches_private,
                )
            }
            None => (constr, method_name, arguments, private),
        };
        let dispatched = dispatch.as_ref().map(|(_, name, _)| name.clone());
        if block.is_none() {
            if let Some(pair) =
                self.ivar_set(&constr, node, receiver_type, &method_name, &arguments)?
            {
                return Ok(Sent::Inlined(pair));
            }
        }
        let constr = match block {
            Some(block) => self.widen_changed_in(&constr, &block)?,
            None => constr,
        };
        let unwidened = receiver.map(|_| receiver_type);
        let (receiver_type, constr) = match receiver {
            Some(receiver) => self.widen_receiver(
                &constr,
                receiver,
                receiver_type,
                &method_name,
                private,
                block.as_ref(),
            )?,
            None => (receiver_type, constr),
        };
        let receiver_type = match (receiver, &block) {
            (Some(receiver), Some(block)) => {
                self.tap_receiver_type(&constr, block.node, receiver, receiver_type, &method_name)?
            }
            _ => receiver_type,
        };
        if let Some(receiver) = receiver {
            let inlined = self.try_delegation_inline(
                &constr,
                node,
                receiver,
                receiver_type,
                &method_name,
                hint,
            )?;
            if let Some(pair) = inlined {
                return Ok(Sent::Inlined(pair));
            }
            let correlated = self.try_correlated_paths(
                &constr,
                node,
                receiver,
                receiver_type,
                &method_name,
                &arguments,
                block,
                hint,
                private,
            )?;
            if let Some(pair) = correlated {
                return Ok(Sent::Correlated(pair, receiver_type));
            }
        }

        if self.untyped(receiver_type) || self.is_kind(receiver_type, |k| k.bot) {
            let constr = self.synthesize_children_skipping(&constr, send_node, receiver)?;
            if let Some(block) = block {
                self.type_block_without_hint(&constr, &block)?;
            }
            let kind = if self.is_kind(receiver_type, |k| k.bot) {
                CallKind::Unreachable
            } else {
                CallKind::Untyped
            };
            let ty = if kind == CallKind::Unreachable {
                self.base_of(|k| k.bot)
            } else {
                self.base_of(|k| k.any)
            };
            let (ty, ctx) = self.add_call(node, kind, false, &method_name, ty, ty, &[], constr)?;
            return Ok(Sent::Dispatched((
                ty,
                ctx,
                unwidened,
                dispatched,
                receiver_type,
            )));
        }

        let shape = self.calculate_interface(&constr, receiver_type, private)?;
        let entry = match &shape {
            Some(shape) => self.builder.entry(&shape.methods, &method_name)?,
            None => None,
        };
        let Some(entry) = entry else {
            let constr = match (block, &shape) {
                (Some(_), None) => self.synthesize_children_skipping(&constr, node, None)?,
                (Some(block), Some(_)) => {
                    self.type_block_without_hint(&constr, &block)?;
                    constr
                }
                (None, _) => self.synthesize_children_skipping(&constr, node, receiver)?,
            };
            let any = self.base_of(|k| k.any);
            let error = if let Some((name_node, _, reaches_private)) = &dispatch {
                let spelling = sym(send_node.children.get(1)).ok_or("method name")?;
                let private_method = !reaches_private
                    && self.declares_private_method(&constr, receiver_type, &method_name)?;
                let ty = shape.as_ref().map_or(receiver_type, |shape| shape.ty);
                let ty = self.type_s(ty);
                let header = if private_method {
                    format!("`{spelling}` cannot call `{method_name}` on `{ty}`, which declares it private")
                } else {
                    format!("`{spelling}` names `{method_name}`, which type `{ty}` does not have")
                };
                let range = name_node.loc.as_ref().and_then(|loc| loc.expression);
                let note = crate::construction::Note {
                    actual: None,
                    detail: None,
                    header: Some(header),
                    range: Some(range.map(|r| (r.begin, r.end))),
                };
                ("Ruby::UnresolvedSend", node as *const Tree, Some(note))
            } else {
                let ty = shape.as_ref().map_or(receiver_type, |shape| shape.ty);
                let ty = crate::type_text::to_s(&self.builder.factory.steep, ty);
                let note = crate::construction::Note {
                    actual: None,
                    detail: None,
                    header: Some(format!("Type `{ty}` does not have method `{method_name}`")),
                    range: None,
                };
                ("Ruby::NoMethod", node as *const Tree, Some(note))
            };
            let (ty, ctx) = self.add_call(
                node,
                CallKind::NoMethod,
                false,
                &method_name,
                receiver_type,
                any,
                &[error],
                constr,
            )?;
            return Ok(Sent::Dispatched((
                ty,
                ctx,
                unwidened,
                dispatched,
                receiver_type,
            )));
        };
        let interface_type = shape.as_ref().map_or(receiver_type, |shape| shape.ty);
        let (ty, ctx) = self.type_send_interface(
            &constr,
            node,
            &entry,
            interface_type,
            receiver,
            receiver_type,
            &method_name,
            &arguments,
            block,
            hint,
        )?;
        Ok(Sent::Dispatched((
            ty,
            ctx,
            unwidened,
            dispatched,
            receiver_type,
        )))
    }

    /// `declares_private_method?`.
    fn declares_private_method(
        &mut self,
        ctx: &Context,
        receiver_type: TypeId,
        method_name: &str,
    ) -> Res<bool> {
        let Some(shape) = self.calculate_interface(ctx, receiver_type, true)? else {
            return Ok(false);
        };
        Ok(self
            .builder
            .entry(&shape.methods, method_name)?
            .is_some_and(|entry| entry.private))
    }

    /// `Yields.block_given`: in a body checked under one call's arguments,
    /// whether that call passed a block.
    fn block_given(&mut self, ctx: &Context, node: &Tree) -> Res<Option<TypeId>> {
        if !self.frame_reader(ctx, node)? {
            return Ok(None);
        }
        let Some(method) = ctx.method.clone() else {
            return Ok(None);
        };
        let Some(arguments) = self.specialization_arguments(method.def_node()) else {
            return Ok(None);
        };
        let given = arguments.passes_block();
        Ok(Some(self.literal(if given { "b:true" } else { "b:false" })))
    }

    /// `block_given?` narrowing: the method's block parameter is present
    /// where it answers true and `nil` where it answers false.
    fn block_given_narrowing(&mut self, ctx: &Context, call: &Call) -> Res<Option<TypeId>> {
        let kernel = !call.decl_names.is_empty()
            && call.decl_names.iter().all(|name| {
                let name = name.strip_prefix("::").unwrap_or(name);
                name == "Kernel#block_given?"
            });
        if !kernel {
            return Ok(None);
        }
        let Some(block_var) = ctx.method.as_ref().and_then(|m| m.block_param_name()) else {
            return Ok(None);
        };
        let Some(var_type) = ctx.env.name(&block_var) else {
            return Ok(None);
        };
        let Some(unwrapped) = self.builder.factory.unwrap_optional(var_type)? else {
            return Ok(None);
        };
        let nil = self.base_of(|k| k.nil);
        let truthy = Rc::new(
            ctx.env
                .refine_types(&[(block_var.clone(), unwrapped)], &[], &[]),
        );
        let falsy = Rc::new(ctx.env.refine_types(&[(block_var, nil)], &[], &[]));
        let mut typing = self.typing.borrow_mut();
        Ok(Some(typing.make_logic_env(
            &mut self.builder.factory.steep,
            truthy,
            falsy,
            call.return_type,
        )))
    }

    /// `send_dispatch`: `recv.send(:name, …)` with a literal name, through
    /// the language's `send`, is a call of `name`: the name's node, the
    /// method, and whether it reaches private methods.
    fn send_dispatch<'t>(
        &mut self,
        ctx: &Context,
        receiver_type: TypeId,
        method_name: &str,
        arguments: &[&'t Tree],
    ) -> Res<Option<(&'t Tree, String, bool)>> {
        let reaches_private = match method_name {
            "send" | "__send__" => true,
            "public_send" => false,
            _ => return Ok(None),
        };
        let Some(&name_node) = arguments.first() else {
            return Ok(None);
        };
        let dispatched = match (name_node.kind, name_node.children.first()) {
            ("sym", Some(Child::Sym(name))) | ("str", Some(Child::Str(name))) => {
                String::from_utf8_lossy(name).into_owned()
            }
            _ => return Ok(None),
        };
        let core = self.core_send(ctx, receiver_type, method_name)?;
        Ok(core.then_some((name_node, dispatched, reaches_private)))
    }

    /// `core_send?`: every method the call may run is the language's own.
    fn core_send(&mut self, ctx: &Context, receiver_type: TypeId, method_name: &str) -> Res<bool> {
        let Some(shape) = self.calculate_interface(ctx, receiver_type, true)? else {
            return Ok(false);
        };
        let Some(entry) = self.builder.entry(&shape.methods, method_name)? else {
            return Ok(false);
        };
        let defs: Vec<&MethodDef> = entry.overloads.iter().flat_map(|o| o.defs.iter()).collect();
        Ok(!defs.is_empty()
            && defs
                .iter()
                .all(|d| matches!(&*d.defined_in, "::BasicObject" | "::Kernel" | "::Object")))
    }

    /// `IvarSet.typed`: `klass.instance_variable_set(:@x, value)`, the core
    /// method called on a class object other than `self`, writes that
    /// class's `@x`: where the checker follows the class's state, it holds
    /// the value written.
    fn ivar_set(
        &mut self,
        ctx: &Context,
        node: &Tree,
        receiver_type: TypeId,
        method_name: &str,
        arguments: &[&Tree],
    ) -> Res<Option<Pair>> {
        let (&[ivar_node, value], "instance_variable_set", "send") =
            (arguments, method_name, node.kind)
        else {
            return Ok(None);
        };
        let steep = &self.builder.factory.steep;
        if steep.kind(receiver_type) != steep.k.singleton || receiver_type == ctx.self_type() {
            return Ok(None);
        }
        let name = steep.types.text(steep.atom(receiver_type)).to_string();
        let ivar = match (ivar_node.kind, ivar_node.children.first()) {
            ("sym", Some(Child::Sym(ivar))) => String::from_utf8_lossy(ivar).into_owned(),
            _ => return Ok(None),
        };
        if !(ivar.starts_with('@') && !ivar.starts_with("@@") && ivar.len() > 1)
            || !self.core_send(ctx, receiver_type, method_name)?
        {
            return Ok(None);
        }
        let (ty, ctx) = self.synthesize(ctx, value, None, false)?;
        let operand = match self.site_written_record(value, None)? {
            Some(record) => Some(record),
            None => self.site_written_array(value),
        };
        let operand = match operand {
            Some(operand) => operand,
            None => match self.born_state(&ctx, &name, &ivar, value, ty)? {
                Some(state) => state,
                None => self.literal_operand_type(&ctx, Some(value), ty)?,
            },
        };
        let kept = self.state_value(operand)
            || crate::types::state_in(&self.builder.factory.steep, operand).is_some();
        let mut env = (*ctx.env).clone();
        let mut ivars = env.class_states.get(&name).cloned().unwrap_or_default();
        ivars.retain(|(held, _)| *held != ivar);
        if kept {
            ivars.push((ivar.clone(), operand));
        }
        if ivars.is_empty() {
            env.class_states.shift_remove(&name);
        } else {
            env.class_states.insert(name, ivars);
        }
        let symbol = {
            let steep = &mut self.builder.factory.steep;
            let atom = format!("y:{}", crate::literal::escape(ivar.as_bytes()));
            steep.intern(steep.k.literal, &atom, &[])
        };
        let mut typing = self.typing.borrow_mut();
        typing.add_typing(ivar_node, symbol);
        typing.add_typing(node, ty);
        Ok(Some((ty, ctx.with_env(env))))
    }

    /// `StringMutation.preserves?`: the call by `method_name` leaves a
    /// `String` receiver as it was, through each of `keys`.
    fn string_preserves(
        &mut self,
        ctx: &Context,
        method_name: &str,
        keys: &[String],
        block: bool,
        visiting: &mut Vec<String>,
    ) -> Res<bool> {
        if block || keys.is_empty() {
            return Ok(false);
        }
        for key in keys {
            let kept = if crate::literal::STRING_MUTATION_ENTRIES.contains(&key.as_str()) {
                !self.registry.blocked(key)
            } else {
                self.string_kept_by_body(ctx, method_name, visiting)?
            };
            if !kept {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `StringMutation.kept_by_body?`: the project's own `String#method_name`
    /// hands `self` to nothing but a call, and every call it makes on `self`
    /// preserves it.
    fn string_kept_by_body(
        &mut self,
        ctx: &Context,
        method_name: &str,
        visiting: &mut Vec<String>,
    ) -> Res<bool> {
        if visiting.iter().any(|visited| visited == method_name) {
            return Ok(true);
        }
        let Some((_, body)) = self.resolved_body("::String", false, method_name) else {
            return Ok(false);
        };
        if body.self_in_calls_only != Some(true) || body.super_args.is_some() {
            return Ok(false);
        }
        visiting.push(method_name.to_string());
        let mut kept = true;
        for sent in &body.self_sends {
            let keys = self.string_method_keys(ctx, sent.as_str(), true)?;
            if !self.string_preserves(ctx, sent.as_str(), &keys, false, visiting)? {
                kept = false;
                break;
            }
        }
        visiting.pop();
        Ok(kept)
    }

    /// `StringMutation.preserves?` for a call on a `String` that is not the
    /// receiver of the call being typed (`private: false`).
    pub(crate) fn string_preserved(
        &mut self,
        ctx: &Context,
        method_name: &str,
        block: bool,
    ) -> Res<bool> {
        let keys = self.string_method_keys(ctx, method_name, false)?;
        self.string_preserves(ctx, method_name, &keys, block, &mut Vec::new())
    }

    /// `StringMutation.widen_receiver`, for a receiver holding a `String`
    /// literal: a call that may change the string in place widens what the
    /// variable holds to `String`.
    fn widen_receiver(
        &mut self,
        ctx: &Context,
        receiver: &Tree,
        receiver_type: TypeId,
        method_name: &str,
        private: bool,
        block_call: Option<&crate::blocks::BlockCall>,
    ) -> Res<(TypeId, Context)> {
        if self.is_kind(receiver_type, |k| k.tuple) {
            return self.widen_tuple(
                ctx,
                receiver,
                receiver_type,
                method_name,
                private,
                block_call,
            );
        }
        let contents = crate::types::state_contents(&self.builder.factory.steep, receiver_type);
        if self.is_kind(receiver_type, |k| k.record) || contents.is_some() {
            let Some(record) = contents else {
                return self.widen_record(
                    ctx,
                    receiver,
                    receiver_type,
                    method_name,
                    private,
                    block_call,
                );
            };
            let (ty, ctx) =
                self.widen_record(ctx, receiver, record, method_name, private, block_call)?;
            let hash = self.untyped_hash();
            let keys = self.method_keys(&ctx, hash, method_name, private)?;
            let writes = block_call.is_some() || self.only(&keys, crate::object_states::WRITES);
            let kept = ty == record || !writes;
            return Ok((if kept { receiver_type } else { ty }, ctx));
        }
        let widened = self.widen_string(receiver_type);
        if widened == receiver_type {
            return Ok((receiver_type, ctx.clone()));
        }
        let keys = self.string_method_keys(ctx, method_name, private)?;
        if self.string_preserves(
            ctx,
            method_name,
            &keys,
            block_call.is_some(),
            &mut Vec::new(),
        )? {
            return Ok((receiver_type, ctx.clone()));
        }
        let name = sym(receiver.children.first());
        let env = match (receiver.kind, name) {
            ("lvar", Some(name)) => Some(ctx.env.refine_types(&[(name, widened)], &[], &[])),
            ("ivar", Some(name)) => Some(ctx.env.refine_types(&[], &[(name, widened)], &[])),
            _ => None,
        };
        Ok((
            widened,
            env.map_or_else(|| ctx.clone(), |env| ctx.with_env(env)),
        ))
    }

    /// `HashMutation.widen_record`, for a call with no block.
    fn widen_record(
        &mut self,
        ctx: &Context,
        receiver: &Tree,
        receiver_type: TypeId,
        method_name: &str,
        private: bool,
        block: Option<&crate::blocks::BlockCall>,
    ) -> Res<(TypeId, Context)> {
        let any = self.base_of(|k| k.any);
        let k = self.builder.factory.steep.k.name_instance;
        let hash = self.builder.factory.steep.intern(k, "::Hash", &[any, any]);
        let keys = self.method_keys(ctx, hash, method_name, private)?;
        let (receiver_type, consumed) =
            match self.consumed(ctx, receiver, receiver_type, &keys, block.is_some())? {
                Some((flat, consumed)) => (flat, Some(consumed)),
                None => (receiver_type, None),
            };
        let ctx = consumed.as_ref().unwrap_or(ctx);
        if self.hash_reads(&keys) && block.is_none_or(|block| self.reads_elements_in(block.node)) {
            return Ok((receiver_type, ctx.clone()));
        }
        let writes = block.is_none() && self.only(&keys, crate::object_states::WRITES);
        if receiver.kind == "lvar" || self.entered_with(ctx, receiver) {
            let hash = self.unknown_contents(ctx, receiver);
            if writes {
                return Ok((hash, ctx.clone()));
            }
            return Ok((hash, self.refined(ctx.clone(), receiver, hash)));
        }
        if writes {
            if let Some((state, ivar)) = self.read_off_state(receiver)? {
                let back = self.builder.factory.steep.kids(state)[0];
                return Ok((self.declared_on(back, &ivar), ctx.clone()));
            }
        }
        if writes && self.path(ctx, receiver, true)?.is_some() {
            return Ok((self.unknown_contents(ctx, receiver), ctx.clone()));
        }
        let Some(ivar) = self.memo_held_ivar(ctx, receiver, receiver_type)? else {
            return Ok((receiver_type, ctx.clone()));
        };
        let declared = self.declared_hash(ctx, &ivar);
        if block.is_none() && self.only(&keys, crate::record_fold::STORES) {
            return Ok((declared, ctx.clone()));
        }
        Ok((
            declared,
            self.remembered_as(ctx.clone(), receiver, &ivar, declared),
        ))
    }

    /// `StringMutation.widen`: each `String` literal member to `String`.
    pub(crate) fn widen_string(&mut self, ty: TypeId) -> TypeId {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.literal {
            let atom = steep.types.text(steep.atom(ty));
            return if atom.starts_with("s:") {
                self.instance("::String")
            } else {
                ty
            };
        }
        if kind == steep.k.union || kind == steep.k.intersection {
            let members = steep.kids(ty).to_vec();
            let widened: Vec<TypeId> = members.iter().map(|&m| self.widen_string(m)).collect();
            if widened == members {
                return ty;
            }
            let steep = &mut self.builder.factory.steep;
            return if kind == steep.k.union {
                steep.union(&widened)
            } else {
                steep.intersection(&widened)
            };
        }
        ty
    }

    /// `MethodIdentity.keys(String, method_name)`.
    fn string_method_keys(
        &mut self,
        ctx: &Context,
        method_name: &str,
        private: bool,
    ) -> Res<Vec<String>> {
        let string = self.instance("::String");
        self.method_keys(ctx, string, method_name, private)
    }

    /// `MethodIdentity.keys`: the method keys `method_name` resolves to on
    /// `ty`.
    pub(crate) fn method_keys(
        &mut self,
        ctx: &Context,
        ty: TypeId,
        method_name: &str,
        private: bool,
    ) -> Res<Vec<String>> {
        let Some(shape) = self.calculate_interface(ctx, ty, private)? else {
            return Ok(Vec::new());
        };
        let Some(entry) = self.builder.entry(&shape.methods, method_name)? else {
            return Ok(Vec::new());
        };
        let mut keys: Vec<String> = Vec::new();
        for overload in entry.overloads.iter() {
            for name in decl_names(overload, method_name) {
                let key = if name.starts_with("::") {
                    name
                } else {
                    format!("::{name}")
                };
                if !keys.contains(&key) {
                    keys.push(key);
                }
            }
        }
        Ok(keys)
    }

    fn self_kind(&mut self) -> TypeId {
        self.base_of(|k| k.self_type)
    }

    pub(crate) fn base_of(&mut self, kind: fn(&crate::types::Kinds) -> Symbol) -> TypeId {
        let k = kind(&self.builder.factory.steep.k);
        self.builder.factory.steep.base(k)
    }

    pub(crate) fn is_kind(&self, ty: TypeId, kind: fn(&crate::types::Kinds) -> Symbol) -> bool {
        let steep = &self.builder.factory.steep;
        steep.kind(ty) == kind(&steep.k)
    }

    /// `Union.used_as_untyped?`.
    pub(crate) fn untyped(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        let any = |t: TypeId| steep.kind(t) == steep.k.any;
        any(ty) || (steep.kind(ty) == steep.k.union && steep.kids(ty).iter().any(|&t| any(t)))
    }

    /// `synthesize_children(node, skips: [receiver])`.
    fn synthesize_children_skipping(
        &mut self,
        ctx: &Context,
        node: &Tree,
        skip: Option<&Tree>,
    ) -> Res<Context> {
        let mut ctx = ctx.clone();
        for child in node.children.iter() {
            if let Child::Node(child) = child {
                if skip.is_some_and(|s| std::ptr::eq(s, child)) {
                    continue;
                }
                ctx = self.synthesize(&ctx, child, None, false)?.1;
            }
        }
        Ok(ctx)
    }

    /// `builder_config`, then `checker.builder.shape`, public unless the call
    /// is on `self`.
    pub(crate) fn calculate_interface(
        &mut self,
        ctx: &Context,
        ty: TypeId,
        private: bool,
    ) -> Res<Option<crate::shape::Shape>> {
        let config = crate::builder::Config {
            self_type: Some(ctx.self_type()),
            class_type: ctx.module_type,
            instance_type: ctx.instance_type,
            variable_bounds: ctx.upper_bounds().collect(),
        };
        let shape = self.builder.shape(ty, &config)?;
        Ok(if private {
            shape
        } else {
            shape.map(|s| s.public_shape())
        })
    }

    /// `add_call`: records the call and its errors, and types the node.
    #[allow(clippy::too_many_arguments)]
    fn add_call(
        &mut self,
        node: &Tree,
        kind: CallKind,
        pure: bool,
        method_name: &str,
        receiver_type: TypeId,
        return_type: TypeId,
        errors: &[crate::construction::Pending],
        ctx: Context,
    ) -> Res<Pair> {
        let pair = self.add_call_keyed(
            node,
            kind,
            pure,
            None,
            method_name,
            receiver_type,
            return_type,
            errors,
            CallDecls::default(),
            ctx,
        );
        self.record_call_facts(node, &pair.1)?;
        Ok(pair)
    }

    /// What `TypeConstruction#add_call` records of every call besides the
    /// call itself: the `self` it was made on, and what that `self` held,
    /// under `entered`.
    fn record_call_facts(&mut self, node: &Tree, entered: &Context) -> Res<()> {
        if !self.specializations.reads_call_facts() {
            return Ok(());
        }
        let Some(call) = self.typing.borrow().call_of(node).cloned() else {
            return Ok(());
        };
        let facts = self.call_facts(entered, &call, node, entered.self_type())?;
        self.typing.borrow_mut().add_call_facts(node, facts);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn add_call_keyed(
        &mut self,
        node: &Tree,
        kind: CallKind,
        pure: bool,
        key: Option<String>,
        method_name: &str,
        receiver_type: TypeId,
        return_type: TypeId,
        errors: &[crate::construction::Pending],
        decls: CallDecls,
        ctx: Context,
    ) -> Pair {
        let mut typing = self.typing.borrow_mut();
        for pending in errors {
            typing.add_pending(pending);
        }
        typing.add_typing(node, return_type);
        typing.add_call(
            node,
            CallRecord {
                kind,
                pure,
                method_name: method_name.to_string(),
                return_type,
                receiver_type,
                key,
                decls: decls.types,
                decl_locations: decls.locations,
                backing_ivar: decls.backing_ivar,
                decl_names: decls.names,
                initializes: decls.initializes,
                attrs: decls.attrs,
                leaves_nil_out: decls.leaves_nil_out,
                actual_method_type: decls.actual_method_type,
                special: decls.special,
            },
        );
        drop(typing);
        (return_type, ctx)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn type_send_interface(
        &mut self,
        ctx: &Context,
        node: &Tree,
        entry: &Entry,
        interface_type: TypeId,
        receiver: Option<&Tree>,
        receiver_type: TypeId,
        method_name: &str,
        arguments: &[&Tree],
        block: Option<BlockCall<'_>>,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let written = self.array_writes_entry(ctx, entry, receiver_type, method_name);
        let entry = written.as_ref().unwrap_or(entry);
        let Some((mut call, mut constr)) = self.type_method_call(
            ctx,
            node,
            entry,
            receiver_type,
            method_name,
            arguments,
            block,
            hint,
        )?
        else {
            let constr = match block {
                Some(block) => {
                    let mut constr = ctx.clone();
                    for child in crate::local_assignments::nodes(block.node).skip(1) {
                        constr = self.synthesize(&constr, child, None, false)?.1;
                    }
                    self.type_block_without_hint(&constr, &block)?;
                    constr
                }
                None => self.synthesize_children_skipping(ctx, node, receiver)?,
            };
            let any = self.base_of(|k| k.any);
            let note = self.unresolved_overloading(method_name, interface_type, entry);
            let decls = self.unresolved_decls(entry, method_name);
            let pair = self.add_call_keyed(
                node,
                CallKind::Error,
                false,
                None,
                method_name,
                receiver_type,
                any,
                &[(
                    "Ruby::UnresolvedOverloading",
                    node as *const Tree,
                    Some(note),
                )],
                decls,
                constr,
            );
            self.record_call_facts(node, &pair.1)?;
            return Ok(pair);
        };
        let facts = if !self.specializations.reads_call_facts() {
            None
        } else {
            let record = call_record(&call, method_name, receiver_type);
            Some(self.call_facts(&constr, &record, node, ctx.self_type())?)
        };
        if method_name == "[]=" || is_attribute_setter(method_name) {
            let called_by_name = method_name == "[]="
                && node
                    .loc
                    .as_ref()
                    .is_some_and(|loc| loc.get("dot").is_some());
            let last_arg = arguments.last().ok_or("a setter's value")?;
            let assigned = self.typing.borrow().type_of(last_arg);
            if let (Some(assigned), false) = (assigned, called_by_name) {
                call.return_type = self.assigned_value_type(&constr, last_arg, assigned)?;
            }
        }
        if call.kind == CallKind::Typed {
            let declared = call.return_type;
            self.record_vouched_arguments(ctx, arguments)?;
            let record = call_record(&call, method_name, receiver_type);
            let overridden =
                self.specialized_return(ctx, node, receiver, &record, block.is_some())?;
            if let Some(overridden) = overridden {
                call.return_type = overridden;
            }
            let folded = match block {
                Some(_) => None,
                None => self.literal_intrinsic_call(
                    &constr,
                    node,
                    receiver,
                    receiver_type,
                    arguments,
                    &call,
                    declared,
                )?,
            };
            let mut answered = overridden.is_some() || folded.is_some();
            if let Some(folded) = folded {
                call.return_type = folded;
            }
            if let Some(reflected) = self.reflection_intrinsic_call(
                &constr,
                receiver_type,
                arguments,
                &call,
                declared,
                block.is_some(),
            )? {
                answered = true;
                call.return_type = reflected;
            }
            let keyed = if block.is_none() {
                let decls = (call.kind, call.decl_names.clone());
                self.keyed_memo_read_type(&constr, node, Some((decls.0, &decls.1)))?
            } else {
                None
            };
            if let Some(keyed) = keyed {
                call.return_type = keyed;
            }
            let plain = block.is_none() && keyed.is_none();
            if plain {
                if let Some(stored) = self.keyed_memo_stored(&constr, arguments, &call)? {
                    answered = true;
                    call.return_type = stored;
                }
            }
            let remembered = if plain {
                let record = call_record(&call, method_name, receiver_type);
                self.remembered(&constr, node, &record)?
            } else {
                None
            };
            let remembered_memo = remembered.is_some();
            if let Some((ty, after)) = remembered {
                call.return_type = ty;
                if let Some(after) = after {
                    constr = after;
                }
            }
            if plain {
                if !remembered_memo {
                    call.return_type = if call.initializes {
                        let record = call_record(&call, method_name, receiver_type);
                        self.built(&constr, node, call.return_type, arguments, &record)?
                    } else {
                        let steep = &self.builder.factory.steep;
                        let state = crate::types::state_in(steep, call.return_type).is_some();
                        let record = call_record(&call, method_name, receiver_type);
                        if state
                            && !self
                                .class_states_of_call(&constr, &record, node)?
                                .is_empty()
                        {
                            call.return_type
                        } else {
                            self.settled(&constr, call.return_type)?
                        }
                    };
                }
                call.return_type = crate::types::untracked_elements(
                    &mut self.builder.factory.steep,
                    call.return_type,
                );
                call.return_type = self.state_read(
                    &constr,
                    call.return_type,
                    receiver_type,
                    method_name,
                    call.backing_ivar.clone().as_deref(),
                    arguments,
                )?;
                if let Some(given) = self.block_given(&constr, node)? {
                    call.return_type = given;
                }
                if matches!(call.kind, CallKind::Typed) {
                    call.return_type = self.yields_called(&constr, node, call.return_type)?;
                    call.return_type =
                        self.nested_handed_out_of_reader(&constr, node, &call, receiver_type)?;
                    call.return_type =
                        self.entered_contents_read(&constr, node, call.return_type)?;
                }
                call.return_type = self.aliases_reminted(
                    &constr,
                    node,
                    call.return_type,
                    receiver_type,
                    arguments,
                );
                let answer = self.followed(&constr, node)?.then_some(call.return_type);
                constr = self.handed_on(constr, arguments, answer)?;
                constr = self.aliases_spread_answer(constr, call.return_type, receiver_type);
            }
            if let Some(block) = &block {
                call.return_type = self.tap_answered(
                    &constr,
                    call.kind,
                    call.return_type,
                    block.node,
                    receiver_type,
                )?;
            }
            if let Some(built) = self.hash_built(&constr, node, &call)? {
                call.return_type = built;
            }
            let answered = answered
                || call.return_type != declared
                || self.fresh_returns(receiver_type, method_name);
            if answered && self.collection_value(call.return_type) {
                let mut typing = self.typing.borrow_mut();
                typing.add_vouched(node, call.return_type);
                typing.add_nominal(node, declared);
            }
            self.check_precondition_at_call_site(
                &constr,
                node,
                receiver,
                receiver_type,
                method_name,
                &call.decl_names,
            )?;
            constr = self.with_accumulated_finals(&constr, node)?;
            constr = self.subtract_written_attribute(
                &constr,
                receiver,
                receiver_type,
                method_name,
                arguments,
            )?;

            if receiver.is_none_or(|r| r.kind == "self") {
                if let Some(ivar) = &call.backing_ivar {
                    let declared = constr.env.declared_ivar(ivar);
                    let written = arguments
                        .last()
                        .and_then(|last| self.typing.borrow().type_of(last));
                    if declared.is_some_and(|d| self.is_kind(d, |k| k.union))
                        && method_name.ends_with('=')
                    {
                        if let Some(written) = written {
                            let env = constr
                                .env
                                .refine_types(&[], &[(ivar.clone(), written)], &[]);
                            constr = constr.with_env(env);
                        }
                    } else if declared.is_some_and(|d| self.is_kind(d, |k| k.union)) {
                        let current = constr.env.ivars.get(ivar).copied();
                        if let Some(current) = current {
                            if !self.builder.factory.steep.same(current, call.return_type) {
                                call.return_type = current;
                                self.typing.borrow_mut().add_typing(node, current);
                            }
                        }
                    }
                }
            }
            let (after, fact_narrowed) = self.call_postconditions(
                constr,
                node,
                receiver,
                method_name,
                arguments,
                &call.decl_names,
                &mut call.return_type,
            )?;
            constr = after;
            let pure_entry = constr.env.pure_call(node).cloned();
            if let Some(pure) = pure_entry {
                if let Some(ty) = pure.ty.filter(|_| !fact_narrowed) {
                    call.return_type = ty;
                    self.typing.borrow_mut().add_typing(node, ty);
                }
            } else if block.is_none() && self.pure_send(&call, receiver, arguments, ctx) {
                let reach = self.pure_reach(
                    call.kind == CallKind::Typed,
                    &call.decl_names,
                    receiver_type,
                    node,
                    receiver,
                );
                let narrowed = self.contract_narrowed_type(&constr, node, call.return_type)?;
                let mut env = constr.env.add_pure_call(
                    node,
                    call.return_type,
                    receiver_type,
                    Some(reach),
                    &mut self.builder.factory.steep,
                );
                if let Some(narrowed) = narrowed {
                    env = env.refine_types(&[], &[], &[(std::rc::Rc::new(node.clone()), narrowed)]);
                    call.return_type = narrowed;
                }
                constr = constr.with_env(env);
            } else if let Some(receiver) = receiver {
                let env = constr.env.invalidate_pure_node(receiver);
                constr = constr.with_env(env);
            }
            constr = self.narrow_attribute_write(
                &constr,
                receiver,
                receiver_type,
                method_name,
                arguments,
            )?;
            let send_node = matches!(node.kind, "send" | "csend");
            if let (Some(message), true) = (&call.deprecated, send_node) {
                let selector = node.loc.as_ref().and_then(|loc| loc.get("selector"));
                let note = crate::construction::Note {
                    actual: None,
                    detail: None,
                    header: Some(crate::diagnostics::deprecated_header(
                        node.kind,
                        message.as_deref(),
                    )),
                    range: Some(selector.map(|r| (r.begin, r.end))),
                };
                call.errors
                    .push(("Ruby::DeprecatedReference", node as *const Tree, Some(note)));
            }
        }
        let csend = node.kind == "csend"
            || (matches!(node.kind, "block" | "numblock" | "itblock")
                && node.node(0).is_some_and(|s| s.kind == "csend"));
        if csend && self.csend_receiver_may_be_nil(&constr, receiver)? {
            let nil = self.base_of(|k| k.nil);
            call.return_type = self.builder.factory.steep.union(&[call.return_type, nil]);
        }
        if method_name == "block_given?" && call.kind == CallKind::Typed {
            if let Some(narrowed) = self.block_given_narrowing(&constr, &call)? {
                call.return_type = narrowed;
            }
        }
        let errors = call.errors.clone();
        let pure = call.pure || known_pure(&call.decl_names);
        let key = (call.kind == CallKind::Typed)
            .then(|| method_key(&call.decl_names))
            .flatten();
        let pair = self.add_call_keyed(
            node,
            call.kind,
            pure,
            key,
            method_name,
            receiver_type,
            call.return_type,
            &errors,
            CallDecls {
                actual_method_type: call.actual_method_type,
                special: call.special,
                types: call.decl_types.clone(),
                locations: call.decl_locations.clone(),
                backing_ivar: call.backing_ivar.clone(),
                names: call.decl_names.clone(),
                initializes: call.initializes,
                attrs: call.attrs,
                leaves_nil_out: call.leaves_nil_out,
            },
            constr,
        );
        if let Some(mut facts) = facts {
            facts.self_type = pair.1.self_type();
            self.typing.borrow_mut().add_call_facts(node, facts);
        }
        Ok(pair)
    }

    /// `assigned_value_type`: what a setter call answers, the value it was
    /// given, as a literal where the operand is one.
    fn assigned_value_type(&mut self, ctx: &Context, node: &Tree, ty: TypeId) -> Res<TypeId> {
        let literal = self.literal_operand_type(ctx, Some(node), ty)?;
        let steep = &self.builder.factory.steep;
        let is_literal = |t: TypeId| steep.kind(t) == steep.k.literal;
        let literal_union = steep.kind(literal) == steep.k.union
            && steep.kids(literal).iter().all(|&t| is_literal(t));
        Ok(if is_literal(literal) || literal_union {
            literal
        } else {
            ty
        })
    }

    /// The write `x.attr = value` makes on an intersection receiver: the
    /// components whose `attr` reader cannot answer the value leave it.
    fn subtract_written_attribute(
        &mut self,
        ctx: &Context,
        receiver: Option<&Tree>,
        receiver_type: TypeId,
        method_name: &str,
        arguments: &[&Tree],
    ) -> Res<Context> {
        let Some(receiver) = receiver else {
            return Ok(ctx.clone());
        };
        if !is_attribute_setter(method_name) || !self.is_kind(receiver_type, |k| k.intersection) {
            return Ok(ctx.clone());
        }
        let Some(rhs_type) = arguments
            .last()
            .and_then(|last| self.typing.borrow().type_of(last))
        else {
            return Ok(ctx.clone());
        };
        let components = self.builder.factory.steep.kids(receiver_type).to_vec();
        let getter = &method_name[..method_name.len() - 1];
        let mut remaining = Vec::new();
        for &component in &components {
            if self.accepts_attribute_write(ctx, component, getter, rhs_type)? {
                remaining.push(component);
            }
        }
        if remaining.is_empty() || remaining.len() == components.len() {
            return Ok(ctx.clone());
        }
        let narrowed = self.builder.factory.steep.intersection(&remaining);
        let name = sym(receiver.children.first());
        let env = match (receiver.kind, name) {
            ("lvar", Some(name)) => ctx.env.refine_types(&[(name, narrowed)], &[], &[]),
            ("ivar", Some(name)) => ctx.env.refine_types(&[], &[(name, narrowed)], &[]),
            ("send", _) if ctx.env.pure_call(receiver).is_some() => {
                let read = std::rc::Rc::new(receiver.clone());
                ctx.env.refine_types(&[], &[], &[(read, narrowed)])
            }
            _ => return Ok(ctx.clone()),
        };
        Ok(ctx.with_env(env))
    }

    /// `accepts_attribute_write?`.
    fn accepts_attribute_write(
        &mut self,
        ctx: &Context,
        component: TypeId,
        getter: &str,
        rhs_type: TypeId,
    ) -> Res<bool> {
        let Some(shape) = self.calculate_interface(ctx, component, false)? else {
            return Ok(true);
        };
        let Some(entry) = self.builder.entry(&shape.methods, getter)? else {
            return Ok(true);
        };
        for overload in entry.overloads.iter() {
            let steep = &self.builder.factory.steep;
            let function = crate::logic::function_of(steep, overload.method_type);
            let returned = crate::logic::return_of(steep, function);
            if self.check_relation(ctx, rhs_type, returned)?.success() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `add_call` of a `super` call: what `type_method_call` answered,
    /// recorded at the node.
    pub(crate) fn record_super_call(
        &mut self,
        node: &Tree,
        method_name: &str,
        receiver_type: TypeId,
        call: Call,
        ctx: Context,
    ) -> Res<Pair> {
        let pure = call.pure || known_pure(&call.decl_names);
        let key = (call.kind == CallKind::Typed)
            .then(|| method_key(&call.decl_names))
            .flatten();
        let pair = self.add_call_keyed(
            node,
            call.kind,
            pure,
            key,
            method_name,
            receiver_type,
            call.return_type,
            &call.errors.clone(),
            CallDecls {
                actual_method_type: call.actual_method_type,
                special: call.special,
                types: call.decl_types.clone(),
                locations: call.decl_locations.clone(),
                backing_ivar: call.backing_ivar.clone(),
                names: call.decl_names.clone(),
                initializes: call.initializes,
                attrs: call.attrs,
                leaves_nil_out: call.leaves_nil_out,
            },
            ctx,
        );
        self.record_call_facts(node, &pair.1)?;
        Ok(pair)
    }

    /// `literal_intrinsic_call`: a call on literal operands answered by the
    /// Ruby method itself, where the answer fits the declared return type.
    #[allow(clippy::too_many_arguments)]
    fn literal_intrinsic_call(
        &mut self,
        ctx: &Context,
        node: &Tree,
        receiver: Option<&Tree>,
        receiver_type: TypeId,
        arguments: &[&Tree],
        call: &Call,
        declared: TypeId,
    ) -> Res<Option<TypeId>> {
        let accumulated = match receiver {
            Some(_) => self.accumulated_type(ctx, node)?,
            None => None,
        };
        let receiver_type = match accumulated {
            Some(accumulated) => accumulated,
            None => self.literal_operand_type(ctx, receiver, receiver_type)?,
        };
        let mut argument_types = Vec::new();
        for argument in arguments {
            let Some(ty) = self.typing.borrow().type_of(argument) else {
                return Ok(None);
            };
            argument_types.push(ty);
        }
        let argument_types: Vec<TypeId> = arguments
            .iter()
            .zip(argument_types)
            .map(|(argument, ty)| self.literal_operand_type(ctx, Some(argument), ty))
            .collect::<Res<_>>()?;
        let mut names: Vec<String> = Vec::new();
        for name in &call.decl_names {
            let normalized = if name.starts_with("::") {
                name.clone()
            } else {
                format!("::{name}")
            };
            if !names.contains(&normalized) {
                names.push(normalized);
            }
        }
        if names.len() != 1 {
            return Ok(None);
        }
        let _ = node;
        let folded = {
            let mut folder = self.folder.borrow_mut();
            crate::literal::fold(
                &mut self.builder.factory.steep,
                &mut *folder,
                self.registry,
                &names[0],
                receiver_type,
                &argument_types,
            )
        };
        let Some(folded) = folded else {
            return Ok(None);
        };
        let decided = self.builder.factory.steep.is_logic(declared)
            && self.is_kind(folded, |k| k.literal)
            && {
                let steep = &self.builder.factory.steep;
                matches!(steep.types.text(steep.atom(folded)), "b:true" | "b:false")
            };
        if decided || self.check_relation(ctx, folded, declared)?.success() {
            return Ok(Some(folded));
        }
        Ok(None)
    }

    /// `reflection_intrinsic_call`, for the keys `reflection::fold` knows.
    fn reflection_intrinsic_call(
        &mut self,
        ctx: &Context,
        receiver_type: TypeId,
        arguments: &[&Tree],
        call: &Call,
        declared: TypeId,
        block: bool,
    ) -> Res<Option<TypeId>> {
        let key = method_key(&call.decl_names);
        if block && key.as_deref() != Some("::Class.new") {
            return Ok(None);
        }
        let mut argument_types = Vec::new();
        for argument in arguments {
            let Some(ty) = self.typing.borrow().type_of(argument) else {
                return Ok(None);
            };
            let operand = self.literal_operand_type(ctx, Some(argument), ty)?;
            argument_types.push(self.reflection_receiver_of(ctx, key.as_deref(), operand));
        }
        let Some(key) = key else {
            return Ok(None);
        };
        let receiver = self.reflection_receiver_of(ctx, Some(&key), receiver_type);
        let open =
            crate::reflection::open(&mut self.builder.factory, self.registry, &key, receiver);
        let folded = if !open {
            None
        } else if key == "::Module#const_get" {
            self.const_get(receiver, &argument_types)?
        } else {
            crate::reflection::fold(
                &mut self.builder.factory,
                self.descendants,
                self.registry,
                &key,
                receiver,
                &argument_types,
            )
        };
        let folded = match folded {
            None if !block => self.string_eval(ctx, &key, receiver_type, &argument_types)?,
            folded => folded,
        };
        let Some(folded) = folded else {
            return Ok(None);
        };
        let declared = {
            let steep = &self.builder.factory.steep;
            crate::types::state_in(steep, declared).map_or(declared, |state| steep.kids(state)[0])
        };
        let bound = if self.is_kind(declared, |k| k.anonymous_class) {
            let name = self.atom_text(declared).to_string();
            let k = self.builder.factory.steep.k.singleton;
            self.builder.factory.steep.intern(k, &name, &[])
        } else {
            declared
        };
        Ok(self
            .check_relation(ctx, folded, bound)?
            .success()
            .then_some(folded))
    }

    /// `HashMutation.built`: a hash `Hash.new` builds, held by a local or an
    /// ivar nothing else names, holds nothing yet, beside the ivars its
    /// `initialize` left.
    fn hash_built(&mut self, ctx: &Context, node: &Tree, call: &Call) -> Res<Option<TypeId>> {
        let send = if node.kind == "block" {
            node.node(0)
        } else {
            Some(node)
        };
        let Some(send) = send else { return Ok(None) };
        if send.kind != "send"
            || sym(send.children.get(1)).as_deref() != Some("new")
            || call.kind != CallKind::Typed
            || !call.initializes
        {
            return Ok(None);
        }
        let receiver_type = match send.node(0) {
            Some(receiver) => self.typing.borrow().type_of(receiver),
            None => Some(ctx.self_type()),
        };
        let is_hash = receiver_type
            .is_some_and(|t| self.is_kind(t, |k| k.singleton) && self.atom_text(t) == "::Hash");
        if !is_hash || !self.held_value(ctx, node)? || !self.hash_initializers_keep_entries(ctx)? {
            return Ok(None);
        }
        let steep = &self.builder.factory.steep;
        let state = crate::types::state_in(steep, call.return_type);
        if state.is_some_and(|state| state != call.return_type) {
            return Ok(None);
        }
        let instance = state.map_or(call.return_type, |state| steep.kids(state)[0]);
        if steep.kind(instance) != steep.k.name_instance {
            return Ok(None);
        }
        let ivars = state
            .map(|state| crate::types::state_ivars(steep, state))
            .unwrap_or_default();
        let k = self.builder.factory.steep.k;
        let empty = self.builder.factory.steep.intern(k.record, "", &[]);
        Ok(Some(crate::types::object_state(
            &mut self.builder.factory.steep,
            instance,
            Some(empty),
            ivars,
        )))
    }

    /// No `initialize` the project writes for `Hash` hands `self` out or
    /// calls a method of its own that writes entries (`writes_entries?`).
    fn hash_initializers_keep_entries(&mut self, ctx: &Context) -> Res<bool> {
        let bodies: Vec<_> = self.bindings.borrow().initializers_for("::Hash").to_vec();
        let any = self.base_of(|k| k.any);
        let k = self.builder.factory.steep.k.name_instance;
        let hash = self.builder.factory.steep.intern(k, "::Hash", &[any, any]);
        for body in bodies {
            let Some(body) = body else { continue };
            if body.exposes_self {
                return Ok(false);
            }
            for name in &body.self_sends {
                let keys = self.method_keys(ctx, hash, name.as_str(), true)?;
                if keys.iter().any(|key| {
                    key.starts_with("::Hash#")
                        && !crate::object_states::READS.contains(&key.as_str())
                }) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// `KeyedMemo.stored`: `Hash#store` answers the value it stores.
    fn keyed_memo_stored(
        &mut self,
        ctx: &Context,
        arguments: &[&Tree],
        call: &Call,
    ) -> Res<Option<TypeId>> {
        if call.kind != CallKind::Typed || arguments.len() != 2 {
            return Ok(None);
        }
        let Some(value) = self.typing.borrow().type_of(arguments[1]) else {
            return Ok(None);
        };
        let mut names: Vec<&str> = call.decl_names.iter().map(String::as_str).collect();
        names.dedup();
        if names != ["::Hash#store"] {
            return Ok(None);
        }
        Ok(self
            .check_relation(ctx, value, call.return_type)?
            .success()
            .then_some(value))
    }

    /// `StringEvalIntrinsics.fold`: `class_eval` of a source the call site
    /// fixes, or of a union of such sources, answers the last statement of
    /// each.
    fn string_eval(
        &mut self,
        ctx: &Context,
        key: &str,
        receiver_type: TypeId,
        argument_types: &[TypeId],
    ) -> Res<Option<TypeId>> {
        if !matches!(key, "::Module#module_eval" | "::Module#class_eval") {
            return Ok(None);
        }
        let receiver = if self.is_kind(receiver_type, |k| k.self_type) {
            ctx.self_type()
        } else {
            receiver_type
        };
        let Some(&text) = argument_types.first() else {
            return Ok(None);
        };
        if !self.is_kind(receiver, |k| k.singleton) {
            return Ok(None);
        }
        let name = self.atom_text(receiver).to_string();
        let steep = &self.builder.factory.steep;
        let texts = if steep.kind(text) == steep.k.union {
            steep.kids(text).to_vec()
        } else {
            vec![text]
        };
        let mut types = Vec::new();
        for text in texts {
            let steep = &self.builder.factory.steep;
            let source = (steep.kind(text) == steep.k.literal)
                .then(|| steep.types.text(steep.atom(text)).strip_prefix("s:"))
                .flatten()
                .map(crate::literal::unescape);
            let Some(source) = source else {
                return Ok(None);
            };
            let Some(ty) = self.last_statement_type(&name, &source)? else {
                return Ok(None);
            };
            types.push(ty);
        }
        Ok(Some(self.builder.factory.steep.union(&types)))
    }

    /// `StringEvalIntrinsics.last_statement_type`: `text` checked as the body
    /// of `class #{name}` (or `module`), in a typing of its own.
    fn last_statement_type(&mut self, name: &str, text: &[u8]) -> Res<Option<TypeId>> {
        let keyword = if self.builder.factory.is_module_name(name) {
            "module"
        } else {
            "class"
        };
        let mut code = format!("{keyword} {name}\n").into_bytes();
        code.extend_from_slice(text);
        code.extend_from_slice(b"\nend");
        let Ok(parsed) = crate::source::parse(&code, "", &mut self.builder.factory) else {
            return Ok(None);
        };
        let Some(tree) = parsed.node else {
            return Ok(None);
        };
        let mut nodes = Vec::new();
        crate::constructor_bindings::helpers::each_node(&tree, &mut |node| nodes.push(node));
        let annotations = parsed
            .mapping
            .iter()
            .filter_map(|(index, located)| {
                let list = located.iter().map(|l| l.annotation.clone()).collect();
                index.map(|i| (nodes[i] as *const Tree, list))
            })
            .collect();
        let file = crate::construction::FileSource::new(&tree, annotations, &code);
        let typing = RefCell::new(crate::construction::Typing::default());
        let root = self.root_context();
        let mut reopening = Construction {
            builder: &mut *self.builder,
            resolver: self.resolver,
            folder: self.folder,
            registry: self.registry,
            bindings: self.bindings,
            descendants: self.descendants,
            postconditions: self.postconditions,
            specializations: self.specializations,
            contracts: self.contracts,
            registries: self.registries,
            callbacks: self.callbacks,
            source: &file,
            typing: &typing,
            underscore_casts: self.underscore_casts,
        };
        reopening.synthesize(&root, &tree, None, false)?;
        let last = match tree.children.last() {
            Some(Child::Node(body)) if body.kind == "begin" => match body.children.last() {
                Some(Child::Node(last)) => last,
                _ => return Ok(None),
            },
            Some(Child::Node(body)) => body,
            _ => return Ok(Some(reopening.nil())),
        };
        let Some(ty) = typing.borrow().type_of(last) else {
            return Ok(None);
        };
        reopening
            .literal_operand_type(&root, Some(last), ty)
            .map(Some)
    }

    /// `Typing#root_context` of a file checked with nothing entering it:
    /// the toplevel `Object`.
    fn root_context(&mut self) -> Context {
        let object = self.instance("::Object");
        let k = self.builder.factory.steep.k.singleton;
        let module_type = self.builder.factory.steep.intern(k, "::Object", &[]);
        Context {
            env: Default::default(),
            self_type: object,
            instance_type: Some(object),
            module_type: Some(module_type),
            method: None,
            type_variables: Vec::new(),
            constant_context: Vec::new(),
            nesting: None,
            class_name: Some(Rc::from("::Object")),
            instance_definition: Some((Rc::from("::Object"), false)),
            annotated_methods: Rc::from(Vec::new()),
            block_body_type: None,
            reopened_modules: Default::default(),
            break_context: None,
            module_definition: None,
            implement_name: None,
            defined: Default::default(),
        }
    }

    /// `literal_operand_type`, for the operands the rungs ported so far
    /// write.
    pub(crate) fn literal_operand_type(
        &mut self,
        ctx: &Context,
        node: Option<&Tree>,
        inferred: TypeId,
    ) -> Res<TypeId> {
        let self_type = ctx.self_type();
        let inferred =
            if self.is_kind(inferred, |k| k.self_type) && self.is_kind(self_type, |k| k.literal) {
                self_type
            } else {
                inferred
            };
        if self.is_kind(inferred, |k| k.literal) || self.is_kind(inferred, |k| k.regexp_literal) {
            return Ok(inferred);
        }
        let built_here_only = |this: &mut Self| {
            if this.is_kind(inferred, |k| k.tuple) {
                this.base_of(|k| k.any)
            } else {
                inferred
            }
        };
        let Some(node) = node else {
            return Ok(built_here_only(self));
        };
        if node.kind == "lvar" {
            if let Some(accumulated) = self.accumulated_type(ctx, node)? {
                return Ok(accumulated);
            }
        }
        if node.kind == "array" {
            return match self.written_array(ctx, node)? {
                Some(tuple) => Ok(tuple),
                None => Ok(built_here_only(self)),
            };
        }
        if matches!(node.kind, "send" | "block")
            && self.collection_value(inferred)
            && self.typing.borrow().vouched_of(node) == Some(inferred)
        {
            return Ok(inferred);
        }
        if self.is_kind(inferred, |k| k.tuple) && self.entered_with(ctx, node) {
            return Ok(inferred);
        }
        if node.kind == "begin" && node.children.len() == 1 {
            if let Some(child) = node.node(0) {
                let nested = self.literal_operand_type(ctx, Some(child), inferred)?;
                if self.collection_value(nested) || self.is_kind(nested, |k| k.regexp_literal) {
                    return Ok(nested);
                }
                if self.is_kind(nested, |k| k.literal) {
                    return Ok(nested);
                }
            }
            return Ok(built_here_only(self));
        }
        if matches!(node.kind, "irange" | "erange") {
            return Ok(self
                .literal_range(node)
                .unwrap_or_else(|| built_here_only(self)));
        }
        if node.kind == "regexp" {
            let parts: Vec<&Tree> = crate::local_assignments::nodes(node).collect();
            let regexp = match parts.split_last() {
                Some((flags, parts)) => self.literal_regexp(flags, parts),
                None => None,
            };
            return Ok(regexp.unwrap_or_else(|| built_here_only(self)));
        }
        if node.kind == "const" {
            if let Some(recovered) = self.written_constant(ctx, node)? {
                let written_out = self.collection_value(recovered)
                    || self.is_kind(recovered, |k| k.regexp_literal)
                    || self.is_kind(recovered, |k| k.literal);
                if written_out && self.check_relation(ctx, recovered, inferred)?.success() {
                    return Ok(recovered);
                }
            }
            return Ok(built_here_only(self));
        }
        let defined = match node.kind {
            "def" => sym(node.children.first()),
            "defs" => sym(node.children.get(1)),
            _ => None,
        };
        let written = defined
            .map(|name| format!("y:{}", crate::literal::escape(name.as_bytes())))
            .or_else(|| crate::literal::written_literal(node));
        Ok(match written {
            Some(atom) => {
                let k = self.builder.factory.steep.k.literal;
                self.builder.factory.steep.intern(k, &atom, &[])
            }
            None => built_here_only(self),
        })
    }

    /// `collection_value?`: a tuple or a finite set.
    pub(crate) fn collection_value(&self, ty: TypeId) -> bool {
        self.is_kind(ty, |k| k.tuple) || self.is_kind(ty, |k| k.finite_set)
    }

    /// The tuple an array written out in the source holds, read off its
    /// nodes, or `None` where an element is not a value the fold reads.
    fn written_array(&mut self, ctx: &Context, node: &Tree) -> Res<Option<TypeId>> {
        let any = self.base_of(|k| k.any);
        let mut elements = Vec::new();
        for child in crate::local_assignments::nodes(node) {
            if child.kind == "splat" {
                let splatted = self.literal_operand_type(ctx, child.node(0), any)?;
                if !self.is_kind(splatted, |k| k.tuple) {
                    return Ok(None);
                }
                elements.extend(self.builder.factory.steep.kids(splatted).to_vec());
                continue;
            }
            self.typing.borrow().representable(child)?;
            let element = if child.kind == "self" {
                self.self_kind()
            } else {
                let inferred = self.typing.borrow().type_of(child).unwrap_or(any);
                self.literal_operand_type(ctx, Some(child), inferred)?
            };
            let steep = &self.builder.factory.steep;
            let literal_union = steep.kind(element) == steep.k.union
                && steep
                    .kids(element)
                    .iter()
                    .all(|&t| steep.kind(t) == steep.k.literal);
            let kept = [
                steep.k.self_type,
                steep.k.object_state,
                steep.k.literal,
                steep.k.regexp_literal,
                steep.k.tuple,
                steep.k.nil,
            ]
            .contains(&steep.kind(element))
                || (child.kind == "const" && steep.kind(element) == steep.k.singleton)
                || literal_union;
            if !kept {
                return Ok(None);
            }
            elements.push(element);
        }
        let steep = &mut self.builder.factory.steep;
        Ok(Some(steep.intern(steep.k.tuple, "", &elements)))
    }

    /// The value of a constant written once in this file and only read
    /// afterwards, where the read resolved to that very constant.
    fn written_constant(&mut self, ctx: &Context, node: &Tree) -> Res<Option<TypeId>> {
        let project_written;
        let (initializer, written_as): (&Tree, &str) =
            match self.source.constants.get(&(node as *const Tree)) {
                Some((initializer, written_as)) => (initializer, written_as),
                None => {
                    let Some(name) = sym(node.children.get(1)) else {
                        return Ok(None);
                    };
                    let bindings = self.bindings.borrow();
                    let Some((value, qualified)) =
                        bindings.constant_literal(&crate::constructor_bindings::Sym::new(&name))
                    else {
                        return Ok(None);
                    };
                    project_written = (value.clone(), qualified.to_string());
                    (&project_written.0, &project_written.1)
                }
            };
        let resolved = self.typing.borrow().reference(node);
        if resolved.as_deref() != Some(written_as) {
            return Ok(None);
        }
        self.typing.borrow().representable(initializer)?;
        let built = self.typing.borrow().type_of(initializer);
        if let Some(built) = built.filter(|&b| self.collection_value(b)) {
            return Ok(Some(built));
        }
        let any = self.base_of(|k| k.any);
        Ok(Some(self.literal_operand_type(
            ctx,
            Some(initializer),
            any,
        )?))
    }

    /// `pure_send?`.
    fn pure_send(
        &self,
        call: &Call,
        receiver: Option<&Tree>,
        arguments: &[&Tree],
        ctx: &Context,
    ) -> bool {
        if !(call.pure || known_pure(&call.decl_names))
            || crate::aliases::labeled(&self.builder.factory.steep, call.return_type)
        {
            return false;
        }
        pure_arguments(receiver, arguments, ctx)
    }

    /// `narrow_attribute_write`: after `x.attr = value`, a read of `x.attr`
    /// is known to give the value. Any name ending in `=` but `==` and `[]=`
    /// counts, `!=` included.
    #[allow(clippy::too_many_arguments)]
    fn narrow_attribute_write(
        &mut self,
        ctx: &Context,
        receiver: Option<&Tree>,
        receiver_type: TypeId,
        method_name: &str,
        arguments: &[&Tree],
    ) -> Res<Context> {
        let Some(receiver) = receiver else {
            return Ok(ctx.clone());
        };
        let Some(attr) = method_name.strip_suffix('=') else {
            return Ok(ctx.clone());
        };
        if method_name == "==" || method_name == "[]=" || attr.is_empty() || receiver.kind == "self"
        {
            return Ok(ctx.clone());
        }
        if self.is_kind(receiver_type, |k| k.intersection) {
            return Ok(ctx.clone());
        }
        let narrowable = match receiver.kind {
            "lvar" | "ivar" | "self" => true,
            "send" => ctx.env.pure_call(receiver).is_some(),
            _ => false,
        };
        if !narrowable {
            return Ok(ctx.clone());
        }
        let Some(last) = arguments.last() else {
            return Ok(ctx.clone());
        };
        let Some(rhs_type) = self.typing.borrow().type_of(last) else {
            return Ok(ctx.clone());
        };
        Ok(self
            .cache_attribute_read(ctx, receiver, attr, rhs_type, false)?
            .unwrap_or_else(|| ctx.clone()))
    }

    /// `cache_attribute_read`: `receiver.attr` typed aside, and where it is a
    /// clean pure read, recorded as a pure call known to give `ty`.
    fn cache_attribute_read(
        &mut self,
        ctx: &Context,
        receiver: &Tree,
        attr: &str,
        ty: TypeId,
        fits_reader: bool,
    ) -> Res<Option<Context>> {
        let read = Tree {
            kind: "send",
            children: vec![
                Child::Node(receiver.clone()),
                Child::Sym(attr.as_bytes().to_vec()),
            ],
            loc: None,
        };
        self.typing.borrow_mut().new_child();
        let result = self.synthesize(ctx, &read, None, false);
        let layer = self.typing.borrow_mut().take_child();
        if result.is_err() {
            return Ok(None);
        }
        let Some(call) = crate::construction::Typing::layer_call(&layer, &read).cloned() else {
            return Ok(None);
        };
        let clean = call.kind == CallKind::Typed
            && crate::construction::Typing::layer_errors(&layer) == 0
            && call.pure
            && pure_arguments(Some(receiver), &[], ctx);
        if !clean {
            return Ok(None);
        }
        if fits_reader {
            let [declared] = call.decls.as_slice() else {
                return Ok(None);
            };
            let declared = self.builder.return_type(*declared);
            if !self.check_relation(ctx, ty, declared)?.success() {
                return Ok(None);
            }
        }
        let reach = self.pure_reach(
            true,
            &call.decl_names,
            call.receiver_type,
            &read,
            Some(receiver),
        );
        let env = ctx.env.add_pure_call_typed(
            &read,
            call.return_type,
            call.receiver_type,
            ty,
            Some(reach),
            &mut self.builder.factory.steep,
        );
        Ok(Some(ctx.with_env(env)))
    }

    /// `cache_attribute_read(fits_reader: true)`: only where the value fits
    /// what the reader declares.
    pub(crate) fn cache_attribute_read_fitting(
        &mut self,
        ctx: &Context,
        receiver: &Tree,
        attr: &str,
        ty: TypeId,
    ) -> Res<Option<Context>> {
        self.cache_attribute_read(ctx, receiver, attr, ty, true)
    }

    /// `type_method_call`: the first overload that types the call, or the
    /// only one that fails on something other than arity.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn type_method_call(
        &mut self,
        ctx: &Context,
        node: &Tree,
        entry: &Entry,
        receiver_type: TypeId,
        method_name: &str,
        arguments: &[&Tree],
        block: Option<BlockCall<'_>>,
        hint: Option<TypeId>,
    ) -> Res<Option<(Call, Context)>> {
        let mut fails = Vec::new();
        let mut deferred = None;
        for overload in entry.overloads.iter() {
            self.typing.borrow_mut().new_child();
            let special = match block {
                Some(block) => {
                    self.try_special_lambda(ctx, node, overload, method_name, &block, hint)
                }
                None => self.try_special_method(ctx, node, overload, method_name, arguments),
            };
            let result = match special {
                Ok(Some(special)) => Ok(special),
                Ok(None) => self.try_method_type(
                    ctx,
                    node,
                    overload,
                    receiver_type,
                    method_name,
                    arguments,
                    block,
                    hint,
                ),
                Err(error) => Err(error),
            };
            let layer = self.typing.borrow_mut().take_child();
            let (call, constr) = result?;
            if call.kind == CallKind::Typed {
                if self.untyped_arg_matched_value_param(node, overload, arguments, &layer) {
                    if deferred.is_none() {
                        deferred = Some((call, constr, layer));
                    }
                } else {
                    self.typing.borrow_mut().merge(layer);
                    let ctx = ctx.with_env_of(&constr);
                    return Ok(Some((call, ctx)));
                }
            } else {
                fails.push((call, constr, layer));
            }
        }
        if let Some((call, constr, layer)) = deferred {
            self.typing.borrow_mut().merge(layer);
            return Ok(Some((call, ctx.with_env_of(&constr))));
        }
        const ARITY: &[&str] = &[
            "Ruby::UnexpectedBlockGiven",
            "Ruby::RequiredBlockMissing",
            "Ruby::UnexpectedPositionalArgument",
            "Ruby::InsufficientPositionalArguments",
            "Ruby::UnexpectedKeywordArgument",
            "Ruby::InsufficientKeywordArguments",
        ];
        let non_arity: Vec<usize> = fails
            .iter()
            .enumerate()
            .filter(|(_, (call, _, _))| {
                !(call.kind == CallKind::Error
                    && call
                        .errors
                        .iter()
                        .any(|(class, _, _)| ARITY.contains(class)))
            })
            .map(|(i, _)| i)
            .collect();
        if !non_arity.is_empty() {
            let mut kept = Vec::new();
            for (i, fail) in fails.into_iter().enumerate() {
                if non_arity.contains(&i) {
                    kept.push(fail);
                }
            }
            fails = kept;
        }
        if fails.len() == 1 {
            let (call, constr, layer) = fails.pop().unwrap();
            self.typing.borrow_mut().merge(layer);
            return Ok(Some((call, ctx.with_env_of(&constr))));
        }
        Ok(None)
    }

    /// `untyped_arg_matched_value_param?`: the overload matched only because
    /// an `untyped` argument fits a parameter keyed on a value.
    fn untyped_arg_matched_value_param(
        &self,
        node: &Tree,
        overload: &Overload,
        arguments: &[&Tree],
        layer: &crate::construction::Layer,
    ) -> bool {
        let steep = &self.builder.factory.steep;
        let method_type = steep.read_method_type(overload.method_type);
        let Some(params) = &method_type.function.params else {
            return false;
        };
        let keyed = |ty: TypeId| value_keyed(steep, ty);
        if !params.positionals.iter().any(|&(_, t)| keyed(t)) {
            return false;
        }
        let _ = node;
        let positional = positional_args(arguments, params);
        let mut index = 0;
        for arg in positional {
            if arg.kind == "splat" {
                return false;
            }
            let Some(&(pos, ty)) = params.positionals.get(index) else {
                break;
            };
            if pos != Pos::Rest {
                index += 1;
            }
            if keyed(ty) {
                let ty = layer
                    .type_of(arg)
                    .or_else(|| self.typing.borrow().type_of(arg));
                if ty.is_some_and(|t| steep.kind(t) == steep.k.any) {
                    return true;
                }
            }
        }
        false
    }

    /// `method.overloads.flat_map { method_decls(method_name) }.to_set`: the
    /// decls of every overload, for a call none of them typed.
    fn unresolved_decls(&mut self, entry: &Entry, method_name: &str) -> CallDecls {
        let mut seen: Vec<(String, &MethodDef)> = Vec::new();
        let mut decls = CallDecls::default();
        for overload in entry.overloads.iter() {
            for (def, name) in overload.defs.iter().zip(decl_names(overload, method_name)) {
                if seen.iter().any(|(n, d)| *n == name && *d == def) {
                    continue;
                }
                decls
                    .types
                    .push(self.builder.factory.method_type(def.rbs_type));
                decls.locations.push(def.location.clone());
                decls.names.push(name.clone());
                seen.push((name, def));
            }
        }
        decls
    }

    /// `factory.method_type` of each method decl of `overload`, as the
    /// `LogicTypeInterpreter` reads `call.method_decls`.
    fn decl_types(&mut self, overload: &Overload) -> Vec<TypeId> {
        overload
            .defs
            .iter()
            .map(|def| self.builder.factory.method_type(def.rbs_type))
            .collect()
    }

    /// `overload`'s method type, returning `ty`.
    fn returning(&mut self, overload: &Overload, ty: TypeId) -> TypeId {
        let steep = &mut self.builder.factory.steep;
        let mut method_type = steep.read_method_type(overload.method_type);
        method_type.function.return_type = ty;
        steep.write_method_type(&method_type)
    }

    /// `try_special_method`'s `lambda`: the block is the `Proc` it returns.
    fn try_special_lambda(
        &mut self,
        ctx: &Context,
        node: &Tree,
        overload: &Overload,
        method_name: &str,
        block: &BlockCall<'_>,
        hint: Option<TypeId>,
    ) -> Res<Option<(Call, Context)>> {
        let names = decl_names(overload, method_name);
        if !names
            .iter()
            .any(|n| n == "::Kernel#lambda" || n == "::Kernel.lambda")
        {
            return Ok(None);
        }
        let _ = node;
        let (ty, constr) = self.type_lambda(ctx, block, hint)?;
        let actual_method_type = self.returning(overload, ty);
        let pure = overload
            .defs
            .iter()
            .all(|def| !def.annotations.iter().any(|a| &**a == "impure"));
        Ok(Some((
            Call {
                kind: CallKind::Typed,
                return_type: ty,
                pure,
                decl_names: names,
                decl_types: self.decl_types(overload),
                decl_locations: decl_locations(overload),
                deprecated: None,
                backing_ivar: backing_ivar(overload),
                initializes: initializes(overload),
                attrs: attrs(overload),
                leaves_nil_out: leaves_nil_out(overload),
                actual_method_type: Some(actual_method_type),
                special: true,
                errors: Vec::new(),
            },
            constr,
        )))
    }

    /// `try_special_method`: `Array#compact` and `Hash#compact` called with
    /// no argument return their element type without `nil`.
    fn try_special_method(
        &mut self,
        ctx: &Context,
        node: &Tree,
        overload: &Overload,
        method_name: &str,
        arguments: &[&Tree],
    ) -> Res<Option<(Call, Context)>> {
        if !arguments.is_empty() {
            return Ok(None);
        }
        let names = decl_names(overload, method_name);
        let array = names
            .iter()
            .any(|n| n == "::Array#compact" || n == "::Enumerable#compact");
        let hash = !array && names.iter().any(|n| n == "::Hash#compact");
        if !array && !hash {
            return Ok(None);
        }
        let method_type = self
            .builder
            .factory
            .steep
            .read_method_type(overload.method_type);
        let return_type = method_type.function.return_type;
        let class = if array { "::Array" } else { "::Hash" };
        let steep = &self.builder.factory.steep;
        if steep.kind(return_type) != steep.k.name_instance
            || steep.types.text(steep.atom(return_type)) != class
        {
            return Ok(None);
        }
        let mut args = steep.kids(return_type).to_vec();
        let last = args.len() - 1;
        let unwrapped = match self.builder.factory.unwrap_optional(args[last])? {
            Some(t) => t,
            None => self.base_of(|k| k.bot),
        };
        args[last] = unwrapped;
        let k = self.builder.factory.steep.k.name_instance;
        let ty = self.builder.factory.steep.intern(k, class, &args);
        self.typing.borrow_mut().add_typing(node, ty);
        let actual_method_type = self.returning(overload, ty);
        let pure = overload
            .defs
            .iter()
            .all(|def| !def.annotations.iter().any(|a| &**a == "impure"));
        let deprecated = overload
            .defs
            .iter()
            .find_map(|def| crate::diagnostics::deprecated(def.annotations.iter().map(|a| &**a)));
        Ok(Some((
            Call {
                kind: CallKind::Typed,
                return_type: ty,
                pure,
                decl_names: names,
                decl_types: self.decl_types(overload),
                decl_locations: decl_locations(overload),
                deprecated,
                backing_ivar: backing_ivar(overload),
                initializes: initializes(overload),
                attrs: attrs(overload),
                leaves_nil_out: leaves_nil_out(overload),
                actual_method_type: Some(actual_method_type),
                special: true,
                errors: Vec::new(),
            },
            ctx.clone(),
        )))
    }

    /// `try_method_type`, for a call with no block and no type
    /// application.
    #[allow(clippy::too_many_arguments)]
    fn try_method_type(
        &mut self,
        ctx: &Context,
        node: &Tree,
        overload: &Overload,
        receiver_type: TypeId,
        method_name: &str,
        arguments: &[&Tree],
        block: Option<BlockCall<'_>>,
        hint: Option<TypeId>,
    ) -> Res<(Call, Context)> {
        let applied = self
            .typing
            .borrow()
            .type_applications
            .get(&(node as *const Tree))
            .filter(|application| application.types.is_some())
            .cloned();
        let method_type = self
            .builder
            .factory
            .steep
            .read_method_type(overload.method_type);
        let (type_params, mut method_type) = match applied {
            Some(application) => (
                Vec::new(),
                self.apply_type_arguments(ctx, node, &method_type, &application)?,
            ),
            None => {
                let steep = &mut self.builder.factory.steep;
                let (type_params, instantiation) = steep.rename(&method_type.type_params);
                let method_type = steep.instantiate(&method_type, &instantiation);
                (type_params, method_type)
            }
        };
        let type_param_names: Vec<Symbol> = type_params.iter().map(|p| p.name).collect();

        let mut inner = ctx.clone();
        let mut variables: Vec<(Symbol, Option<TypeId>)> = ctx
            .type_variables
            .iter()
            .copied()
            .filter(|(n, _)| !type_param_names.contains(n))
            .collect();
        variables.extend(type_params.iter().map(|p| (p.name, p.upper_bound)));
        inner.type_variables = variables;

        let variance = Variance::from_method_type(&self.builder.factory.steep, &method_type);
        let constraints = Rc::new(RefCell::new(Constraints::new(&type_param_names)));
        let mut upper_bounds = Vec::new();
        for param in &type_params {
            if let Some(ub) = param.upper_bound {
                self.builder
                    .add_bound(&constraints, param.name, None, Some(ub), true)?;
                upper_bounds.push((param.name, Some(ub)));
            }
        }
        self.builder.push_bounds(0, upper_bounds);
        let result = self.try_method_type_body(
            &inner,
            node,
            overload,
            &mut method_type,
            &type_param_names,
            &variance,
            &constraints,
            method_name,
            arguments,
            receiver_type,
            block,
            hint,
        );
        self.builder.pop_bounds(0);
        let (call, mut constr) = result?;
        constr.type_variables = ctx.type_variables.clone();
        Ok((call, constr))
    }

    #[allow(clippy::too_many_arguments)]
    fn try_method_type_body(
        &mut self,
        ctx: &Context,
        node: &Tree,
        overload: &Overload,
        method_type: &mut MethodType,
        type_param_names: &[Symbol],
        variance: &Variance,
        constraints: &Rc<RefCell<Constraints>>,
        method_name: &str,
        arguments: &[&Tree],
        receiver_type: TypeId,
        block: Option<BlockCall<'_>>,
        hint: Option<TypeId>,
    ) -> Res<(Call, Context)> {
        let mut errors: Vec<crate::construction::Pending> = Vec::new();
        let mut constr = match method_type.function.params.clone() {
            Some(params) => self.type_check_send_args(
                ctx,
                node,
                Some(method_name),
                &params,
                arguments,
                constraints,
                &mut errors,
            )?,
            None => self.type_check_untyped_args(ctx, arguments)?,
        };
        let mut return_type = None;
        if let Some(block) = block {
            let (returned, after) = self.type_given_block(
                &constr,
                node,
                &block,
                method_type,
                type_param_names,
                variance,
                constraints,
                receiver_type,
                overload,
                method_name,
                hint,
                &mut errors,
            )?;
            constr = after;
            return_type = Some(returned);
        } else if method_type.function.params.is_some() {
            let (next, returned) = self.check_block_pass(
                &constr,
                node,
                overload,
                method_type,
                type_param_names,
                variance,
                constraints,
                method_name,
                arguments,
                receiver_type,
                &mut errors,
            )?;
            constr = next;
            return_type = Some(returned);
        }
        let decl_names = decl_names(overload, method_name);
        let pure = overload
            .defs
            .iter()
            .all(|def| !def.annotations.iter().any(|a| &**a == "impure"));
        let deprecated = overload
            .defs
            .iter()
            .find_map(|def| crate::diagnostics::deprecated(def.annotations.iter().map(|a| &**a)));
        let backing_ivar = backing_ivar(overload);
        let actual_method_type = Some(self.builder.factory.steep.write_method_type(method_type));
        let call = Call {
            actual_method_type,
            special: false,
            backing_ivar,
            initializes: initializes(overload),
            attrs: attrs(overload),
            leaves_nil_out: leaves_nil_out(overload),
            kind: if errors.is_empty() {
                CallKind::Typed
            } else {
                CallKind::Error
            },
            return_type: return_type.unwrap_or(method_type.function.return_type),
            pure,
            decl_names,
            decl_types: self.decl_types(overload),
            decl_locations: decl_locations(overload),
            deprecated,
            errors,
        };
        Ok((call, constr))
    }

    /// `apply_solution` over the method type's free variables.
    pub(crate) fn apply_solution(
        &mut self,
        ctx: &Context,
        errors: &mut Vec<crate::construction::Pending>,
        node: &Tree,
        method_type: &MethodType,
        constraints: &Rc<RefCell<Constraints>>,
        variance: &Variance,
    ) -> Res<(MethodType, bool)> {
        let steep = &mut self.builder.factory.steep;
        let id = steep.write_method_type(method_type);
        let mut variables = Vec::new();
        free_var_names(steep, id, &mut variables);
        let (method_type, s) = self.solve(
            ctx,
            errors,
            node,
            method_type,
            constraints,
            variance,
            &variables,
        )?;
        Ok((method_type, s.is_some()))
    }

    /// `apply_solution` over `variables`: the method type with the solution
    /// applied, and the solution, or the method type as it was and an
    /// `UnsatisfiableConstraint`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn solve(
        &mut self,
        ctx: &Context,
        errors: &mut Vec<crate::construction::Pending>,
        node: &Tree,
        method_type: &MethodType,
        constraints: &Rc<RefCell<Constraints>>,
        variance: &Variance,
        variables: &[Symbol],
    ) -> Res<(MethodType, Option<Substitution>)> {
        let self_type = ctx.self_type();
        let instance = ctx
            .instance_type
            .unwrap_or_else(|| self.base_of(|k| k.instance));
        let class = ctx.module_type.unwrap_or_else(|| self.base_of(|k| k.class));
        match self
            .builder
            .solution(constraints, variables, variance, self_type, instance, class)?
        {
            Ok(s) => {
                let solved = self.subst_method_type(method_type, &s);
                Ok((solved, Some(s)))
            }
            Err(unsatisfiable) => {
                let declared =
                    crate::type_text::method_type(&mut self.builder.factory.steep, method_type);
                let header = format!(
                    "Unsatisfiable constraint `{} <: {} <: {}` is generated through {declared}",
                    self.type_s(unsatisfiable.sub_type),
                    self.builder.factory.steep.types.text(unsatisfiable.var),
                    self.type_s(unsatisfiable.super_type)
                );
                let note = self.says_failing(header, &unsatisfiable.result);
                errors.push((
                    "Ruby::UnsatisfiableConstraint",
                    node as *const Tree,
                    Some(note),
                ));
                Ok((method_type.clone(), None))
            }
        }
    }

    pub(crate) fn subst_method_type(
        &mut self,
        method_type: &MethodType,
        s: &Substitution,
    ) -> MethodType {
        let steep = &mut self.builder.factory.steep;
        let id = steep.write_method_type(method_type);
        let applied = steep.apply(id, s);
        steep.read_method_type(applied)
    }

    /// `eliminate_vars`: each variable to `untyped`.
    pub(crate) fn eliminate_vars(
        &mut self,
        method_type: &MethodType,
        variables: &[Symbol],
    ) -> MethodType {
        if variables.is_empty() {
            return method_type.clone();
        }
        let any = self.base_of(|k| k.any);
        let s = Substitution::build(variables, &vec![any; variables.len()]);
        self.subst_method_type(method_type, &s)
    }

    pub(crate) fn type_check_untyped_args(
        &mut self,
        ctx: &Context,
        arguments: &[&Tree],
    ) -> Res<Context> {
        let mut ctx = ctx.clone();
        for arg in arguments {
            ctx = if arg.kind == "kwargs" {
                match self.type_hash_record(&ctx, arg, None)? {
                    Some((_, next)) => next,
                    None => self.type_hash(&ctx, arg, None)?.1,
                }
            } else if let Some(splatted) = arg.node(0).filter(|_| arg.kind == "splat") {
                let (ty, next) = self.synthesize(&ctx, splatted, None, false)?;
                self.add_typing(arg, ty, next).1
            } else {
                self.synthesize(&ctx, arg, None, false)?.1
            };
        }
        Ok(ctx)
    }
}

/// The arguments `SendArgs#positional_arg` pairs with positional
/// parameters: up to a block pass, and up to the keywords where the method
/// takes any.
fn positional_args<'t>(arguments: &[&'t Tree], params: &Params) -> Vec<&'t Tree> {
    let keywords = &params.keywords;
    let takes_keywords =
        !keywords.requireds.is_empty() || !keywords.optionals.is_empty() || keywords.rest.is_some();
    arguments
        .iter()
        .copied()
        .take_while(|a| a.kind != "block_pass" && !(takes_keywords && a.kind == "kwargs"))
        .collect()
}

/// `attr_method_backing_ivar`: the one ivar every decl of the overload is
/// an `attr_*` of.
fn backing_ivar(overload: &Overload) -> Option<String> {
    let mut ivars: Vec<String> = Vec::new();
    for def in overload.defs.iter() {
        let ivar = def.attr_ivar.clone()??;
        if !ivars.contains(&ivar.to_string()) {
            ivars.push(ivar.to_string());
        }
    }
    (ivars.len() == 1).then(|| ivars.remove(0))
}

/// `value_keyed_type?`.
fn value_keyed(steep: &crate::types::Steep, ty: TypeId) -> bool {
    let kind = steep.kind(ty);
    if kind == steep.k.nil || kind == steep.k.literal {
        return true;
    }
    kind == steep.k.union && steep.kids(ty).iter().all(|&t| value_keyed(steep, t))
}

pub(crate) fn free_var_names(steep: &crate::types::Steep, ty: TypeId, out: &mut Vec<Symbol>) {
    if steep.kind(ty) == steep.k.var {
        let name = steep.atom(ty);
        if !out.contains(&name) {
            out.push(name);
        }
        return;
    }
    for &kid in steep.kids(ty) {
        free_var_names(steep, kid, out);
    }
}

/// `MethodIdentity.key`: the one method every decl names.
fn method_key(decl_names: &[String]) -> Option<String> {
    let mut names: Vec<String> = Vec::new();
    for name in decl_names {
        let normalized = if name.starts_with("::") {
            name.clone()
        } else {
            format!("::{name}")
        };
        if !names.contains(&normalized) {
            names.push(normalized);
        }
    }
    (names.len() == 1).then(|| names.remove(0))
}

/// `KNOWN_PURE_METHODS.superset?(decl names)`.
fn known_pure(decl_names: &[String]) -> bool {
    !decl_names.is_empty()
        && decl_names
            .iter()
            .all(|name| name == "::Array#[]" || name == "::Hash#[]")
}

/// Whether every argument and the receiver are values or pure reads
/// already known: the argument half of `pure_send?`.
pub(crate) fn pure_arguments(receiver: Option<&Tree>, arguments: &[&Tree], ctx: &Context) -> bool {
    arguments
        .iter()
        .copied()
        .chain(receiver)
        .all(|node| value_node(node) || ctx.env.node(node).is_some())
}

impl Construction<'_, '_> {
    /// `synthesize_sendish` of a `:csend`: the call may not have happened,
    /// so the env is joined with the one before it and the value may be nil.
    pub(crate) fn synthesize_csend(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let (send_type, constr) = self.type_send(ctx, node, hint)?;
        let receiver = node.node(0);
        let ty = if self.csend_receiver_may_be_nil(&constr, receiver)? {
            let nil = self.base_of(|k| k.nil);
            self.builder.factory.steep.union(&[send_type, nil])
        } else {
            send_type
        };
        let env = self.csend_env_join(&ctx.env, &constr.env, receiver);
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, constr.with_env(env)))
    }

    /// `csend_receiver_may_be_nil?`.
    fn csend_receiver_may_be_nil(&mut self, ctx: &Context, receiver: Option<&Tree>) -> Res<bool> {
        let Some(recorded) = receiver.and_then(|r| self.typing.borrow().type_of(r)) else {
            return Ok(true);
        };
        let receiver_type = self
            .builder
            .factory
            .deep_expand_alias(recorded)?
            .unwrap_or(recorded);
        let steep = &self.builder.factory.steep;
        let members = if steep.kind(receiver_type) == steep.k.union {
            steep.kids(receiver_type).to_vec()
        } else {
            vec![receiver_type]
        };
        if members.iter().any(|&m| steep.kind(m) == steep.k.var) {
            return Ok(true);
        }
        let nil = self.base_of(|k| k.nil);
        Ok(self.check_relation(ctx, nil, receiver_type)?.success())
    }

    /// `csend_env_join`: the receiver always ran, so the pure calls its
    /// subtree registered are carried past the join.
    fn csend_env_join(
        &mut self,
        pre: &TypeEnv,
        post: &TypeEnv,
        receiver: Option<&Tree>,
    ) -> TypeEnv {
        let mut joined = pre.join(&[post, pre], &mut self.builder.factory.steep);
        let Some(receiver) = receiver else {
            return joined;
        };
        let mut subtree = Vec::new();
        crate::constructor_bindings::helpers::each_node(receiver, &mut |node| subtree.push(node));
        let carried: Vec<PureCall> = post
            .pure_calls
            .iter()
            .filter(|call| subtree.iter().any(|n| call.node.same_shape(n)))
            .filter(|call| joined.pure_call(&call.node).is_none())
            .cloned()
            .collect();
        for call in carried {
            joined = joined.merge_pure_call(call);
        }
        joined
    }
}

/// `/\w=\z/`: an attribute setter's name.
fn is_attribute_setter(name: &str) -> bool {
    let bytes = name.as_bytes();
    bytes.len() >= 2 && bytes[bytes.len() - 1] == b'=' && {
        let c = bytes[bytes.len() - 2];
        c.is_ascii_alphanumeric() || c == b'_' || c >= 0x80
    }
}
