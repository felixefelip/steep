//! `&value` arguments: `:block_pass` and the block a call is passed that
//! way (`SendArgs::BlockPassArg`).

use std::cell::RefCell;
use std::rc::Rc;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::{Symbol, TypeId};

use crate::construction::{sym, Construction, Context, Pair};
use crate::defs::ForwardArg;
use crate::iface::{Block, Function, MethodType, Params, Pos, ProcType};
use crate::iterations::SYMBOL_TO_PROC;
use crate::shape::Overload;
use crate::subtyping::{Constraints, Variance};

impl Construction<'_, '_> {
    pub(crate) fn synthesize_block_pass(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let ty = match node.node(0) {
            Some(value) => self.block_pass_value_type(ctx, value, hint)?,
            None => self.anonymous_block_pass_type(ctx),
        };
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, ctx.clone()))
    }

    fn block_pass_value_type(
        &mut self,
        ctx: &Context,
        value: &Tree,
        hint: Option<TypeId>,
    ) -> Res<TypeId> {
        let (mut ty, _) = self.synthesize(ctx, value, hint, false)?;
        if let Some(hint) = hint.filter(|&h| self.builder.factory.steep.is_proc(h)) {
            if value.kind == "send"
                && sym(value.children.get(1)).as_deref() == Some("method")
                && self.is_instance_of(ty, "::Method")
            {
                if let Some(proc_type) = self.method_to_proc(ctx, value)? {
                    ty = proc_type;
                }
            } else if value.kind == "sym" {
                if let Some(proc_type) = self.symbol_to_proc(ctx, value, hint)? {
                    ty = proc_type;
                }
            }
        }
        if !self.builder.factory.steep.is_proc(ty) && !self.is_instance_of(ty, "::Proc") {
            ty = self.try_convert(ctx, ty, "to_proc")?.unwrap_or(ty);
        }
        Ok(ty)
    }

    /// `&receiver.method(:name)`: the proc of the method's first overload
    /// that takes one argument.
    fn method_to_proc(&mut self, ctx: &Context, value: &Tree) -> Res<Option<TypeId>> {
        let receiver_type = match value.node(0) {
            Some(receiver) => self.typing.borrow().type_of(receiver),
            None => Some(ctx.self_type()),
        };
        let receiver_type = receiver_type.ok_or("no type for the receiver")?;
        let name = value
            .node(2)
            .and_then(|argument| sym(argument.children.first()))
            .ok_or("method name")?;
        let Some(shape) = self.calculate_interface(ctx, receiver_type, true)? else {
            return Ok(None);
        };
        let Some(entry) = self.builder.entry(&shape.methods, &name)? else {
            return Ok(None);
        };
        let steep = &mut self.builder.factory.steep;
        let method_type = entry
            .overloads
            .iter()
            .map(|overload| steep.read_method_type(overload.method_type))
            .find(accepts_one_arg);
        Ok(method_type
            .filter(|method_type| method_type.type_params.is_empty())
            .map(|method_type| {
                steep.write_proc(&ProcType {
                    function: method_type.function,
                    block: method_type.block,
                    self_type: None,
                })
            }))
    }

    /// `&:name` against a proc hint taking one argument: `Symbol#to_proc`
    /// calls `name` on it.
    fn symbol_to_proc(&mut self, ctx: &Context, value: &Tree, hint: TypeId) -> Res<Option<TypeId>> {
        let hint = self.builder.factory.steep.read_proc(hint);
        let Some(params) = &hint.function.params else {
            return Ok(None);
        };
        let one_arg = params.positionals.len() == 1
            && params.positionals[0].0 == Pos::Required
            && params.keywords == Default::default();
        if !one_arg {
            return Ok(None);
        }
        let param_type = params.positionals[0].1;
        if self.untyped(param_type) {
            return Ok(Some(self.base_of(|k| k.any)));
        }
        let name = sym(value.children.first()).ok_or("symbol")?;
        let Some(shape) = self.calculate_interface(ctx, param_type, true)? else {
            return Ok(None);
        };
        let Some(entry) = self.builder.entry(&shape.methods, &name)? else {
            return Ok(None);
        };
        let steep = &self.builder.factory.steep;
        let returned = entry.overloads.iter().find_map(|overload| {
            let function = crate::logic::function_of(steep, overload.method_type);
            crate::logic::params_optional(steep, function)
                .then(|| crate::logic::return_of(steep, function))
        });
        let Some(returned) = returned else {
            return Ok(None);
        };
        Ok(Some(self.builder.factory.steep.write_proc(&ProcType {
            function: Function {
                params: Some(Params {
                    positionals: vec![(Pos::Required, param_type)],
                    keywords: Default::default(),
                }),
                return_type: returned,
            },
            block: None,
            self_type: None,
        })))
    }

    /// An anonymous `&`: the block the method was given.
    fn anonymous_block_pass_type(&mut self, ctx: &Context) -> TypeId {
        if let Some(ty) = ctx.env.name(crate::defs::ANONYMOUS_BLOCK) {
            return ty;
        }
        let block = ctx.method.as_ref().and_then(|m| m.block_type.clone());
        self.block_proc_type(block)
    }

    /// `Block#to_proc_type`, `nil` for no block.
    pub(crate) fn block_proc_type(&mut self, block: Option<Block>) -> TypeId {
        match block {
            Some(block) => {
                let proc_type = self.builder.factory.steep.write_proc(&ProcType {
                    function: block.function,
                    block: None,
                    self_type: block.self_type,
                });
                if block.optional {
                    let nil = self.base_of(|k| k.nil);
                    self.builder.factory.steep.union(&[proc_type, nil])
                } else {
                    proc_type
                }
            }
            None => self.base_of(|k| k.nil),
        }
    }

    fn is_instance_of(&self, ty: TypeId, name: &str) -> bool {
        let steep = &self.builder.factory.steep;
        steep.kind(ty) == steep.k.name_instance && steep.types.text(steep.atom(ty)) == name
    }

    /// `try_method_type` where the call has no block syntax: the block
    /// passed with `&`, or none, checked against the method's block. The
    /// constr after it, and the collection `&:name` answers exactly.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn check_block_pass(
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
        errors: &mut Vec<crate::construction::Pending>,
    ) -> Res<(Context, TypeId)> {
        if let Some(forwarded) = arguments.iter().find(|a| a.kind == "forwarded_args") {
            self.check_forwarded_block(
                ctx,
                forwarded,
                method_name,
                method_type.block.clone(),
                errors,
            )?;
            return Ok((ctx.clone(), method_type.function.return_type));
        }
        let block_pass = arguments.iter().copied().find(|a| a.kind == "block_pass");
        let method_block = method_type.block.clone();
        let mut constr = ctx.clone();
        let mut iterated = None;
        let solve = |this: &mut Self,
                     constr: &Context,
                     errors: &mut Vec<crate::construction::Pending>,
                     method_type: &mut MethodType|
         -> Res<()> {
            let (solved_type, solved) =
                this.apply_solution(constr, errors, node, method_type, constraints, variance)?;
            *method_type = solved_type;
            if !solved {
                *method_type = this.eliminate_vars(method_type, type_param_names);
            }
            Ok(())
        };
        match (block_pass, &method_block) {
            (Some(pass), Some(block)) => {
                let proc_type = self.builder.factory.steep.write_proc(&ProcType {
                    function: block.function.clone(),
                    block: None,
                    self_type: block.self_type,
                });
                let expected = if block.optional {
                    let nil = self.base_of(|k| k.nil);
                    self.builder.factory.steep.union(&[proc_type, nil])
                } else {
                    proc_type
                };
                let (given, next) = self.synthesize(&constr, pass, Some(proc_type), false)?;
                constr = next;
                let nil = self.base_of(|k| k.nil);
                let nil_given =
                    self.check_relation(&constr, given, nil)?.success() && !self.untyped(given);
                if nil_given {
                    solve(self, &constr, errors, method_type)?;
                    if !block.optional {
                        errors.push(("Ruby::RequiredBlockMissing", node as *const Tree, None));
                    }
                } else {
                    let result = self.check_relation_with(&constr, given, expected, constraints)?;
                    if result.failure() {
                        let header = format!(
                            "Cannot pass a value of type `{}` as a block-pass-argument of type `{}`",
                            self.type_s(given),
                            self.type_s(expected)
                        );
                        let note = self.says_failing(header, &result);
                        errors.push(("Ruby::BlockTypeMismatch", pass as *const Tree, Some(note)));
                    }
                    solve(self, &constr, errors, method_type)?;
                    if let Some(symbol) = pass.node(0).filter(|s| s.kind == "sym") {
                        let name = sym(symbol.children.first()).ok_or("symbol")?;
                        iterated = self.iterated_by_symbol(
                            &constr,
                            node,
                            &name,
                            receiver_type,
                            overload,
                            method_name,
                        )?;
                        constr = self.unrolled_by_symbol(
                            constr,
                            node,
                            &name,
                            receiver_type,
                            overload,
                            method_name,
                        )?;
                    }
                }
            }
            (None, Some(block)) if !block.optional => {
                solve(self, &constr, errors, method_type)?;
                errors.push(("Ruby::RequiredBlockMissing", node as *const Tree, None));
            }
            (None, _) => solve(self, &constr, errors, method_type)?,
            (Some(pass), None) => {
                solve(self, &constr, errors, method_type)?;
                let (given, next) = self.synthesize(&constr, pass, None, false)?;
                constr = next;
                let same_range = pass.loc.as_ref().map(|l| l.expression)
                    == node.loc.as_ref().map(|l| l.expression);
                let nil = self.base_of(|k| k.nil);
                if !same_range && self.check_relation(&constr, given, nil)?.failure() {
                    errors.push(("Ruby::UnexpectedBlockGiven", node as *const Tree, None));
                }
            }
        }
        let mut return_type = method_type.function.return_type;
        if let Some(iterated) = iterated {
            let intrinsic = self.iteration_intrinsic(overload, method_name);
            let rewritten = intrinsic.is_some_and(|i| i.rewritten(node, errors));
            if rewritten
                || (errors.is_empty()
                    && self
                        .check_relation(&constr, iterated, return_type)?
                        .success())
            {
                let mut typing = self.typing.borrow_mut();
                typing.add_nominal(node, return_type);
                typing.add_vouched(node, iterated);
                return_type = iterated;
            }
        }
        Ok((constr, return_type))
    }

    /// The block `...` forwards, checked against the called method's.
    fn check_forwarded_block(
        &mut self,
        ctx: &Context,
        forwarded: &Tree,
        method_name: &str,
        method_block: Option<Block>,
        errors: &mut Vec<crate::construction::Pending>,
    ) -> Res<()> {
        let method = ctx.method.as_ref().ok_or("method_context!")?;
        match &method.forward_arg_type {
            None if method.params_known.is_some() => Err(
                "Method context must have `forwarded_arg_type` if `...` node appears in it".into(),
            ),
            None | Some(ForwardArg::Untyped) => Ok(()),
            Some(ForwardArg::Typed(_, block)) => {
                let block = block.clone();
                let expected = self.block_proc_type(method_block);
                let given = self.block_proc_type(block);
                let result = self.check_relation(ctx, given, expected)?;
                if result.failure() {
                    let header = format!("Cannot forward block to `{method_name}`:");
                    let note = self.says_forwarding_failed(header, &result);
                    errors.push((
                        "Ruby::IncompatibleArgumentForwarding",
                        forwarded as *const Tree,
                        Some(note),
                    ));
                }
                Ok(())
            }
        }
    }

    /// `iterated_by_symbol`: `&:name` over a collection the checker knows,
    /// one pass per element.
    fn iterated_by_symbol(
        &mut self,
        ctx: &Context,
        node: &Tree,
        name: &str,
        receiver_type: TypeId,
        overload: &Overload,
        method_name: &str,
    ) -> Res<Option<TypeId>> {
        let Some(intrinsic) = self.iteration_intrinsic(overload, method_name) else {
            return Ok(None);
        };
        if intrinsic.is_each() || self.registry.blocked(SYMBOL_TO_PROC) {
            return Ok(None);
        }
        let Some(elements) = self.iterated_collection(ctx, node, receiver_type)? else {
            return Ok(None);
        };
        let element = Tree {
            kind: "lvar",
            children: vec![Child::Sym(ITERATED_ELEMENT.as_bytes().to_vec())],
            loc: node.loc.clone(),
        };
        let call = Box::new(Tree {
            kind: "send",
            children: vec![Child::Node(element), Child::Sym(name.as_bytes().to_vec())],
            loc: node.loc.clone(),
        });
        let mut results = Vec::new();
        for element in elements {
            let pass = ctx.with_env(
                ctx.env
                    .assign_local_variable(ITERATED_ELEMENT, element, None),
            );
            self.typing.borrow_mut().new_child();
            let result = self.synthesize(&pass, &call, None, false);
            self.typing.borrow_mut().take_child();
            results.push(result?.0);
        }
        self.typing.borrow_mut().keep(call);
        Ok(self.collect(intrinsic, &results))
    }
}

impl Construction<'_, '_> {
    /// `UnrolledEach.by_symbol`: `each(&:name)` over objects this body
    /// follows under other names (`Aliases`), run as `each { |element|
    /// element.name }` is, each name left holding what the passes left.
    fn unrolled_by_symbol(
        &mut self,
        ctx: Context,
        node: &Tree,
        name: &str,
        receiver_type: TypeId,
        overload: &Overload,
        method_name: &str,
    ) -> Res<Context> {
        let each = self
            .iteration_intrinsic(overload, method_name)
            .is_some_and(|intrinsic| intrinsic.is_each());
        let steep = &self.builder.factory.steep;
        let followed = steep.kind(receiver_type) == steep.k.tuple
            && crate::aliases::labeled(steep, receiver_type);
        if !each || !followed {
            return Ok(ctx);
        }
        let Some(elements) = self.iterated_collection(&ctx, node, receiver_type)? else {
            let origins = crate::aliases::each_origin(&self.builder.factory.steep, receiver_type);
            return self.settled_elsewhere(ctx, &origins);
        };
        let element = Tree {
            kind: "lvar",
            children: vec![Child::Sym(ITERATED_ELEMENT.as_bytes().to_vec())],
            loc: node.loc.clone(),
        };
        let call = Box::new(Tree {
            kind: "send",
            children: vec![Child::Node(element), Child::Sym(name.as_bytes().to_vec())],
            loc: node.loc.clone(),
        });
        let mut env = ctx.env.clone();
        for element in elements {
            let pass = ctx.with_env(env.assign_local_variable(ITERATED_ELEMENT, element, None));
            self.typing.borrow_mut().new_child();
            let result = self.synthesize(&pass, &call, None, false);
            self.typing.borrow_mut().take_child();
            env = result?.1.env;
        }
        self.typing.borrow_mut().keep(call);
        Ok(self.unrolled_moved(ctx, &env))
    }

    /// `UnrolledEach.moved`: each name that held a followed object holding
    /// it as the passes left it.
    pub(crate) fn unrolled_moved(
        &mut self,
        ctx: Context,
        env: &crate::type_env::TypeEnv,
    ) -> Context {
        let locals: Vec<(String, TypeId)> = ctx
            .env
            .locals
            .iter()
            .map(|(name, &(ty, _))| (name.clone(), ty))
            .collect();
        let ivars: Vec<(String, TypeId)> = ctx
            .env
            .ivars
            .iter()
            .map(|(name, &ty)| (name.clone(), ty))
            .collect();
        let mut ctx = ctx;
        for (name, ty) in locals {
            if crate::aliases::labeled(&self.builder.factory.steep, ty) {
                let left = env.locals.get(&name).map_or(ty, |&(left, _)| left);
                ctx = crate::object_states::refine_local(
                    ctx,
                    &name,
                    left,
                    &mut self.builder.factory.steep,
                );
            }
        }
        for (name, ty) in ivars {
            if crate::aliases::labeled(&self.builder.factory.steep, ty) {
                let left = env.ivars.get(&name).copied().unwrap_or(ty);
                ctx = self.refine_self_ivar(ctx, &name, left);
            }
        }
        ctx
    }
}

/// `TypeConstruction::ITERATED_ELEMENT`.
const ITERATED_ELEMENT: &str = "*element";

/// `MethodType#accept_one_arg?`, which takes a method requiring more
/// positional arguments too.
fn accepts_one_arg(method_type: &MethodType) -> bool {
    let block_required = method_type
        .block
        .as_ref()
        .is_some_and(|block| !block.optional);
    !block_required
        && method_type.function.params.as_ref().is_some_and(|params| {
            params.keywords.requireds.is_empty() && !params.positionals.is_empty()
        })
}
