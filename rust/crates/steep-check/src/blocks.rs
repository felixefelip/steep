//! Blocks: `TypeInference::BlockParams`, `for_block`, `synthesize_block`
//! and `type_block_without_hint`, and the fork layers a block call reaches,
//! ported or answered `unsupported` where they would act.

use std::rc::Rc;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{Construction, Context, Pair, UNSUPPORTED};
use crate::defs::SPECIAL_LVAR_NAMES;
use crate::iface::{Block, Params, Pos, ProcType};
use crate::local_assignments::{nodes, sym};
use crate::type_env::TypeEnv;

type Id = *const Tree;

/// A call written with a block: the `block` node, its parameters and body.
#[derive(Clone, Copy)]
pub(crate) struct BlockCall<'t> {
    pub node: &'t Tree,
    pub params: &'t Tree,
    pub body: Option<&'t Tree>,
}

/// `BlockParams::Param`, with no annotation to type it.
#[derive(Clone, Debug)]
pub(crate) struct BlockParam {
    pub var: Option<Rc<str>>,
    /// The type an annotation gives the parameter's local.
    pub ty: Option<TypeId>,
    pub node: Id,
    pub kind: BlockParamKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BlockParamKind {
    Leading,
    Optional,
    Rest,
    Trailing,
    Block,
}

/// `TypeInference::BlockParams`, for the parameters the port reads: plain
/// ones, without destructuring.
#[derive(Clone, Debug, Default)]
pub(crate) struct BlockParams {
    pub params: Vec<BlockParam>,
}

impl BlockParams {
    fn of(&self, kind: BlockParamKind) -> impl Iterator<Item = &BlockParam> {
        self.params.iter().filter(move |p| p.kind == kind)
    }

    fn rest(&self) -> Option<&BlockParam> {
        self.of(BlockParamKind::Rest).next()
    }

    /// `BlockParams.from_node`.
    pub(crate) fn from_node(node: &Tree, annots: &crate::annotations::Annots) -> Res<BlockParams> {
        let mut params = Vec::new();
        let mut default = BlockParamKind::Leading;
        for arg in nodes(node) {
            let multiple = arg.kind == "mlhs" || (arg.kind == "procarg0" && nodes(arg).count() > 1);
            if multiple {
                return Err(format!("{UNSUPPORTED} destructured block parameters"));
            }
            let var = match arg.kind {
                "procarg0" => match arg.children.first() {
                    Some(Child::Sym(name)) => Some(String::from_utf8_lossy(name).into_owned()),
                    Some(Child::Node(inner)) => sym(inner.children.first()),
                    _ => None,
                },
                _ => sym(arg.children.first()),
            };
            let kind = match arg.kind {
                "arg" | "procarg0" => default,
                "optarg" => {
                    default = BlockParamKind::Trailing;
                    BlockParamKind::Optional
                }
                "restarg" => {
                    default = BlockParamKind::Trailing;
                    BlockParamKind::Rest
                }
                "blockarg" => BlockParamKind::Block,
                other => return Err(format!("{UNSUPPORTED} a block parameter `{other}`")),
            };
            params.push(BlockParam {
                ty: var.as_deref().and_then(|v| annots.var(v)),
                var: var.map(|v| Rc::from(v.as_str())),
                node: arg,
                kind,
            });
            if kind == BlockParamKind::Block {
                break;
            }
        }
        Ok(BlockParams { params })
    }

    /// `params`: leading, optional, rest, trailing, block.
    fn ordered(&self) -> Vec<BlockParam> {
        use BlockParamKind::*;
        [Leading, Optional, Rest, Trailing, Block]
            .iter()
            .flat_map(|&kind| self.of(kind).cloned().collect::<Vec<_>>())
            .collect()
    }

    /// `expandable?`.
    fn expandable(&self) -> bool {
        let leading = self.of(BlockParamKind::Leading).count();
        let trailing = self.of(BlockParamKind::Trailing).count();
        let all = self.ordered();
        leading + trailing > 1
            || ((leading > 0 || trailing > 0) && self.rest().is_some())
            || (all.len() == 1 && unsafe { &*all[0].node }.kind == "arg")
    }
}

impl Construction<'_, '_> {
    pub(crate) fn array_of(&mut self, element: TypeId) -> TypeId {
        let k = self.builder.factory.steep.k.name_instance;
        self.builder.factory.steep.intern(k, "::Array", &[element])
    }

    /// `BlockParams#zip`.
    pub(crate) fn zip_block_params(
        &mut self,
        params: &BlockParams,
        params_type: Option<&Params>,
        block: Option<&Block>,
    ) -> Res<Vec<(BlockParam, TypeId)>> {
        let any = self.base_of(|k| k.any);
        let nil = self.base_of(|k| k.nil);
        let all = params.ordered();
        let mut zip = Vec::new();
        let flat = |params: &Params| -> Vec<(Pos, TypeId)> {
            params
                .positionals
                .iter()
                .copied()
                .filter(|(pos, _)| *pos != Pos::Rest)
                .collect()
        };
        let untyped = params_type.is_some_and(|p| {
            let flat = flat(p);
            flat.len() == 1 && self.untyped(flat[0].1)
        });
        let Some(params_type) = params_type.filter(|_| !untyped) else {
            for param in all {
                let ty = if param.kind == BlockParamKind::Rest {
                    self.array_of(any)
                } else {
                    any
                };
                zip.push((param, ty));
            }
            return Ok(zip);
        };
        let rest_type = params_type
            .positionals
            .iter()
            .find(|(pos, _)| *pos == Pos::Rest)
            .map(|&(_, t)| t);
        let firsts: Vec<BlockParam> = params
            .of(BlockParamKind::Leading)
            .chain(params.of(BlockParamKind::Optional))
            .cloned()
            .collect();
        let expandable = if params.expandable() {
            self.expandable_params(params_type)?
        } else {
            None
        };
        if let Some(ty) = expandable {
            let steep = &self.builder.factory.steep;
            if steep.kind(ty) == steep.k.tuple {
                let mut types = steep.kids(ty).to_vec().into_iter();
                for param in &firsts {
                    zip.push((param.clone(), types.next().unwrap_or(nil)));
                }
                if let Some(rest) = params.rest() {
                    let left: Vec<TypeId> = types.collect();
                    let ty = if left.is_empty() {
                        nil
                    } else {
                        let union = self.builder.factory.steep.union(&left);
                        self.array_of(union)
                    };
                    zip.push((rest.clone(), ty));
                }
            } else {
                let element = steep.kids(ty)[0];
                let optional = self.builder.factory.steep.union(&[element, nil]);
                for param in params.ordered() {
                    if param.kind == BlockParamKind::Rest {
                        let array = self.array_of(element);
                        zip.push((param, array));
                    } else {
                        zip.push((param, optional));
                    }
                }
            }
        } else {
            let mut types = flat(params_type).into_iter();
            for param in &firsts {
                let ty = types.next().map(|(_, t)| t).or(rest_type).unwrap_or(nil);
                zip.push((param.clone(), ty));
            }
            if let Some(rest) = params.rest() {
                let left: Vec<TypeId> = types.map(|(_, t)| t).collect();
                let ty = if left.is_empty() {
                    let element = rest_type.unwrap_or(any);
                    self.array_of(element)
                } else {
                    let mut members = left;
                    if let Some(rest_type) = rest_type {
                        members.push(rest_type);
                    }
                    let union = self.builder.factory.steep.union(&members);
                    self.array_of(union)
                };
                zip.push((rest.clone(), ty));
            }
        }
        if let Some(param) = params.of(BlockParamKind::Block).next() {
            let ty = match block {
                Some(block) => {
                    let proc_type = self.builder.factory.steep.write_proc(&ProcType {
                        function: block.function.clone(),
                        block: None,
                        self_type: block.self_type,
                    });
                    if block.optional {
                        self.builder.factory.steep.union(&[proc_type, nil])
                    } else {
                        proc_type
                    }
                }
                None => nil,
            };
            zip.push((param.clone(), ty));
        }
        Ok(zip)
    }

    /// `expandable_params?`: the one positional a block's parameters spread,
    /// where it is a tuple or an array.
    fn expandable_params(&mut self, params_type: &Params) -> Res<Option<TypeId>> {
        let flat: Vec<TypeId> = params_type
            .positionals
            .iter()
            .filter(|(pos, _)| *pos != Pos::Rest)
            .map(|&(_, t)| t)
            .collect();
        if flat.len() != 1 {
            return Ok(None);
        }
        let Some(&(_, first)) = params_type
            .positionals
            .iter()
            .find(|(pos, _)| *pos == Pos::Required)
        else {
            return Err("no required positional".to_string());
        };
        let ty = self
            .builder
            .factory
            .deep_expand_alias(first)?
            .unwrap_or(first);
        let steep = &self.builder.factory.steep;
        if steep.kind(ty) == steep.k.tuple {
            return Ok(Some(ty));
        }
        if steep.kind(ty) == steep.k.name_instance && steep.types.text(steep.atom(ty)) == "::Array"
        {
            return Ok(Some(ty));
        }
        Ok(None)
    }

    /// `for_block`: the context a block body is checked in.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn for_block(
        &mut self,
        ctx: &Context,
        block: &BlockCall<'_>,
        params: &BlockParams,
        param_hint: Option<&Params>,
        block_hint: Option<&Block>,
        self_hint: Option<TypeId>,
        implicit_reopen: bool,
        next_type: Option<TypeId>,
        node_type_hint: Option<TypeId>,
    ) -> Res<Context> {
        let annots = self.annotations_of(ctx, block.node)?;
        let any = self.base_of(|k| k.any);
        let mut param_types: Vec<(Rc<str>, TypeId)> = Vec::new();
        let mut put =
            |name: Rc<str>, ty: TypeId| match param_types.iter_mut().find(|(n, _)| *n == name) {
                Some(slot) => slot.1 = ty,
                None => param_types.push((name, ty)),
            };
        match param_hint {
            Some(hint) => {
                for (param, ty) in self.zip_block_params(params, Some(hint), block_hint)? {
                    if let Some(var) = param.var {
                        put(var, ty);
                    }
                }
            }
            None => {
                for param in params.ordered() {
                    if let Some(var) = param.var {
                        put(var, param.ty.unwrap_or(any));
                    }
                }
            }
        }
        let shadows_underscore =
            param_types.iter().any(|(n, _)| &**n == "_") && !self.cast_lvar("_");
        param_types.retain(|(n, _)| !SPECIAL_LVAR_NAMES.contains(&&**n));
        if shadows_underscore {
            param_types.push((Rc::from("_"), any));
        }

        let mut env: TypeEnv = (*ctx.env).clone();
        if self_hint.is_some() || annots.self_type.is_some() {
            env = env.invalidate_pure_node(&Tree {
                kind: "self",
                children: Vec::new(),
                loc: None,
            });
        }
        env = env.pin_locals();
        let params: Vec<(String, (TypeId, Option<TypeId>))> = param_types
            .iter()
            .map(|(name, ty)| (name.to_string(), (*ty, None)))
            .collect();
        env = env.merge_locals(&params);
        if let Some(self_binding) = annots.self_type.or(self_hint) {
            env = self.import_self_ivars(env, self_binding, None)?;
        }
        let mut annotated = Vec::new();
        for (name, inner) in &annots.vars {
            if let (Some(outer), Some(body)) = (env.name(name), block.body) {
                let vars = self.is_kind(outer, |k| k.var) || self.is_kind(*inner, |k| k.var);
                if !vars && self.check_relation(ctx, outer, *inner)?.failure() {
                    self.typing
                        .borrow_mut()
                        .add_error("Ruby::IncompatibleAnnotation", body);
                }
            }
            annotated.push((name.clone(), (*inner, Some(*inner))));
        }
        env = env.merge_locals(&annotated);

        let mut self_type = self_hint.unwrap_or_else(|| ctx.self_type());
        let mut module = ctx.clone();
        let reopened = if implicit_reopen && annots.implements.is_none() {
            self.implicit_block_reopen(block)?
        } else {
            None
        };
        if let Some(name) = reopened {
            let instance = self.builder.factory.steep.intern(
                self.builder.factory.steep.k.name_instance,
                &name,
                &[],
            );
            let singleton = self.builder.factory.steep.intern(
                self.builder.factory.steep.k.singleton,
                &name,
                &[],
            );
            module.instance_type = Some(instance);
            module.module_type = Some(singleton);
            module.class_name = Some(Rc::from(name.as_str()));
            module.instance_definition = Some((Rc::from(name.as_str()), false));
            self_type = singleton;
        }
        if let Some(names) = &annots.implements {
            let [implements] = names.as_slice() else {
                return Err(format!("{UNSUPPORTED} `check_reopened_modules`"));
            };
            if implements.singleton {
                return Err(format!("{UNSUPPORTED} `singleton_module_context`"));
            }
            let context: Vec<steep_rbs::definition::Name> =
                ctx.nesting.iter().flatten().flatten().cloned().collect();
            let name = self
                .builder
                .factory
                .builder
                .env()
                .resolve_type_name(&implements.name, &context)
                .ok_or("an @implements name that does not resolve")?;
            let args: Vec<TypeId> = implements
                .args
                .iter()
                .map(|arg| {
                    let k = self.builder.factory.steep.k.var;
                    self.builder.factory.steep.intern(k, arg, &[])
                })
                .collect();
            self.builder.factory.builder.build_instance(&name)?;
            let steep = &mut self.builder.factory.steep;
            module.instance_type = Some(steep.intern(steep.k.name_instance, &name, &args));
            let singleton = steep.intern(steep.k.singleton, &name, &[]);
            module.module_type = Some(singleton);
            module.class_name = Some(name.clone());
            module.instance_definition = Some((name, false));
            self_type = singleton;
        }
        if let Some(annotated) = annots.self_type {
            self_type = annotated;
        }
        if self.is_kind(self_type, |k| k.self_type) {
            self_type = ctx.self_type();
        }
        let any = self.base_of(|k| k.any);
        let break_type = match (node_type_hint, annots.break_type) {
            (Some(hint), Some(annotated)) => {
                Some(self.builder.factory.steep.union(&[hint, annotated]))
            }
            (hint, None) => hint,
            (None, annotated) => annotated,
        };
        Ok(Context {
            env: Rc::new(env),
            self_type,
            block_body_type: annots.block_type,
            break_context: Some((break_type.unwrap_or(any), Some(next_type.unwrap_or(any)))),
            ..module
        })
    }

    /// `synthesize_block`: the body's type, with the env it leaves recorded
    /// as the block's exit.
    pub(crate) fn synthesize_block(
        &mut self,
        ctx: &Context,
        node: &Tree,
        body: Option<&Tree>,
        hint: Option<TypeId>,
    ) -> Res<TypeId> {
        let Some(body) = body else {
            return Ok(self.base_of(|k| k.nil));
        };
        let mut body_type = self
            .synthesize(ctx, body, ctx.block_body_type.or(hint), false)?
            .0;
        if let Some(annotated) = ctx.block_body_type {
            if self.check_relation(ctx, body_type, annotated)?.failure() {
                self.typing
                    .borrow_mut()
                    .add_error("Ruby::BlockBodyTypeMismatch", node);
            }
            body_type = annotated;
        }
        Ok(body_type)
    }

    /// `type_block_without_hint`: the block checked with nothing the method
    /// type says about it.
    pub(crate) fn type_block_without_hint(
        &mut self,
        ctx: &Context,
        block: &BlockCall<'_>,
    ) -> Res<()> {
        let annots = self.annotations_of(ctx, block.node)?;
        let params = BlockParams::from_node(block.params, &annots)?;
        self.fork_block_layers(ctx, block)?;
        let mut constr = self.for_block(ctx, block, &params, None, None, None, true, None, None)?;
        for param in params.ordered() {
            constr = self
                .synthesize(&constr, unsafe { &*param.node }, param.ty, false)?
                .1;
        }
        self.synthesize_block(&constr, block.node, block.body, None)?;
        Ok(())
    }

    /// The fork layers that change how a block is entered and that the port
    /// has not taken in yet: `implicit_block_reopen` and `Hash.new`'s
    /// default block.
    pub(crate) fn fork_block_layers(&mut self, _ctx: &Context, block: &BlockCall<'_>) -> Res<()> {
        let send = block.node.node(0).ok_or("block call")?;
        let method_name = sym(send.children.get(1));
        let _ = method_name;
        Ok(())
    }

    /// `when :procarg0`.
    pub(crate) fn synthesize_procarg0(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        let mut constr = ctx.clone();
        for child in &node.children {
            match child {
                Child::Sym(name) => {
                    let name = String::from_utf8_lossy(name).into_owned();
                    if SPECIAL_LVAR_NAMES.contains(&name.as_str()) {
                        let any = self.base_of(|k| k.any);
                        self.typing.borrow_mut().add_typing(node, any);
                    } else if let Some(ty) = constr.env.name(&name) {
                        self.typing.borrow_mut().add_typing(node, ty);
                    } else {
                        let any = self.base_of(|k| k.any);
                        constr = self.lvasgn_type(&constr, node, &name, any)?.1;
                    }
                }
                Child::Node(arg) => {
                    constr = self.synthesize(&constr, arg, None, false)?.1;
                }
                _ => {}
            }
        }
        let any = self.base_of(|k| k.any);
        Ok((any, constr))
    }
}

/// `IterationIntrinsics::ENTRIES`' keys.
const ITERATION_ENTRIES: &[&str] = &[
    "::Array#each",
    "::Array#map",
    "::Array#collect",
    "::Array#map!",
    "::Array#collect!",
    "::Array#any?",
    "::Enumerable#filter_map",
    "::Enumerable#flat_map",
    "::String#scan",
];

/// `LiteralIntrinsics::MAX_COLLECTION_SIZE`.
const MAX_COLLECTION_SIZE: usize = 64;

impl Construction<'_, '_> {
    /// The block half of `try_method_type`: the block checked against what
    /// the method type says of it, and the call's return type.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn type_given_block(
        &mut self,
        ctx: &Context,
        node: &Tree,
        block: &BlockCall<'_>,
        method_type: &mut crate::iface::MethodType,
        type_param_names: &[steep_types::Symbol],
        variance: &crate::subtyping::Variance,
        constraints: &Rc<std::cell::RefCell<crate::subtyping::Constraints>>,
        receiver_type: TypeId,
        overload: &crate::shape::Overload,
        method_name: &str,
        hint: Option<TypeId>,
        errors: &mut Vec<(&'static str, *const Tree)>,
    ) -> Res<TypeId> {
        let annots = self.annotations_of(ctx, block.node)?;
        let params = BlockParams::from_node(block.params, &annots)?;
        self.fork_block_layers(ctx, block)?;
        let Some(method_block) = method_type.block.clone() else {
            if method_type.function.params.is_some() {
                self.type_block_without_hint(ctx, block)?;
                errors.push(("Ruby::UnexpectedBlockGiven", node as *const Tree));
                *method_type = self.eliminate_vars(method_type, type_param_names);
            } else if block.body.is_some() {
                self.type_block_without_hint(ctx, block)?;
            }
            return Ok(method_type.function.return_type);
        };

        if let Some(hint) = hint {
            let fvs = self.var_names(method_type.function.return_type);
            if !fvs.is_empty() {
                let hint_fvs = self.var_names(hint);
                let self_fvs = self.var_names(ctx.self_type());
                if hint_fvs.iter().all(|v| self_fvs.contains(v))
                    && self
                        .check_relation_with(
                            ctx,
                            method_type.function.return_type,
                            hint,
                            constraints,
                        )?
                        .success()
                {
                    let mut constrained = Vec::new();
                    for var in fvs {
                        if constraints
                            .borrow()
                            .has_constraint(var, &mut self.builder.factory.steep)?
                        {
                            constrained.push(var);
                        }
                    }
                    if !constrained.is_empty() {
                        let (solved, _) = self.solve(
                            ctx,
                            errors,
                            node,
                            method_type,
                            constraints,
                            variance,
                            &constrained,
                        )?;
                        *method_type = solved;
                    }
                }
            }
        }
        let method_block = method_type.block.clone().unwrap_or(method_block);
        self.default_block_params_gate(
            block,
            receiver_type,
            method_block.function.params.as_ref(),
        )?;
        let pairs = self.zip_block_params(&params, method_block.function.params.as_ref(), None)?;
        let mut block_constr = self.for_block(
            ctx,
            block,
            &params,
            method_block.function.params.as_ref(),
            None,
            method_block.self_type,
            true,
            Some(method_block.function.return_type),
            Some(method_type.function.return_type),
        )?;
        self.typing.borrow_mut().new_child();
        let result = self.given_block_body(
            ctx,
            node,
            block,
            &pairs,
            &mut block_constr,
            method_type,
            type_param_names,
            variance,
            constraints,
            receiver_type,
            overload,
            method_name,
            errors,
        );
        let layer = self.typing.borrow_mut().take_child();
        let (mut return_type, solved) = result?;
        if solved {
            if let Some(break_type) = annots.break_type {
                return_type = self.builder.factory.steep.union(&[break_type, return_type]);
            }
            self.typing.borrow_mut().merge(layer);
            self.iteration_gate(ctx, block, receiver_type, overload, method_name)?;
        } else {
            self.type_block_without_hint(ctx, block)?;
            *method_type = self.eliminate_vars(method_type, type_param_names);
            return Ok(method_type.function.return_type);
        }
        Ok(return_type)
    }

    #[allow(clippy::too_many_arguments)]
    fn given_block_body(
        &mut self,
        ctx: &Context,
        node: &Tree,
        block: &BlockCall<'_>,
        pairs: &[(BlockParam, TypeId)],
        block_constr: &mut Context,
        method_type: &mut crate::iface::MethodType,
        type_param_names: &[steep_types::Symbol],
        variance: &crate::subtyping::Variance,
        constraints: &Rc<std::cell::RefCell<crate::subtyping::Constraints>>,
        _receiver_type: TypeId,
        _overload: &crate::shape::Overload,
        _method_name: &str,
        errors: &mut Vec<(&'static str, *const Tree)>,
    ) -> Res<(TypeId, bool)> {
        for (param, ty) in pairs {
            *block_constr = self
                .synthesize(
                    block_constr,
                    unsafe { &*param.node },
                    param.ty.or(Some(*ty)),
                    false,
                )?
                .1;
            if let Some(annotated) = param.ty {
                if self
                    .check_relation_with(ctx, *ty, annotated, constraints)?
                    .failure()
                {
                    errors.push(("Ruby::IncompatibleAssignment", param.node));
                }
            }
        }

        let mut variables = Vec::new();
        if let Some(params) = &method_type.function.params {
            let id = self.builder.factory.steep.write_params(params);
            crate::send::free_var_names(&self.builder.factory.steep, id, &mut variables);
        }
        let method_block = method_type.block.clone().expect("a method block");
        if let Some(params) = &method_block.function.params {
            let id = self.builder.factory.steep.write_params(params);
            crate::send::free_var_names(&self.builder.factory.steep, id, &mut variables);
        }
        let mut returned = self.var_names(method_type.function.return_type);
        for var in self.var_names(method_block.function.return_type) {
            if !returned.contains(&var) {
                returned.push(var);
            }
        }
        for var in returned {
            let unknown = constraints.borrow().is_unknown(var);
            if unknown
                && !constraints
                    .borrow()
                    .has_constraint(var, &mut self.builder.factory.steep)?
            {
                variables.retain(|v| *v != var);
            }
        }
        let (solved_type, s) = self.solve(
            ctx,
            errors,
            node,
            method_type,
            constraints,
            variance,
            &variables,
        )?;
        *method_type = solved_type;
        let Some(s) = s else {
            return Ok((method_type.function.return_type, false));
        };

        let mut env: crate::type_env::TypeEnv = (*block_constr.env).clone();
        for entry in env.locals.values_mut() {
            entry.0 = self.builder.factory.steep.apply(entry.0, &s);
            entry.1 = entry.1.map(|t| self.builder.factory.steep.apply(t, &s));
        }
        block_constr.env = Rc::new(env);
        block_constr.self_type = self.builder.factory.steep.apply(block_constr.self_type, &s);

        let method_block = method_type.block.clone().expect("a method block");
        let mut body_type = self.synthesize_block(
            block_constr,
            block.node,
            block.body,
            Some(method_block.function.return_type),
        )?;
        if let Some(block_self) = method_block.self_type {
            let top = self.base_of(|k| k.top);
            let module_type = self.singleton_type_of(block_self).unwrap_or(top);
            let instance_type = self.instance_type_of(block_self).unwrap_or(top);
            let s = crate::types::Substitution {
                dictionary: Vec::new(),
                instance_type: Some(instance_type),
                module_type: Some(module_type),
                self_type: Some(block_self),
            };
            body_type = self.builder.factory.steep.apply(body_type, &s);
        }
        let result = self.check_relation_with(
            ctx,
            body_type,
            method_block.function.return_type,
            constraints,
        )?;
        if result.success() {
            let (solved_type, s) = self.solve(
                ctx,
                errors,
                node,
                method_type,
                constraints,
                variance,
                type_param_names,
            )?;
            *method_type = solved_type;
            if s.is_none() {
                *method_type = self.eliminate_vars(method_type, type_param_names);
            }
        } else {
            errors.push(("Ruby::BlockBodyTypeMismatch", node as *const Tree));
            *method_type = self.eliminate_vars(method_type, type_param_names);
        }
        Ok((method_type.function.return_type, true))
    }

    fn var_names(&self, ty: TypeId) -> Vec<steep_types::Symbol> {
        let mut out = Vec::new();
        crate::send::free_var_names(&self.builder.factory.steep, ty, &mut out);
        out
    }

    /// `record_iterations`, `iterated_value` and `UnrolledEach.apply`, which
    /// check a block once per element of a collection the checker knows:
    /// `unsupported` where they would run.
    fn iteration_gate(
        &mut self,
        ctx: &Context,
        block: &BlockCall<'_>,
        receiver_type: TypeId,
        overload: &crate::shape::Overload,
        method_name: &str,
    ) -> Res<()> {
        let names = crate::send::decl_names(overload, method_name);
        let mut keys: Vec<String> = Vec::new();
        for name in names {
            let key = if name.starts_with("::") {
                name
            } else {
                format!("::{name}")
            };
            if !keys.contains(&key) {
                keys.push(key);
            }
        }
        if keys.len() != 1 || !ITERATION_ENTRIES.contains(&keys[0].as_str()) {
            return Ok(());
        }
        let send = block.node.node(0).ok_or("block call")?;
        if keys[0] == "::String#scan" {
            let mut arguments = crate::local_assignments::nodes(send).skip(1);
            let (Some(receiver), Some(pattern), None) =
                (send.node(0), arguments.next(), arguments.next())
            else {
                return Ok(());
            };
            if self.typing.borrow().type_of(pattern).is_none() {
                return Ok(());
            }
            let recorded = self
                .typing
                .borrow()
                .type_of(receiver)
                .unwrap_or(receiver_type);
            let string = self.literal_operand_type(ctx, Some(receiver), recorded)?;
            let literal_string =
                self.is_kind(string, |k| k.literal) && self.atom_text(string).starts_with("s:");
            let pattern_type = self.typing.borrow().type_of(pattern).expect("typed");
            let pattern_type = self.literal_operand_type(ctx, Some(pattern), pattern_type)?;
            let literal_pattern = pattern.kind == "regexp"
                || (self.is_kind(pattern_type, |k| k.literal)
                    && self.atom_text(pattern_type).starts_with("s:"));
            if literal_string && literal_pattern {
                return Err(format!("{UNSUPPORTED} `IterationIntrinsics.matches`"));
            }
            return Ok(());
        }
        let collection = match self.accumulated_type(ctx, send)? {
            Some(tuple) => Some(tuple),
            None => {
                let receiver = send.node(0);
                Some(self.literal_operand_type(ctx, receiver, receiver_type)?)
            }
        };
        let known = collection.is_some_and(|ty| {
            self.is_kind(ty, |k| k.tuple)
                && self.builder.factory.steep.kids(ty).len() <= MAX_COLLECTION_SIZE
        });
        if known {
            return Err(format!("{UNSUPPORTED} iteration intrinsics"));
        }
        Ok(())
    }

    /// `HashMutation.default_block_params` acts only on `Hash.new`'s block.
    fn default_block_params_gate(
        &mut self,
        block: &BlockCall<'_>,
        _receiver_type: TypeId,
        params: Option<&Params>,
    ) -> Res<()> {
        let Some(params) = params else { return Ok(()) };
        let two_required = params.positionals.len() == 2
            && params
                .positionals
                .iter()
                .all(|(pos, _)| *pos == Pos::Required)
            && params.keywords == Default::default();
        let send = block.node.node(0).ok_or("block call")?;
        let hash_new = sym(send.children.get(1)).as_deref() == Some("new")
            && send.node(0).is_some_and(|r| {
                r.kind == "const" && sym(r.children.get(1)).as_deref() == Some("Hash")
            });
        if two_required && hash_new {
            return Err(format!("{UNSUPPORTED} `HashMutation.default_block_params`"));
        }
        Ok(())
    }

    /// `AssignedLiterals.widen_changed_in`: the locals a block may change,
    /// widened before it runs.
    pub(crate) fn widen_changed_in(
        &mut self,
        ctx: &Context,
        block: &BlockCall<'_>,
    ) -> Res<Context> {
        let Some(body) = block.body else {
            return Ok(ctx.clone());
        };
        self.widen_changed_in_node(ctx, body, &block_parameter_names(block.params))
    }

    /// `AssignedLiterals.widen_changed_in` of a loop or a block body, but
    /// what the parameters in `shadowed` rebind.
    pub(crate) fn widen_changed_in_node(
        &mut self,
        ctx: &Context,
        body: &Tree,
        shadowed: &[String],
    ) -> Res<Context> {
        let mut calls = Vec::new();
        each_variable_call(body, shadowed, false, &mut calls);
        for (receiver, method_name, given_block) in &calls {
            let Some(name) = sym(receiver.children.first()) else {
                continue;
            };
            let ty = if receiver.kind == "lvar" {
                ctx.env.name(&name)
            } else {
                ctx.env.ivars.get(&name).copied()
            };
            let Some(ty) = ty else { continue };
            if self.widen_string(ty) != ty
                && !self.string_preserved(ctx, method_name, *given_block)?
            {
                return Err(format!("{UNSUPPORTED} `StringMutation.widen_mutated_in`"));
            }
            if receiver.kind == "ivar" && self.is_kind(ty, |k| k.record) {
                return Err(format!("{UNSUPPORTED} `HashMutation.widen_written_in`"));
            }
        }
        let mut names = Vec::new();
        assigned_names(body, shadowed, &mut names);
        let mut unwidened = Vec::new();
        for name in names {
            let Some(ty) = ctx.env.name(&name) else {
                continue;
            };
            let widened = self.widen_literals(ty);
            if widened != ty && !unwidened.iter().any(|(n, _)| *n == name) {
                unwidened.push((name, widened));
            }
        }
        if unwidened.is_empty() {
            return Ok(ctx.clone());
        }
        Ok(ctx.with_env(ctx.env.refine_types(&unwidened, &[], &[])))
    }

    /// `Specializations.widen_literals`.
    fn widen_literals(&mut self, ty: TypeId) -> TypeId {
        let steep = &self.builder.factory.steep;
        if steep.kind(ty) == steep.k.literal {
            return self.builder.literal_back_type(ty);
        }
        let kids = steep.kids(ty).to_vec();
        if kids.is_empty() {
            return ty;
        }
        let widened: Vec<TypeId> = kids.iter().map(|&k| self.widen_literals(k)).collect();
        if widened == kids {
            return ty;
        }
        let steep = &mut self.builder.factory.steep;
        let (kind, atom) = (steep.kind(ty), steep.atom(ty));
        let atom = steep.types.text(atom).to_string();
        if kind == steep.k.union {
            return steep.union(&widened);
        }
        steep.intern(kind, &atom, &widened)
    }
}

/// `StringMutation.block_parameter_names`.
fn block_parameter_names(params: &Tree) -> Vec<String> {
    let mut names = Vec::new();
    for child in &params.children {
        match child {
            Child::Sym(name) => names.push(String::from_utf8_lossy(name).into_owned()),
            Child::Node(node) => match node.kind {
                "arg" | "optarg" | "restarg" | "kwarg" | "kwoptarg" | "kwrestarg" | "blockarg"
                | "shadowarg" => {
                    if let Some(name) = sym(node.children.first()) {
                        names.push(name);
                    }
                }
                _ => names.extend(block_parameter_names(node)),
            },
            _ => {}
        }
    }
    names
}

/// `StringMutation.each_variable_call`: each call on a local or an ivar
/// in `node`, with whether it is given a block.
fn each_variable_call<'t>(
    node: &'t Tree,
    shadowed: &[String],
    _block: bool,
    out: &mut Vec<(&'t Tree, String, bool)>,
) {
    match node.kind {
        "def" | "defs" | "class" | "module" | "sclass" => return,
        "block" | "numblock" | "itblock" => {
            let Some(send) = node.node(0) else { return };
            yield_variable_call(send, shadowed, true, out);
            for child in nodes(send) {
                each_variable_call(child, shadowed, false, out);
            }
            if let Some(body) = node.node(2) {
                let mut inner = shadowed.to_vec();
                if let Some(params) = node.node(1) {
                    inner.extend(block_parameter_names(params));
                }
                each_variable_call(body, &inner, false, out);
            }
            return;
        }
        "send" | "csend" => yield_variable_call(node, shadowed, false, out),
        _ => {}
    }
    for child in nodes(node) {
        each_variable_call(child, shadowed, false, out);
    }
}

fn yield_variable_call<'t>(
    node: &'t Tree,
    shadowed: &[String],
    block: bool,
    out: &mut Vec<(&'t Tree, String, bool)>,
) {
    if node.kind != "send" && node.kind != "csend" {
        return;
    }
    let Some(receiver) = node.node(0) else { return };
    let Some(method_name) = sym(node.children.get(1)) else {
        return;
    };
    match receiver.kind {
        "lvar" => {
            if sym(receiver.children.first()).is_some_and(|n| !shadowed.contains(&n)) {
                out.push((receiver, method_name, block));
            }
        }
        "ivar" => out.push((receiver, method_name, block)),
        _ => {}
    }
}

/// `AssignedLiterals.assigned_names`.
fn assigned_names(node: &Tree, shadowed: &[String], names: &mut Vec<String>) {
    match node.kind {
        "def" | "defs" | "class" | "module" | "sclass" => return,
        "block" | "numblock" | "itblock" => {
            if let Some(send) = node.node(0) {
                assigned_names(send, shadowed, names);
            }
            if let Some(body) = node.node(2) {
                let mut inner = shadowed.to_vec();
                if let Some(params) = node.node(1) {
                    inner.extend(block_parameter_names(params));
                }
                assigned_names(body, &inner, names);
            }
            return;
        }
        "lvasgn" => {
            if let Some(name) = sym(node.children.first()) {
                if !shadowed.contains(&name) && !names.contains(&name) {
                    names.push(name);
                }
            }
        }
        _ => {}
    }
    for child in nodes(node) {
        assigned_names(child, shadowed, names);
    }
}

impl Construction<'_, '_> {
    /// `when :block`: `DefinedMethods.check` around `type_send`.
    pub(crate) fn synthesize_block_call(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let send = node.node(0).ok_or("block call")?;
        let params = node.node(1).ok_or("block params")?;
        if send.kind != "send" && send.kind != "csend" {
            return Err(format!("{UNSUPPORTED} a `{}` with a block", send.kind));
        }
        let define_method = sym(send.children.get(1)).as_deref() == Some("define_method");
        if define_method && ctx.method.is_none() {
            return Err(format!("{UNSUPPORTED} `DefinedMethods.check`"));
        }
        let block = BlockCall {
            node,
            params,
            body: node.node(2),
        };
        self.type_send_with(ctx, node, send, Some(block), hint)
    }
}

impl Construction<'_, '_> {
    /// `type_name`.
    fn type_name_of(&mut self, ty: TypeId) -> Option<String> {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.name_instance || kind == steep.k.singleton {
            return Some(steep.types.text(steep.atom(ty)).to_string());
        }
        if kind == steep.k.literal {
            let back = self.builder.literal_back_type(ty);
            return self.type_name_of(back);
        }
        if kind == steep.k.tuple {
            return Some("::Array".to_string());
        }
        if kind == steep.k.record {
            return Some("::Hash".to_string());
        }
        if kind == steep.k.proc {
            return Some("::Proc".to_string());
        }
        None
    }

    fn members_of(
        &mut self,
        ty: TypeId,
        f: fn(&mut Self, TypeId) -> Option<TypeId>,
    ) -> Option<Option<TypeId>> {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind != steep.k.union && kind != steep.k.intersection {
            return None;
        }
        let union = kind == steep.k.union;
        let mut members = Vec::new();
        for member in steep.kids(ty).to_vec() {
            match f(self, member) {
                Some(t) => members.push(t),
                None => return Some(None),
            }
        }
        let steep = &mut self.builder.factory.steep;
        Some(Some(if union {
            steep.union(&members)
        } else {
            steep.intersection(&members)
        }))
    }

    /// `singleton_type`.
    pub(crate) fn singleton_type_of(&mut self, ty: TypeId) -> Option<TypeId> {
        if let Some(result) = self.members_of(ty, Self::singleton_type_of) {
            return result;
        }
        let name = self.type_name_of(ty)?;
        let k = self.builder.factory.steep.k.singleton;
        Some(self.builder.factory.steep.intern(k, &name, &[]))
    }

    /// `instance_type`.
    pub(crate) fn instance_type_of(&mut self, ty: TypeId) -> Option<TypeId> {
        if let Some(result) = self.members_of(ty, Self::instance_type_of) {
            return result;
        }
        let name = self.type_name_of(ty)?;
        Some(self.builder.factory.instance_type(&name))
    }
}

impl Construction<'_, '_> {
    /// `implicit_block_reopen`: the class `X.class_eval do ... end` reopens.
    fn implicit_block_reopen(&mut self, block: &BlockCall<'_>) -> Res<Option<String>> {
        let send = block.node.node(0).ok_or("block call")?;
        if send.kind != "send" {
            return Ok(None);
        }
        let method_name = sym(send.children.get(1));
        if !matches!(method_name.as_deref(), Some("class_eval" | "module_eval"))
            || nodes(send).count() != 1
        {
            return Ok(None);
        }
        let Some(receiver) = send.node(0) else {
            return Ok(None);
        };
        let Some(ty) = self.typing.borrow().type_of(receiver) else {
            return Ok(None);
        };
        let steep = &self.builder.factory.steep;
        if steep.kind(ty) != steep.k.singleton {
            return Ok(None);
        }
        let name = steep.types.text(steep.atom(ty)).to_string();
        let builder = &mut self.builder.factory.builder;
        let Some(params) = builder.env().declared_params(&name) else {
            return Ok(None);
        };
        if !params.is_empty() {
            return Ok(None);
        }
        Ok(builder
            .build_instance(&Rc::from(name.as_str()))
            .ok()
            .map(|_| name))
    }
}

impl Construction<'_, '_> {
    /// `type_lambda`: a `lambda { ... }` block typed as the `Proc` it builds.
    pub(crate) fn type_lambda(
        &mut self,
        ctx: &Context,
        block: &BlockCall<'_>,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let annots = self.annotations_of(ctx, block.node)?;
        let params = BlockParams::from_node(block.params, &annots)?;
        let mut params_hint: Option<Params> = None;
        let mut return_hint: Option<TypeId> = None;
        let mut block_hint: Option<Block> = None;
        let mut self_hint: Option<TypeId> = None;
        if let Some(original) = hint {
            let hint = self
                .builder
                .factory
                .deep_expand_alias(original)?
                .unwrap_or(original);
            if !self.untyped(hint) {
                let mut members = Vec::new();
                flatten_union(&self.builder.factory.steep, hint, &mut members);
                let proc_instance = self.instance("::Proc");
                let mut instances = 0;
                let mut procs = Vec::new();
                for member in members {
                    if self.untyped(member)
                        || self.check_relation(ctx, member, proc_instance)?.failure()
                    {
                        continue;
                    }
                    let steep = &self.builder.factory.steep;
                    if steep.kind(member) == steep.k.name_instance
                        && steep.types.text(steep.atom(member)) == "::Proc"
                    {
                        instances += 1;
                    } else {
                        procs.push(member);
                    }
                }
                if instances > 0 && procs.is_empty() {
                } else if procs.len() == 1 {
                    let proc_type = self.builder.factory.steep.read_proc(procs[0]);
                    params_hint = proc_type.function.params.clone();
                    return_hint = Some(proc_type.function.return_type);
                    block_hint = proc_type.block.clone();
                    self_hint = proc_type.self_type;
                } else {
                    self.typing
                        .borrow_mut()
                        .add_error("Ruby::ProcHintIgnored", block.node);
                }
            }
        }
        let mut constr = self.for_block(
            ctx,
            block,
            &params,
            params_hint.as_ref(),
            block_hint.as_ref(),
            self_hint,
            false,
            return_hint,
            None,
        )?;
        for param in params.ordered() {
            constr = self
                .synthesize(&constr, unsafe { &*param.node }, param.ty, false)?
                .1;
        }
        if params.of(BlockParamKind::Block).any(|p| p.ty.is_some()) {
            return Err(format!(
                "{UNSUPPORTED} an annotated block parameter of a lambda"
            ));
        }
        let lambda_block = params
            .of(BlockParamKind::Block)
            .next()
            .and(block_hint.clone());
        let return_type = match block.body {
            Some(body) => {
                let ty = self.synthesize_block(&constr, block.node, Some(body), return_hint)?;
                let s = crate::types::Substitution {
                    dictionary: Vec::new(),
                    instance_type: None,
                    module_type: None,
                    self_type: Some(constr.self_type),
                };
                self.builder.factory.steep.apply(ty, &s)
            }
            None => self.base_of(|k| k.any),
        };
        let params_type = match params_hint {
            Some(hint) => hint,
            None => {
                let any = self.base_of(|k| k.any);
                let mut positionals = Vec::new();
                for param in params.ordered() {
                    match param.kind {
                        BlockParamKind::Leading => {
                            positionals.push((Pos::Required, param.ty.unwrap_or(any)))
                        }
                        BlockParamKind::Optional => {
                            positionals.push((Pos::Optional, param.ty.unwrap_or(any)))
                        }
                        _ => {}
                    }
                }
                if let Some(rest) = params.rest() {
                    let element = rest
                        .ty
                        .and_then(|t| {
                            let steep = &self.builder.factory.steep;
                            (steep.kind(t) == steep.k.name_instance
                                && steep.types.text(steep.atom(t)) == "::Array")
                                .then(|| steep.kids(t)[0])
                        })
                        .unwrap_or(any);
                    positionals.push((Pos::Rest, element));
                }
                Params {
                    positionals,
                    keywords: Default::default(),
                }
            }
        };
        let proc_type = self.builder.factory.steep.write_proc(&ProcType {
            function: crate::iface::Function {
                params: Some(params_type),
                return_type,
            },
            block: lambda_block,
            self_type: annots.self_type.or(self_hint),
        });
        self.typing.borrow_mut().add_typing(block.node, proc_type);
        Ok((proc_type, ctx.clone()))
    }
}

/// `Factory#flatten_union`.
pub(crate) fn flatten_union(steep: &crate::types::Steep, ty: TypeId, out: &mut Vec<TypeId>) {
    if steep.kind(ty) == steep.k.union {
        for &member in steep.kids(ty) {
            flatten_union(steep, member, out);
        }
    } else {
        out.push(ty);
    }
}

impl Construction<'_, '_> {
    pub(crate) fn atom_text(&self, ty: TypeId) -> String {
        let steep = &self.builder.factory.steep;
        steep.types.text(steep.atom(ty)).to_string()
    }
}
