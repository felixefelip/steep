//! Blocks: `TypeInference::BlockParams`, `for_block`, `synthesize_block`
//! and `type_block_without_hint`, and the fork layers a block call reaches,
//! ported or answered `unsupported` where they would act.

use std::rc::Rc;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{Construction, Context, Pair, Reopened, UNSUPPORTED};
use crate::defs::SPECIAL_LVAR_NAMES;
use crate::iface::{Block, Params, Pos, ProcType};
use crate::literal_method_registry::ITERATION;
use crate::local_assignments::{nodes, sym};
use crate::supers::is_super;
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
    /// A `MultipleParam`'s parameters: `|(a, (b, c))|`.
    pub inner: Option<Rc<Vec<BlockParam>>>,
    /// A `MultipleParam`'s `type`: the tuple of its parameters' annotated
    /// types, where every one has one.
    pub tuple_types: Option<Vec<TypeId>>,
}

impl BlockParam {
    /// `each_param`: the parameter itself, or every one a destructuring
    /// holds, however deeply.
    pub(crate) fn singles(&self) -> Vec<BlockParam> {
        match &self.inner {
            Some(inner) => inner.iter().flat_map(|p| p.singles()).collect(),
            None => vec![self.clone()],
        }
    }

    fn multiple(
        node: &Tree,
        annots: &crate::annotations::Annots,
        kind: BlockParamKind,
    ) -> Res<BlockParam> {
        let mut inner = Vec::new();
        for child in nodes(node) {
            if child.kind == "mlhs" {
                inner.push(BlockParam::multiple(
                    child,
                    annots,
                    BlockParamKind::Leading,
                )?);
                continue;
            }
            let var = sym(child.children.first()).ok_or("a destructured parameter's name")?;
            inner.push(BlockParam {
                ty: annots.var(&var),
                var: Some(Rc::from(var.as_str())),
                node: child,
                kind: BlockParamKind::Leading,
                inner: None,
                tuple_types: None,
            });
        }
        let types: Option<Vec<TypeId>> = inner.iter().map(|p| p.ty).collect();
        Ok(BlockParam {
            var: None,
            ty: None,
            node,
            kind,
            inner: Some(Rc::new(inner)),
            tuple_types: None,
        }
        .with_tuple_type(types))
    }

    fn with_tuple_type(mut self, types: Option<Vec<TypeId>>) -> BlockParam {
        self.tuple_types = types;
        self
    }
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
                params.push(BlockParam::multiple(arg, annots, default)?);
                continue;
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
                _ => continue,
            };
            params.push(BlockParam {
                ty: var.as_deref().and_then(|v| annots.var(v)),
                var: var.map(|v| Rc::from(v.as_str())),
                node: arg,
                kind,
                inner: None,
                tuple_types: None,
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
                    if param.inner.is_some() {
                        let mut found = Vec::new();
                        self.mlhs_params_env(ctx, &param, unsafe { &*param.node }, ty, &mut found)?;
                        for (var, ty) in found {
                            put(var, ty);
                        }
                    } else if let Some(var) = param.var {
                        put(var, ty);
                    }
                }
            }
            None => {
                for param in params.ordered().iter().flat_map(|p| p.singles()) {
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
                let result = if vars {
                    crate::subtyping::R::Success
                } else {
                    self.check_relation(ctx, outer, *inner)?
                };
                if result.failure() {
                    let header = format!(
                        "Type annotation about `{name}` is incompatible since {} <: {} doesn't hold",
                        self.type_s(outer),
                        self.type_s(*inner)
                    );
                    let note = self.says_failing(header, &result);
                    self.typing.borrow_mut().add_noted_error(
                        "Ruby::IncompatibleAnnotation",
                        body,
                        note,
                    );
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
        let mut reopened_modules = Vec::new();
        if let Some(names) = &annots.implements {
            let mut modules = Vec::new();
            for implements in names {
                modules.push(self.implemented_module(ctx, implements)?);
            }
            let mut modules = modules.into_iter();
            if let Some(first) = modules.next() {
                module.instance_type = Some(first.instance_type);
                module.module_type = Some(first.module_type);
                module.class_name = Some(first.name.clone());
                module.instance_definition = Some((first.name.clone(), first.singleton));
                module.implement_name = Some((first.name.clone(), first.singleton));
                module.module_definition = (!first.singleton).then_some(first.name);
                module.defined = Default::default();
                self_type = first.module_type;
            }
            reopened_modules = modules.collect();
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
        let mut annotated_methods = module.annotated_methods.to_vec();
        for (name, ty) in &annots.methods {
            match annotated_methods
                .iter_mut()
                .find(|(known, _)| known == name)
            {
                Some(slot) => slot.1 = *ty,
                None => annotated_methods.push((name.clone(), *ty)),
            }
        }
        Ok(Context {
            env: Rc::new(env),
            self_type,
            annotated_methods: Rc::from(annotated_methods),
            block_body_type: annots.block_type,
            reopened_modules: Rc::from(reopened_modules),
            break_context: Some((break_type.unwrap_or(any), Some(next_type.unwrap_or(any)))),
            ..module
        })
    }

    /// `default_module_context` of a module an `@implements` names.
    fn implemented_module(
        &mut self,
        ctx: &Context,
        implements: &crate::annotation::ImplementsModule,
    ) -> Res<Reopened> {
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
        if implements.singleton {
            self.builder.factory.builder.build_singleton(&name)?;
            let is_module = self.builder.factory.builder.env().is_module(&name);
            let steep = &mut self.builder.factory.steep;
            let module_type = if is_module { "::Module" } else { "::Class" };
            return Ok(Reopened {
                instance_type: steep.intern(steep.k.singleton, &name, &[]),
                module_type: steep.intern(steep.k.name_instance, module_type, &[]),
                name,
                singleton: true,
            });
        }
        self.builder.factory.builder.build_instance(&name)?;
        let steep = &mut self.builder.factory.steep;
        Ok(Reopened {
            instance_type: steep.intern(steep.k.name_instance, &name, &args),
            module_type: steep.intern(steep.k.singleton, &name, &[]),
            name,
            singleton: false,
        })
    }

    /// `check_reopened_modules`: the block body checked again against each
    /// module the `@implements` names beyond the first, each run in a layer
    /// that is dropped but for the errors the earlier runs did not report.
    pub(crate) fn check_reopened_modules(
        &mut self,
        ctx: &Context,
        body: &Tree,
        hint: Option<TypeId>,
    ) -> Res<()> {
        if ctx.reopened_modules.is_empty() {
            return Ok(());
        }
        let signature = |error: &crate::construction::Error| {
            // SAFETY: every error node is a node of the tree being checked or
            // one the typing keeps.
            let node = error.node.map(|n| unsafe { &*n });
            let begin = node
                .and_then(|n| n.loc.as_ref()?.expression)
                .map(|r| r.begin);
            let header = crate::diagnostics::header(error.class, node, error.note.as_deref());
            (error.class, begin, header)
        };
        let mut reported: Vec<_> = self
            .typing
            .borrow()
            .current_errors()
            .iter()
            .map(signature)
            .collect();
        let bound_self = ctx.module_type == Some(ctx.self_type);
        for reopened in ctx.reopened_modules.iter() {
            let mut constr = ctx.clone();
            constr.instance_type = Some(reopened.instance_type);
            constr.module_type = Some(reopened.module_type);
            constr.class_name = Some(reopened.name.clone());
            constr.instance_definition = Some((reopened.name.clone(), reopened.singleton));
            constr.implement_name = Some((reopened.name.clone(), reopened.singleton));
            constr.module_definition = (!reopened.singleton).then(|| reopened.name.clone());
            constr.defined = Default::default();
            if bound_self {
                constr.self_type = reopened.module_type;
            }
            self.typing.borrow_mut().new_child();
            let checked = self.synthesize(&constr, body, hint, false);
            let layer = self.typing.borrow_mut().take_child();
            checked?;
            for error in layer.into_errors() {
                let key = signature(&error);
                if !reported.contains(&key) {
                    reported.push(key);
                    self.typing.borrow_mut().push_error(error);
                }
            }
        }
        Ok(())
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
        let (mut body_type, after) =
            self.synthesize(ctx, body, ctx.block_body_type.or(hint), false)?;
        self.check_reopened_modules(ctx, body, ctx.block_body_type.or(hint))?;
        self.typing
            .borrow_mut()
            .set_cursor_after(body, node, &after);
        self.typing
            .borrow_mut()
            .add_block_exit(node, after.env.clone());
        if let Some(annotated) = ctx.block_body_type {
            let result = self.check_relation(ctx, body_type, annotated)?;
            if result.failure() {
                let note = self.mismatch(
                    "Ruby::BlockBodyTypeMismatch",
                    node,
                    annotated,
                    body_type,
                    None,
                    &result,
                );
                self.typing
                    .borrow_mut()
                    .add_noted_error("Ruby::BlockBodyTypeMismatch", node, note);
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
        self.typing
            .borrow_mut()
            .set_body_cursor(block.node, &constr);
        for param in params.ordered().iter().flat_map(|p| p.singles()) {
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
        errors: &mut Vec<crate::construction::Pending>,
    ) -> Res<(TypeId, Context)> {
        let annots = self.annotations_of(ctx, block.node)?;
        let params = BlockParams::from_node(block.params, &annots)?;
        self.fork_block_layers(ctx, block)?;
        let Some(method_block) = method_type.block.clone() else {
            if method_type.function.params.is_some() {
                self.type_block_without_hint(ctx, block)?;
                if !block.node.node(0).is_some_and(is_super) {
                    errors.push(("Ruby::UnexpectedBlockGiven", node as *const Tree, None));
                }
                *method_type = self.eliminate_vars(method_type, type_param_names);
            } else if block.body.is_some() {
                self.type_block_without_hint(ctx, block)?;
            }
            return Ok((method_type.function.return_type, ctx.clone()));
        };

        let mut hinted = None;
        if let Some(hint) = hint {
            let declared = method_type.clone();
            let fvs = self.var_names(declared.function.return_type);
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
                        hinted = Some(declared);
                    }
                }
            }
        }
        let method_block = method_type.block.clone().unwrap_or(method_block);
        let param_hint = self.default_block_params(
            ctx,
            block,
            receiver_type,
            method_block.function.params.as_ref(),
        )?;
        let pairs = self.zip_block_params(&params, method_block.function.params.as_ref(), None)?;
        if method_block.self_type.is_some() {
            self.typing.borrow_mut().add_rebinding(block.node);
        }
        let mut block_constr = self.for_block(
            ctx,
            block,
            &params,
            param_hint
                .as_ref()
                .or(method_block.function.params.as_ref()),
            None,
            method_block.self_type,
            true,
            Some(method_block.function.return_type),
            Some(method_type.function.return_type),
        )?;
        self.typing.borrow_mut().new_child();
        self.typing
            .borrow_mut()
            .set_body_cursor(block.node, &block_constr);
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
        let (mut return_type, body_type) = result?;
        let constr;
        if let Some(body_type) = body_type {
            if let Some(narrowed) =
                self.narrower_than_hint(ctx, block, hinted.as_ref(), body_type, return_type)?
            {
                return_type = narrowed;
            }
            if let Some(break_type) = annots.break_type {
                return_type = self.builder.factory.steep.union(&[break_type, return_type]);
            }
            self.typing.borrow_mut().merge(layer);
            let intrinsic = self.iteration_intrinsic(overload, method_name);
            let block_type_hint = method_type
                .block
                .as_ref()
                .map(|b| b.function.return_type)
                .ok_or("a method block")?;
            let (after, iterated) = self.iterate_block(
                ctx,
                &block_constr,
                block,
                &params,
                receiver_type,
                intrinsic,
                block_type_hint,
            )?;
            constr = after;
            if let Some(iterated) = iterated {
                let rewritten = intrinsic.is_some_and(|i| i.rewritten(node, errors));
                if rewritten
                    || (errors.is_empty()
                        && self.check_relation(ctx, iterated, return_type)?.success())
                {
                    let mut typing = self.typing.borrow_mut();
                    typing.add_nominal(node, return_type);
                    typing.add_vouched(node, iterated);
                    return_type = iterated;
                }
            }
        } else {
            self.type_block_without_hint(ctx, block)?;
            *method_type = self.eliminate_vars(method_type, type_param_names);
            return Ok((method_type.function.return_type, ctx.clone()));
        }
        Ok((return_type, constr))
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
        errors: &mut Vec<crate::construction::Pending>,
    ) -> Res<(TypeId, Option<TypeId>)> {
        for (param, ty) in pairs {
            for single in param.singles() {
                *block_constr = self
                    .synthesize(
                        block_constr,
                        unsafe { &*single.node },
                        single.ty.or(Some(*ty)),
                        false,
                    )?
                    .1;
                if let Some(annotated) = single.ty {
                    let result = self.check_relation_with(ctx, *ty, annotated, constraints)?;
                    if result.failure() {
                        // SAFETY: a parameter's node is a node of the tree being checked.
                        let note = self.mismatch(
                            "Ruby::IncompatibleAssignment",
                            unsafe { &*single.node },
                            annotated,
                            *ty,
                            None,
                            &result,
                        );
                        errors.push(("Ruby::IncompatibleAssignment", single.node, Some(note)));
                    }
                }
            }
            if param.inner.is_some() {
                self.typing
                    .borrow_mut()
                    .add_typing(unsafe { &*param.node }, *ty);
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
            return Ok((method_type.function.return_type, None));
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
            let note = self.mismatch(
                "Ruby::BlockBodyTypeMismatch",
                node,
                method_block.function.return_type,
                body_type,
                None,
                &result,
            );
            errors.push((
                "Ruby::BlockBodyTypeMismatch",
                node as *const Tree,
                Some(note),
            ));
            *method_type = self.eliminate_vars(method_type, type_param_names);
        }
        Ok((method_type.function.return_type, Some(body_type)))
    }

    /// What a call answers where the hint fixed the type its block returns
    /// ahead of the block, and the block returns a narrower one. The hint of
    /// a specialized body is the declaration of every call of the method.
    fn narrower_than_hint(
        &mut self,
        ctx: &Context,
        block: &BlockCall<'_>,
        hinted: Option<&crate::iface::MethodType>,
        body_type: TypeId,
        return_type: TypeId,
    ) -> Res<Option<TypeId>> {
        let Some(declared) = hinted else {
            return Ok(None);
        };
        let specialized = ctx
            .method
            .as_ref()
            .is_some_and(|method| self.specialization_arguments(method.def_node()).is_some());
        if !specialized || block.body.is_some_and(crate::yields::jumps) {
            return Ok(None);
        }
        let returned = declared.block.as_ref().map(|b| b.function.return_type);
        let steep = &self.builder.factory.steep;
        let Some(returned) = returned.filter(|&ty| steep.kind(ty) == steep.k.var) else {
            return Ok(None);
        };
        if steep.mentions_untyped(body_type)
            || self.var_names(declared.function.return_type) != self.var_names(returned)
        {
            return Ok(None);
        }
        let substitution = crate::types::Substitution {
            dictionary: vec![(self.var_names(returned)[0], body_type)],
            ..crate::types::Substitution::default()
        };
        let narrowed = self
            .builder
            .factory
            .steep
            .apply(declared.function.return_type, &substitution);
        Ok(self
            .check_relation(ctx, narrowed, return_type)?
            .success()
            .then_some(narrowed))
    }

    fn var_names(&self, ty: TypeId) -> Vec<steep_types::Symbol> {
        let mut out = Vec::new();
        crate::send::free_var_names(&self.builder.factory.steep, ty, &mut out);
        out
    }

    /// `iteration_intrinsic`: the entry of `IterationIntrinsics` a block
    /// call resolved to.
    pub(crate) fn iteration_intrinsic(
        &self,
        overload: &crate::shape::Overload,
        method_name: &str,
    ) -> Option<crate::iterations::Intrinsic> {
        let mut keys: Vec<String> = Vec::new();
        for name in crate::send::decl_names(overload, method_name) {
            let key = if name.starts_with("::") {
                name
            } else {
                format!("::{name}")
            };
            if !keys.contains(&key) {
                keys.push(key);
            }
        }
        match keys.as_slice() {
            [key] if self.registry.entry_open(ITERATION, key) => crate::iterations::intrinsic(key),
            _ => None,
        }
    }

    /// `HashMutation.default_block_params`: a `Hash.new` block's params,
    /// with the key read as the keys the hash's reads pass.
    fn default_block_params(
        &mut self,
        ctx: &Context,
        block: &BlockCall<'_>,
        receiver_type: TypeId,
        params: Option<&Params>,
    ) -> Res<Option<Params>> {
        let Some(params) = params else {
            return Ok(None);
        };
        let two_required = params.positionals.len() == 2
            && params
                .positionals
                .iter()
                .all(|(pos, _)| *pos == Pos::Required)
            && params.keywords == Default::default();
        if !two_required || block.node.kind != "block" {
            return Ok(None);
        }
        let send = block.node.node(0).ok_or("block call")?;
        let steep = &self.builder.factory.steep;
        let fresh_hash = send.kind == "send"
            && sym(send.children.get(1)).as_deref() == Some("new")
            && steep.kind(receiver_type) == steep.k.singleton
            && steep.types.text(steep.atom(receiver_type)) == "::Hash";
        if !fresh_hash || reads_own_hash(block.node) {
            return Ok(None);
        }
        let keys = match self.default_block_keys(ctx, block.node)? {
            Some(keys) => keys,
            None => match self.ivar_read_keys(ctx, block.node)? {
                Some(keys) => keys,
                None => return Ok(None),
            },
        };
        let key = self.builder.factory.steep.union(&keys);
        if self
            .check_relation(ctx, key, params.positionals[1].1)?
            .failure()
        {
            return Ok(None);
        }
        Ok(Some(Params {
            positionals: vec![
                (Pos::Required, params.positionals[0].1),
                (Pos::Required, key),
            ],
            keywords: Default::default(),
        }))
    }

    /// `HashMutation.default_block_keys`.
    fn default_block_keys(&mut self, ctx: &Context, node: &Tree) -> Res<Option<Vec<TypeId>>> {
        let Some(method) = ctx.method.clone() else {
            return Ok(None);
        };
        let analyses = self.analyses(&method);
        let Some(name) = analyses.held_locals.held_name(node) else {
            return Ok(None);
        };
        let def_node = method.def_node();
        let body = if def_node.kind == "defs" {
            def_node.node(3)
        } else {
            def_node.node(2)
        };
        let mut parents = Vec::new();
        each_mention(body, name, None, &mut parents);
        let mut keys = Vec::new();
        for parent in parents {
            let keyed = parent.is_some_and(|parent| {
                parent.kind == "send"
                    && parent.node(0).is_some_and(|r| {
                        r.kind == "lvar" && sym(r.children.first()).as_deref() == Some(name)
                    })
                    && sym(parent.children.get(1))
                        .is_some_and(|m| KEYED_MENTIONS.contains(&m.as_str()))
            });
            if !keyed {
                return Ok(None);
            }
            let parent = parent.ok_or("keyed mention")?;
            if sym(parent.children.get(1)).as_deref() != Some("[]") {
                continue;
            }
            match self.read_key_type(ctx, def_node, &analyses.reassigned, &parent.children[2..]) {
                Some(key) => keys.push(key),
                None => return Ok(None),
            }
        }
        Ok((!keys.is_empty()).then_some(keys))
    }

    /// `HashMutation.read_key_type`.
    fn read_key_type(
        &mut self,
        ctx: &Context,
        def_node: &Tree,
        reassigned: &steep_types::collections::HashSet<String>,
        arguments: &[Child],
    ) -> Option<TypeId> {
        let [Child::Node(key)] = arguments else {
            return None;
        };
        if let Some(atom) = crate::construction::literal_atom(key) {
            let k = self.builder.factory.steep.k.literal;
            return Some(self.builder.factory.steep.intern(k, &atom, &[]));
        }
        let name = sym(key.children.first())?;
        if key.kind != "lvar" || !is_parameter(def_node, &name) || reassigned.contains(&name) {
            return None;
        }
        ctx.env.name(&name)
    }

    /// `HashMutation::IvarReadKeys.of`: the keys every read of the hash
    /// the block's ivar holds may hand it, by any method an object holding
    /// it may run.
    fn ivar_read_keys(&mut self, ctx: &Context, node: &Tree) -> Res<Option<Vec<TypeId>>> {
        let self_type = ctx.self_type();
        if !self.is_kind(self_type, |k| k.name_instance) {
            return Ok(None);
        }
        let Some(method) = ctx.method.clone() else {
            return Ok(None);
        };
        let held = self.held_ivars(ctx, &method)?;
        let Some(ivar) = held.held_name(node).map(str::to_string) else {
            return Ok(None);
        };
        let steep = &self.builder.factory.steep;
        let name = steep.types.text(steep.atom(self_type)).to_string();
        let Some(owners) = self.read_key_owners(&name) else {
            return Ok(None);
        };
        let mut keys = Vec::new();
        for owner in owners {
            let bodies = self.bindings.borrow().possible_bodies(&owner);
            for (method_name, bodies) in bodies {
                for body in bodies {
                    match self.body_read_keys(&owner, method_name.as_str(), body.as_ref(), &ivar) {
                        Some(found) => keys.extend(found),
                        None => return Ok(None),
                    }
                }
            }
        }
        Ok((!keys.is_empty()).then_some(keys))
    }

    /// `IvarReadKeys.owners`: every module whose methods an object of
    /// `name`, or of a class below it, may run.
    fn read_key_owners(&mut self, name: &str) -> Option<Vec<String>> {
        let below = self.descendants.descendants(name, 50)?;
        let mut owners: Vec<String> = Vec::new();
        for class in std::iter::once(name.to_string()).chain(below.iter().map(|n| n.to_string())) {
            for (ancestor, _) in self.builder.factory.builder.ancestor_chain(&class, false)? {
                let ancestor = ancestor.to_string();
                if !owners.contains(&ancestor) {
                    owners.push(ancestor);
                }
            }
        }
        Some(owners)
    }

    /// `IvarReadKeys.body_keys`.
    fn body_read_keys(
        &mut self,
        owner: &str,
        method_name: &str,
        body: Option<&crate::constructor_bindings::Body>,
        ivar: &str,
    ) -> Option<Vec<TypeId>> {
        let body = body?;
        if body.returns.as_ref().is_some_and(|r| r.as_str() == ivar)
            || body.handed.iter().any(|h| h.as_str() == ivar)
        {
            return None;
        }
        let mut keys = Vec::new();
        let uses = body
            .ivar_uses
            .iter()
            .find(|(name, _)| name.as_str() == ivar);
        for usage in uses.map_or(&[][..], |(_, uses)| uses.as_slice()) {
            let kind = usage.kind.as_ref().map_or("", |k| k.as_str());
            let called = usage.called.as_ref().map_or("", |c| c.as_str());
            let keyed = !matches!(kind, "escape" | "yielded")
                && usage.element_calls.is_empty()
                && usage.forwarded_by.is_none()
                && usage.handed.is_none()
                && KEYED_MENTIONS.contains(&called);
            if !keyed {
                return None;
            }
            if called != "[]" {
                continue;
            }
            keys.push(self.ivar_read_key(owner, method_name, usage)?);
        }
        Some(keys)
    }

    /// `IvarReadKeys.key_type`: a literal key, or the parameter it names as
    /// the method declares it.
    fn ivar_read_key(
        &mut self,
        owner: &str,
        method_name: &str,
        usage: &crate::constructor_bindings::Use,
    ) -> Option<TypeId> {
        if let Some(key) = &usage.key {
            let atom = format!("y:{}", crate::literal::escape(key.as_str().as_bytes()));
            let k = self.builder.factory.steep.k.literal;
            return Some(self.builder.factory.steep.intern(k, &atom, &[]));
        }
        let index = usage.key_param?;
        let definition = self
            .builder
            .factory
            .builder
            .build_instance(&owner.into())
            .ok()?;
        let method = definition.method_rc(method_name)?;
        let mut types = Vec::new();
        for def in method.defs() {
            let method_type = self.builder.factory.method_type(def.ty());
            types.push(self.positional_param(method_type, index)?);
        }
        Some(self.builder.factory.steep.union(&types))
    }

    /// `[*params.required, *params.optional][index]` of a method type.
    fn positional_param(&mut self, method_type: TypeId, index: usize) -> Option<TypeId> {
        let steep = &mut self.builder.factory.steep;
        let at = steep.method_type_params(method_type).len();
        let function = steep.read_function(steep.kids(method_type)[at]);
        let params = function.params?;
        params
            .positionals
            .iter()
            .take_while(|(pos, _)| *pos != Pos::Rest)
            .nth(index)
            .map(|(_, ty)| *ty)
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
        let mut ctx = ctx.clone();
        let mut mutated: Vec<(String, TypeId)> = Vec::new();
        for (receiver, method_name, given_block) in &calls {
            let Some(name) = sym(receiver.children.first()) else {
                continue;
            };
            let Some(ty) = ctx.env.name(&name) else {
                continue;
            };
            let widened = self.widen_string(ty);
            if widened == ty || self.string_preserved(&ctx, method_name, *given_block)? {
                continue;
            }
            let env = if receiver.kind == "lvar" {
                if !mutated.iter().any(|(n, _)| *n == name) {
                    mutated.push((name.clone(), ty));
                }
                ctx.env.refine_types(&[(name, widened)], &[], &[])
            } else {
                ctx.env.refine_types(&[], &[(name, widened)], &[])
            };
            ctx = ctx.with_env(env);
        }
        if !mutated.is_empty() {
            self.typing.borrow_mut().add_unwidened(body, mutated);
        }
        ctx = self.widen_written_in(ctx, body, &calls);
        let mut names = Vec::new();
        assigned_names(body, shadowed, &mut names);
        let mut unwidened = Vec::new();
        let mut widened_types = Vec::new();
        for name in names {
            let Some(ty) = ctx.env.name(&name) else {
                continue;
            };
            let widened = self.widen_literals(ty);
            if widened != ty && !unwidened.iter().any(|(n, _)| *n == name) {
                unwidened.push((name.clone(), ty));
                widened_types.push((name, widened));
            }
        }
        if unwidened.is_empty() {
            return Ok(ctx);
        }
        self.typing.borrow_mut().add_unwidened(body, unwidened);
        Ok(ctx.with_env(ctx.env.refine_types(&widened_types, &[], &[])))
    }

    /// `HashMutation.widen_written_in`: an ivar holding a record that the
    /// body writes into enters it holding the hash it declares, the record
    /// kept as `unwidened`, and a local linked to it (`LinkedIvar`) the
    /// unknown hash.
    fn widen_written_in(
        &mut self,
        ctx: Context,
        body: &Tree,
        calls: &[(&Tree, String, bool)],
    ) -> Context {
        let mut unwidened: Vec<(String, TypeId)> = Vec::new();
        for (receiver, method_name, _) in calls {
            if !matches!(receiver.kind, "ivar" | "lvar")
                || !crate::object_states::WRITES.contains(&format!("::Hash#{method_name}").as_str())
            {
                continue;
            }
            let Some(name) = sym(receiver.children.first()) else {
                continue;
            };
            let ivar = if receiver.kind == "ivar" {
                name
            } else {
                match self.linked_ivar_of(&ctx, &name) {
                    Some(ivar) => ivar,
                    None => continue,
                }
            };
            let Some(record) = ctx.env.ivars.get(&ivar).copied() else {
                continue;
            };
            if !self.is_kind(record, |k| k.record) {
                continue;
            }
            if !unwidened.iter().any(|(n, _)| *n == ivar) {
                unwidened.push((ivar.clone(), record));
            }
            if let Some(local) = self.linked_local_of(&ctx, &ivar) {
                if ctx.env.name(&local) == Some(record)
                    && !unwidened.iter().any(|(n, _)| *n == local)
                {
                    unwidened.push((local, record));
                }
            }
        }
        if unwidened.is_empty() {
            return ctx;
        }
        self.typing
            .borrow_mut()
            .add_unwidened(body, unwidened.clone());
        let unknown = self.untyped_hash();
        let (ivars, locals): (Vec<_>, Vec<_>) = unwidened
            .into_iter()
            .partition(|(name, _)| name.starts_with('@'));
        let declared: Vec<(String, TypeId)> = ivars
            .into_iter()
            .map(|(ivar, _)| {
                let ty = self.declared_hash(&ctx, &ivar);
                (ivar, ty)
            })
            .collect();
        let locals: Vec<(String, TypeId)> = locals
            .into_iter()
            .map(|(name, _)| (name, unknown))
            .collect();
        let env = ctx.env.refine_types(&locals, &declared, &[]);
        ctx.with_env(env)
    }

    /// `Specializations.widen_literals`.
    pub(crate) fn widen_literals(&mut self, ty: TypeId) -> TypeId {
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

const KEYED_MENTIONS: &[&str] = &[
    "[]", "[]=", "store", "key?", "has_key?", "include?", "member?",
];

/// `HashMutation.reads_own_hash?`: whether the block's body mentions its
/// first parameter, the hash.
fn reads_own_hash(block: &Tree) -> bool {
    let hash = block
        .node(1)
        .and_then(|args| args.node(0))
        .and_then(|first| sym(first.children.first()));
    let Some(hash) = hash else { return false };
    let mut parents = Vec::new();
    each_mention(block.node(2), &hash, None, &mut parents);
    !parents.is_empty()
}

/// `HashMutation.each_mention`: the parent of each read of the local `name`.
fn each_mention<'t>(
    node: Option<&'t Tree>,
    name: &str,
    parent: Option<&'t Tree>,
    out: &mut Vec<Option<&'t Tree>>,
) {
    let Some(node) = node else { return };
    if node.kind == "lvar" && sym(node.children.first()).as_deref() == Some(name) {
        out.push(parent);
    }
    for child in nodes(node) {
        each_mention(Some(child), name, Some(node), out);
    }
}

/// `HashMutation.parameter?`.
fn is_parameter(def_node: &Tree, name: &str) -> bool {
    let args = if def_node.kind == "defs" {
        def_node.node(2)
    } else {
        def_node.node(1)
    };
    args.is_some_and(|args| {
        nodes(args).any(|arg| {
            matches!(arg.kind, "arg" | "optarg")
                && sym(arg.children.first()).as_deref() == Some(name)
        })
    })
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
        if send.kind == "lambda" {
            let block = BlockCall {
                node,
                params,
                body: node.node(2),
            };
            return self.type_lambda(ctx, &block, hint);
        }
        if send.kind != "send" && send.kind != "csend" && !is_super(send) {
            return Err(format!("{UNSUPPORTED} a `{}` with a block", send.kind));
        }
        let define_method = sym(send.children.get(1)).as_deref() == Some("define_method");
        if define_method && ctx.method.is_none() {
            if let Some((name, singleton)) = crate::collector::defined_literal(node) {
                if let Some(pair) = self.check_defined(ctx, node, &name, singleton)? {
                    return Ok(pair);
                }
                let block = BlockCall {
                    node,
                    params,
                    body: node.node(2),
                };
                return self.type_send_with(ctx, node, send, Some(block), hint);
            }
        }
        let block = BlockCall {
            node,
            params,
            body: node.node(2),
        };
        let pair = self.type_send_with(ctx, node, send, Some(block), hint)?;
        self.harvested_check(ctx, node, pair)
    }

    /// `:numblock` and `:itblock`: a block call with the parameters its
    /// body names (`_1`…, `it`).
    pub(crate) fn synthesize_implicit_params_block(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let send = node.node(0).ok_or("block call")?;
        let made = |kind: &'static str, name: String| Tree {
            kind,
            children: vec![Child::Sym(name.into_bytes())],
            loc: None,
        };
        let args: Vec<Child> = if node.kind == "itblock" {
            vec![Child::Node(made("procarg0", "it".to_string()))]
        } else {
            let count: usize = match node.children.get(1) {
                Some(Child::Int(count)) => count.parse().map_err(|_| "numblock count")?,
                _ => return Err("numblock count".to_string()),
            };
            if count == 1 {
                vec![Child::Node(made("procarg0", "_1".to_string()))]
            } else {
                (1..=count)
                    .map(|i| Child::Node(made("arg", format!("_{i}"))))
                    .collect()
            }
        };
        let params = Box::new(Tree {
            kind: "args",
            children: args,
            loc: None,
        });
        let block = BlockCall {
            node,
            params: &params,
            body: node.node(2),
        };
        let result = if send.kind == "lambda" {
            self.type_lambda(ctx, &block, hint)
        } else if send.kind == "send" || send.kind == "csend" || is_super(send) {
            self.type_send_with(ctx, node, send, Some(block), hint)
        } else {
            Err(format!("{UNSUPPORTED} a `{}` with a block", send.kind))
        };
        self.typing.borrow_mut().keep(params);
        result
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
        if steep.is_proc(ty) {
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
    /// The block a lambda takes, as its `&block` is annotated: a proc, or an
    /// optional one.
    fn annotated_block(&mut self, node: &Tree, ty: TypeId) -> Res<Block> {
        let expanded = self.builder.factory.deep_expand_alias(ty)?.unwrap_or(ty);
        let steep = &self.builder.factory.steep;
        let (proc, optional) = if steep.is_proc(expanded) {
            (Some(expanded), false)
        } else {
            let members = steep.kids(expanded);
            let nilable = steep.kind(expanded) == steep.k.union
                && members.len() == 2
                && members.iter().any(|&t| steep.kind(t) == steep.k.nil);
            let proc = members.iter().copied().find(|&t| steep.is_proc(t));
            (proc.filter(|_| nilable), true)
        };
        if let Some(proc) = proc {
            let proc = steep.read_proc(proc);
            return Ok(Block {
                function: proc.function,
                optional,
                self_type: proc.self_type,
            });
        }
        let note = crate::construction::Note::says(format!(
            "Proc type is expected but `{}` is specified",
            self.type_s(ty)
        ));
        self.typing
            .borrow_mut()
            .add_noted_error("Ruby::ProcTypeExpected", node, note);
        Ok(Block {
            function: crate::iface::Function {
                params: Some(Params::default()),
                return_type: self.base_of(|k| k.any),
            },
            optional: false,
            self_type: None,
        })
    }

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
                    let note = crate::construction::Note::says(format!(
                        "The type hint given to the block is ignored: `{}`",
                        self.type_s(original)
                    ));
                    self.typing.borrow_mut().add_noted_error(
                        "Ruby::ProcHintIgnored",
                        block.node,
                        note,
                    );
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
        self.typing
            .borrow_mut()
            .set_body_cursor(block.node, &constr);
        for param in params.ordered().iter().flat_map(|p| p.singles()) {
            constr = self
                .synthesize(&constr, unsafe { &*param.node }, param.ty, false)?
                .1;
        }
        let lambda_block = match params.of(BlockParamKind::Block).next() {
            Some(param) => match param.ty {
                Some(ty) => Some(self.annotated_block(unsafe { &*param.node }, ty)?),
                None => block_hint.clone(),
            },
            None => None,
        };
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
                            let ty = match &param.tuple_types {
                                Some(types) => {
                                    let k = self.builder.factory.steep.k.tuple;
                                    Some(self.builder.factory.steep.intern(k, "", types))
                                }
                                None => param.ty,
                            };
                            positionals.push((Pos::Required, ty.unwrap_or(any)))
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

impl Construction<'_, '_> {
    /// `set_up_block_mlhs_params_env`: the locals a destructuring parameter
    /// binds, from the value its position is handed.
    fn mlhs_params_env(
        &mut self,
        ctx: &Context,
        param: &BlockParam,
        node: &Tree,
        ty: TypeId,
        found: &mut Vec<(Rc<str>, TypeId)>,
    ) -> Res<()> {
        let Some(arrayish) = self.try_convert_to_array(ctx, ty)? else {
            let mut stack: Vec<&Tree> = nodes(node).collect();
            let annotated: Vec<BlockParam> = param.singles();
            let any = self.base_of(|k| k.any);
            while let Some(n) = stack.pop() {
                if n.kind == "arg" {
                    if let Some(name) = sym(n.children.first()) {
                        let ty = annotated
                            .iter()
                            .find(|p| p.var.as_deref() == Some(name.as_str()))
                            .and_then(|p| p.ty)
                            .unwrap_or(any);
                        found.push((Rc::from(name.as_str()), ty));
                    }
                }
                stack.extend(nodes(n));
            }
            return Ok(());
        };
        let leading = nodes(node).take_while(|n| n.kind != "splat").count();
        let assignments =
            crate::logic::expand_assignments(&mut self.builder.factory.steep, node, arrayish)
                .ok_or("a type expected to be array-ish")?;
        for (target, ty) in assignments.into_iter().take(leading) {
            if target.kind == "arg" {
                if let Some(name) = sym(target.children.first()) {
                    found.push((Rc::from(name.as_str()), ty));
                }
            } else {
                self.mlhs_params_env(ctx, param, target, ty, found)?;
            }
        }
        Ok(())
    }

    /// `try_convert_to_array`.
    fn try_convert_to_array(&mut self, ctx: &Context, ty: TypeId) -> Res<Option<TypeId>> {
        if let Some(arrayish) = self.arrayish_type(ty, true)? {
            return Ok(Some(arrayish));
        }
        if let Some(arrayish) = self.semantically_arrayish_type(ctx, ty)? {
            return Ok(Some(arrayish));
        }
        match self.try_convert(ctx, ty, "to_ary")? {
            Some(converted) => {
                if self.arrayish_type(converted, true)?.is_some() {
                    return Ok(Some(converted));
                }
                if self.semantically_arrayish_type(ctx, ty)?.is_some() {
                    return Ok(Some(converted));
                }
                Ok(None)
            }
            None => {
                let k = self.builder.factory.steep.k.tuple;
                Ok(Some(self.builder.factory.steep.intern(k, "", &[ty])))
            }
        }
    }

    /// `arrayish_type?`.
    fn arrayish_type(&mut self, ty: TypeId, untyped_is: bool) -> Res<Option<TypeId>> {
        if self.untyped(ty) {
            return Ok(untyped_is.then_some(ty));
        }
        if self.is_array_instance(ty) || self.is_kind(ty, |k| k.tuple) {
            return Ok(Some(ty));
        }
        if self.is_kind(ty, |k| k.alias) {
            if let Some(expanded) = self.builder.factory.deep_expand_alias(ty)? {
                return self.arrayish_type(expanded, false);
            }
        }
        Ok(None)
    }

    /// `semantically_arrayish_type?`: a union of tuples as a tuple of
    /// unions, or the array `ty` is a subtype of.
    fn semantically_arrayish_type(&mut self, ctx: &Context, ty: TypeId) -> Res<Option<TypeId>> {
        let mut members = Vec::new();
        flatten_union(&self.builder.factory.steep, ty, &mut members);
        let union = self.builder.factory.steep.union(&members);
        if self.is_kind(union, |k| k.union) {
            if let Some(tuple) = self.union_of_tuple_to_tuple_of_union(ctx, union)? {
                return Ok(Some(tuple));
            }
        }
        let steep = &mut self.builder.factory.steep;
        let elem = steep.types.symbol("Elem");
        let name = steep.fresh_name(elem);
        let var = steep.intern(
            steep.k.var,
            steep.types.text(name).to_string().as_str(),
            &[],
        );
        let array = steep.intern(steep.k.name_instance, "::Array", &[var]);
        let constraints = Rc::new(std::cell::RefCell::new(crate::subtyping::Constraints::new(
            &[],
        )));
        constraints.borrow_mut().add_var(name)?;
        if self
            .check_relation_with(ctx, ty, array, &constraints)?
            .failure()
        {
            return Ok(None);
        }
        let both = self.builder.factory.steep.union(&[ty, var]);
        let variance = crate::subtyping::Variance::from_type(&self.builder.factory.steep, both);
        let mut variables = self.var_names(ty);
        variables.push(name);
        let self_type = ctx.self_type();
        let any = self.base_of(|k| k.any);
        let instance = ctx.instance_type.unwrap_or(any);
        let class = ctx.module_type.unwrap_or(any);
        let s = self
            .builder
            .solution(
                &constraints,
                &variables,
                &variance,
                self_type,
                instance,
                class,
            )?
            .map_err(|_| "UnsatisfiableConstraint".to_string())?;
        Ok(Some(self.builder.factory.steep.apply(ty, &s)))
    }
}
