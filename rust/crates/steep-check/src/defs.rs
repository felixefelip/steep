//! `def` and `defs`: `TypeConstruction#for_new_method`,
//! `TypeInference::MethodParams`, the parameter nodes and `MethodBody.check`.

use std::rc::Rc;

use steep_rbs::definition::{Definition, Res};
use steep_syntax::Tree;
use steep_types::{Symbol, TypeId};

use crate::construction::{Construction, Context, Pair, UNSUPPORTED};
use crate::iface::{Block, MethodType, Params, Pos, ProcType};
use crate::local_assignments::{nodes, sym};
use crate::method_context::MethodContext;
use crate::type_env::TypeEnv;

/// An error, by its class and the node it is reported at.
type ErrorKey = (&'static str, Option<*const Tree>);

type Id = *const Tree;

/// `SPECIAL_LVAR_NAMES`.
pub(crate) const SPECIAL_LVAR_NAMES: &[&str] = &["_", "__any__", "__skip__"];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ParamKind {
    Positional,
    Keyword,
    PositionalRest,
    KeywordRest,
    Block,
}

/// One of `MethodParams`' parameters.
#[derive(Clone, Debug)]
pub struct MethodParam {
    pub kind: ParamKind,
    pub name: Option<String>,
    pub ty: Option<TypeId>,
    pub node: Id,
    /// A keyword rest's record.
    pub record: Option<TypeId>,
    /// A block parameter's block, and whether it is optional.
    pub block: Option<Block>,
}

/// `TypeInference::MethodParams`.
#[derive(Default)]
pub struct MethodParams {
    pub params: Vec<(String, MethodParam)>,
    /// Each error as its diagnostic class and node.
    pub errors: Vec<(&'static str, Id)>,
    pub forward_arg: Option<ForwardArg>,
}

/// `MethodParams#forward_arg_type`: what `...` stands for.
#[derive(Clone, Debug)]
pub enum ForwardArg {
    /// `true`: the method's parameters are unknown.
    Untyped,
    /// The parameters after the leading positionals, and the block.
    Typed(Params, Option<Block>),
}

impl MethodParams {
    fn insert(&mut self, name: &str, param: MethodParam) {
        match self.params.iter_mut().find(|(n, _)| n == name) {
            Some(slot) => slot.1 = param,
            None => self.params.push((name.to_string(), param)),
        }
    }

    fn param(kind: ParamKind, name: &str, ty: Option<TypeId>, node: &Tree) -> MethodParam {
        let node: Id = node;
        MethodParam {
            kind,
            name: Some(name.to_string()),
            ty,
            node,
            record: None,
            block: None,
        }
    }

    /// `MethodParams.empty`.
    fn empty(args: &[&Tree]) -> MethodParams {
        let mut params = MethodParams::default();
        for &arg in args {
            let Some(name) = sym(arg.children.first()) else {
                if arg.kind == "blockarg" {
                    let mut param = Self::param(ParamKind::Block, "", None, arg);
                    param.name = None;
                    params.insert("", param);
                }
                continue;
            };
            let kind = match arg.kind {
                "arg" | "optarg" => ParamKind::Positional,
                "kwarg" | "kwoptarg" => ParamKind::Keyword,
                "restarg" => ParamKind::PositionalRest,
                "kwrestarg" => ParamKind::KeywordRest,
                "blockarg" => ParamKind::Block,
                _ => continue,
            };
            params.insert(&name, Self::param(kind, &name, None, arg));
        }
        params
    }
}

/// `ANONYMOUS_BLOCK_PASSABLE_LVAR`: the local an anonymous `&` binds.
pub(crate) const ANONYMOUS_BLOCK: &str = "*block";

/// `DefinedMethods.params_of`: a `procarg0` read as the `arg` it wraps.
fn params_of(args_node: &Tree) -> Vec<&Tree> {
    nodes(args_node).collect()
}

fn arg_kind(arg: &Tree) -> &str {
    if arg.kind == "procarg0" {
        "arg"
    } else {
        arg.kind
    }
}

impl Construction<'_, '_> {
    /// `MethodParams.build`, with no specialization: no keyword rest record
    /// and no positional rest tuple arrive.
    fn build_method_params(
        &mut self,
        def_node: &Tree,
        args_node: &Tree,
        method_type: &MethodType,
        keyword_rest: Option<TypeId>,
        positional_rest: Option<TypeId>,
    ) -> Res<MethodParams> {
        let mut args: Vec<&Tree> = params_of(args_node);
        let mut instance = MethodParams::default();
        let any = self.base_of(|k| k.any);
        let Some(params) = method_type.function.params.clone() else {
            for arg in args {
                if arg.kind == "forward_arg" {
                    instance.forward_arg = Some(ForwardArg::Untyped);
                    return Ok(instance);
                }
                let Some(name) = sym(arg.children.first()) else {
                    continue;
                };
                if matches!(arg_kind(arg), "arg" | "optarg") {
                    instance.insert(
                        &name,
                        MethodParams::param(ParamKind::Positional, &name, Some(any), arg),
                    );
                }
            }
            return Ok(instance);
        };

        let mut positionals: Option<&[(Pos, TypeId)]> =
            Some(&params.positionals[..]).filter(|ps| !ps.is_empty());

        while let Some(&arg) = args.first() {
            let Some(name) = sym(arg.children.first()) else {
                break;
            };
            match arg_kind(arg) {
                "arg" => {
                    let param = head(positionals);
                    let ty = param.map(|(_, t)| t);
                    instance.insert(
                        &name,
                        MethodParams::param(ParamKind::Positional, &name, ty, arg),
                    );
                    if !matches!(param, Some((Pos::Required, _))) {
                        instance.errors.push(("Ruby::MethodParameterMismatch", arg));
                    }
                }
                "optarg" => {
                    let param = head(positionals);
                    let ty = param.map(|(_, t)| t);
                    instance.insert(
                        &name,
                        MethodParams::param(ParamKind::Positional, &name, ty, arg),
                    );
                    if !matches!(param, Some((Pos::Optional, _))) {
                        instance
                            .errors
                            .push(("Ruby::DifferentMethodParameterKind", arg));
                    }
                }
                _ => break,
            }
            positionals = tail(positionals);
            args.remove(0);
        }

        if args.first().is_some_and(|arg| arg.kind == "forward_arg") {
            let forwarded = Params {
                positionals: positionals.map(<[_]>::to_vec).unwrap_or_default(),
                keywords: params.keywords.clone(),
            };
            instance.forward_arg = Some(ForwardArg::Typed(forwarded, method_type.block.clone()));
            return Ok(instance);
        }

        if let Some(&arg) = args.first().filter(|arg| arg.kind == "restarg") {
            let mut rest_types = Vec::new();
            let mut has_error = false;
            let mut consumed = false;
            loop {
                match head(positionals) {
                    Some((Pos::Required | Pos::Optional, ty)) => {
                        rest_types.push(ty);
                        has_error = true;
                    }
                    Some((Pos::Rest, ty)) => {
                        rest_types.push(ty);
                        positionals = None;
                        consumed = true;
                        break;
                    }
                    None => {
                        has_error = true;
                        break;
                    }
                }
                positionals = tail(positionals);
            }
            let mut ty =
                (!rest_types.is_empty()).then(|| self.builder.factory.steep.union(&rest_types));
            if let Some(tuple) = positional_rest {
                let elements = self.builder.factory.steep.kids(tuple).to_vec();
                if !elements.is_empty() {
                    ty = Some(self.builder.factory.steep.union(&elements));
                }
            }
            let name = sym(arg.children.first());
            let param = MethodParam {
                kind: ParamKind::PositionalRest,
                name: name.clone(),
                ty,
                node: arg,
                record: None,
                block: None,
            };
            if let Some(name) = &name {
                instance.insert(name, param);
            }
            if has_error {
                instance
                    .errors
                    .push(("Ruby::DifferentMethodParameterKind", arg));
            }
            if consumed {
                args.remove(0);
            }
        }

        if positionals.is_some() {
            instance
                .errors
                .push(("Ruby::MethodArityMismatch", def_node));
        }

        let keyword_params = params.keywords.clone();
        let mut keywords: Vec<Symbol> = keyword_params
            .requireds
            .iter()
            .chain(&keyword_params.optionals)
            .map(|&(k, _)| k)
            .collect();
        let find = |list: &[(Symbol, TypeId)], key: Symbol| {
            list.iter().find(|(k, _)| *k == key).map(|&(_, t)| t)
        };

        while let Some(&arg) = args.first() {
            let kind = arg.kind;
            if kind != "kwarg" && kind != "kwoptarg" {
                break;
            }
            let Some(name) = sym(arg.children.first()) else {
                break;
            };
            let key = self.builder.factory.steep.types.symbol(&name);
            let required = find(&keyword_params.requireds, key);
            let optional = find(&keyword_params.optionals, key);
            let (ty, error) = match (kind, required, optional, keyword_params.rest) {
                ("kwarg", Some(t), _, _) => (Some(t), None),
                ("kwarg", None, Some(t), _) | ("kwarg", None, None, Some(t)) => {
                    (Some(t), Some("Ruby::MethodParameterMismatch"))
                }
                ("kwarg", None, None, None) => (None, Some("Ruby::MethodParameterMismatch")),
                (_, Some(t), _, _) => (Some(t), Some("Ruby::DifferentMethodParameterKind")),
                (_, None, Some(t), _) => (Some(t), None),
                (_, None, None, Some(t)) => (Some(t), Some("Ruby::DifferentMethodParameterKind")),
                _ => (None, Some("Ruby::DifferentMethodParameterKind")),
            };
            if ty.is_some() {
                keywords.retain(|k| *k != key);
            }
            instance.insert(
                &name,
                MethodParams::param(ParamKind::Keyword, &name, ty, arg),
            );
            if let Some(error) = error {
                instance.errors.push((error, arg));
            }
            args.remove(0);
        }

        if let Some(&arg) = args.first().filter(|arg| arg.kind == "kwrestarg") {
            let mut rest_types: Vec<TypeId> = keywords
                .iter()
                .map(|&k| {
                    find(&keyword_params.requireds, k)
                        .or_else(|| find(&keyword_params.optionals, k))
                        .expect("a keyword")
                })
                .collect();
            let absorbed = !keywords.is_empty();
            let mut has_error = absorbed;
            let mut record = None;
            if let Some(passed) = keyword_rest {
                let steep = &mut self.builder.factory.steep;
                let named: Vec<String> = keyword_params
                    .requireds
                    .iter()
                    .chain(&keyword_params.optionals)
                    .map(|&(k, _)| k)
                    .filter(|k| !keywords.contains(k))
                    .map(|k| {
                        format!(
                            "y:{}",
                            crate::literal::escape(steep.types.text(k).as_bytes())
                        )
                    })
                    .collect();
                let fields: Vec<TypeId> = steep
                    .kids(passed)
                    .to_vec()
                    .into_iter()
                    .filter(|&field| {
                        !named
                            .iter()
                            .any(|n| n == steep.types.text(steep.atom(field)))
                    })
                    .collect();
                record = Some(steep.intern(steep.k.record, "", &fields));
            }
            if let Some(rest) = keyword_params.rest {
                rest_types.push(rest);
            } else {
                has_error = true;
            }
            if keyword_params.rest.is_none() && record.is_none() {
                let steep = &mut self.builder.factory.steep;
                let fields: Vec<TypeId> = keywords
                    .iter()
                    .map(|&key| {
                        let required = find(&keyword_params.requireds, key);
                        let ty = required
                            .or_else(|| find(&keyword_params.optionals, key))
                            .expect("a keyword");
                        let kind = if required.is_some() {
                            steep.k.field
                        } else {
                            steep.k.optional_field
                        };
                        let atom = format!(
                            "y:{}",
                            crate::literal::escape(steep.types.text(key).as_bytes())
                        );
                        steep.intern(kind, &atom, &[ty])
                    })
                    .collect();
                record = Some(steep.intern(steep.k.record, "", &fields));
            }
            keywords.clear();
            let ty =
                (!rest_types.is_empty()).then(|| self.builder.factory.steep.union(&rest_types));
            let name = sym(arg.children.first());
            let param = MethodParam {
                kind: ParamKind::KeywordRest,
                name: name.clone(),
                ty,
                node: arg,
                record,
                block: None,
            };
            if let Some(name) = &name {
                instance.insert(name, param);
            }
            if has_error {
                instance
                    .errors
                    .push(("Ruby::DifferentMethodParameterKind", arg));
            }
            args.remove(0);
        } else if !keywords.is_empty() || keyword_params.rest.is_some() {
            instance
                .errors
                .push(("Ruby::MethodArityMismatch", def_node));
        }

        if let Some(&arg) = args.first().filter(|arg| arg.kind == "blockarg") {
            let name = sym(arg.children.first());
            let param = MethodParam {
                kind: ParamKind::Block,
                name: name.clone(),
                ty: None,
                node: arg,
                record: None,
                block: method_type.block.clone(),
            };
            instance.insert(name.as_deref().unwrap_or(""), param);
        }
        Ok(instance)
    }

    /// A parameter's `var_type`.
    fn param_var_type(&mut self, param: &MethodParam) -> TypeId {
        let any = self.base_of(|k| k.any);
        match param.kind {
            ParamKind::Positional | ParamKind::Keyword => param.ty.unwrap_or(any),
            ParamKind::PositionalRest => {
                let element = param.ty.unwrap_or(any);
                let k = self.builder.factory.steep.k.name_instance;
                self.builder.factory.steep.intern(k, "::Array", &[element])
            }
            ParamKind::KeywordRest => {
                if let Some(record) = param.record {
                    return record;
                }
                let value = param.ty.unwrap_or(any);
                let symbol = self.instance("::Symbol");
                let k = self.builder.factory.steep.k.name_instance;
                self.builder
                    .factory
                    .steep
                    .intern(k, "::Hash", &[symbol, value])
            }
            ParamKind::Block => match &param.block {
                Some(block) => {
                    let proc_type = self.builder.factory.steep.write_proc(&ProcType {
                        function: block.function.clone(),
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
            },
        }
    }

    /// The method types `definition` gives `name`, as one (`MethodType#+`).
    pub(crate) fn definition_method_type(
        &mut self,
        definition: &Definition,
        name: &str,
    ) -> Option<MethodType> {
        let method = definition.method(name)?;
        let rbs: Vec<TypeId> = method.defs().iter().map(|def| def.ty()).collect();
        let mut types = rbs.into_iter().map(|ty| {
            let id = self.builder.factory.method_type(ty);
            self.builder.factory.steep.read_method_type(id)
        });
        let first = types.next()?;
        let rest: Vec<MethodType> = types.collect();
        Some(rest.iter().fold(first, |acc, next| {
            self.builder.factory.steep.unify_overload(&acc, next)
        }))
    }

    /// `for_new_method`: the context a method body is checked in.
    pub(crate) fn for_new_method(
        &mut self,
        ctx: &Context,
        name: &str,
        node: &Tree,
        args_node: &Tree,
        self_type: Option<TypeId>,
        definition: Option<(Rc<str>, bool, Rc<Definition>)>,
    ) -> Res<(Context, MethodParams)> {
        let except_name = definition.as_ref().map(|(name, ..)| name.clone());
        let defined_on = definition
            .as_ref()
            .map(|(name, singleton, _)| (name.clone(), *singleton));
        let definition = definition.map(|(.., definition)| definition);
        let annotated = ctx
            .annotated_methods
            .iter()
            .find(|(annotated, _)| annotated == name)
            .map(|&(_, ty)| self.builder.factory.steep.read_method_type(ty));
        let annots = self.annotations_of(ctx, node)?;
        let mut self_type = self_type;
        let mut specialized_self = None;
        let mut method_type = annotated.or_else(|| {
            definition
                .as_ref()
                .and_then(|definition| self.definition_method_type(definition, name))
        });
        let arguments = match &method_type {
            Some(_) => self.specialization_arguments(node),
            None => None,
        };
        if let (Some(declared), Some(arguments)) = (&method_type, &arguments) {
            method_type = Some(arguments.substitute(&mut self.builder.factory.steep, declared));
            if arguments.self_type.is_some() {
                self_type = arguments.self_type;
                specialized_self = arguments.self_type;
            }
        }
        if method_type.is_none() {
            let mut typing = self.typing.borrow_mut();
            match (&definition, &except_name) {
                (Some(_), Some(type_name)) => {
                    let separator = if node.kind == "defs" { "." } else { "#" };
                    typing.add_noted_error(
                        "Ruby::UndeclaredMethodDefinition",
                        node,
                        crate::construction::Note {
                            actual: None,
                            detail: None,
                            header: Some(format!(
                                "Method `{type_name}{separator}{name}` is not declared in RBS"
                            )),
                            range: None,
                        },
                    );
                }
                _ => typing.add_error("Ruby::MethodDefinitionInUndeclaredModule", node),
            }
        }

        if let (Some(annotated), Some(method_type)) = (annots.return_type, &method_type) {
            let result = self.check_relation(ctx, annotated, method_type.function.return_type)?;
            if result.failure() {
                let header = format!(
                    "Annotation `@type return` specifies type `{}` where declared as type `{}`",
                    self.type_s(annotated),
                    self.type_s(method_type.function.return_type)
                );
                let note = self.says_failing(header, &result);
                self.typing.borrow_mut().add_noted_error(
                    "Ruby::MethodReturnTypeAnnotationMismatch",
                    node,
                    note,
                );
            }
        }

        let mut type_variables = ctx.type_variables.clone();
        if let (Some(_), Some(method_type)) = (&definition, &method_type) {
            for param in &method_type.type_params {
                type_variables.retain(|(n, _)| *n != param.name);
                type_variables.push((param.name, param.upper_bound));
            }
        }

        let mut params = match &method_type {
            Some(method_type) => {
                let steep = &mut self.builder.factory.steep;
                let keyword_rest = arguments.as_ref().map(|a| a.passed_keywords(steep));
                let positional_rest = arguments.as_ref().and_then(|a| a.rest_tuple(steep, node));
                self.build_method_params(
                    node,
                    args_node,
                    method_type,
                    keyword_rest,
                    positional_rest,
                )?
            }
            None => MethodParams::empty(&params_of(args_node)),
        };

        if let (Some(ForwardArg::Typed(forwarded, block)), Some(arguments)) =
            (&mut params.forward_arg, &arguments)
        {
            let steep = &mut self.builder.factory.steep;
            if let Some(passed) = arguments.clone().forwarded(steep, node) {
                *forwarded = passed.as_params(steep);
            }
            if !arguments.passes_block() {
                *block = None;
            }
        }

        let any = self.base_of(|k| k.any);
        let return_type = annots
            .return_type
            .or(method_type.as_ref().map(|t| t.function.return_type))
            .unwrap_or(any);
        let method_context = Rc::new(MethodContext {
            node,
            name: name.to_string(),
            return_type,
            block_type: method_type.as_ref().and_then(|t| t.block.clone()),
            params_known: method_type.as_ref().map(|t| t.function.params.is_some()),
            forward_arg_type: params.forward_arg.clone(),
            definition: definition.clone(),
            defined_on,
            method_type: method_type
                .as_ref()
                .map(|t| self.builder.factory.steep.write_method_type(t)),
        });

        let mut locals: Vec<(String, TypeId)> = Vec::new();
        let params_list = params.params.clone();
        for (_, param) in &params_list {
            if let Some(name) = &param.name {
                if !SPECIAL_LVAR_NAMES.contains(&name.as_str()) {
                    let ty = self.specialized_param_type(param, arguments.as_ref());
                    let ty = if self.entered_whole(&method_context, self_type, name)? {
                        ty
                    } else {
                        self.settled(ctx, ty)?
                    };
                    locals.push((name.clone(), ty));
                } else if name == "_" && !self.cast_lvar("_") {
                    locals.push((name.clone(), any));
                }
            } else if param.kind == ParamKind::Block {
                let ty = self.specialized_param_type(param, arguments.as_ref());
                locals.push((ANONYMOUS_BLOCK.to_string(), ty));
            }
        }

        let mut env: TypeEnv = (*ctx.env).clone();
        env.pure_calls.clear();
        env.class_states.clear();
        let mut env = env.assign_local_variables_pub(&locals);
        let mut annotated = Vec::new();
        for (name, annotated_type) in &annots.vars {
            if let Some(original) = env.name(name) {
                let param = params.params.iter().find(|(n, _)| n == name);
                if let Some((_, param)) = param {
                    let result = self.check_relation(ctx, original, *annotated_type)?;
                    if result.failure() {
                        let header = format!(
                            "Type annotation about `{name}` is incompatible since {} <: {} doesn't hold",
                            self.type_s(original),
                            self.type_s(*annotated_type)
                        );
                        let note = self.says_failing(header, &result);
                        self.typing.borrow_mut().add_noted_error(
                            "Ruby::IncompatibleAnnotation",
                            unsafe { &*param.node },
                            note,
                        );
                    }
                }
            }
            annotated.push((name.clone(), (*annotated_type, Some(*annotated_type))));
        }
        env = env.merge_locals(&annotated);
        let env = self.import_definition_ivars(env, definition.as_deref(), false)?;
        let env = self.import_definition_cvars(env, definition.as_deref())?;
        let env = match self_type {
            Some(self_type) => self.import_self_ivars(env, self_type, except_name.as_deref())?,
            None => env,
        };
        let env = env.with_ivar_declarations(&annots.ivars, true);
        let env = self.apply_callbacks(ctx, name, env);
        let env = self.contract_self_type(ctx, node.kind, name, env);
        let env = self.method_entry_facts(ctx, name, env);
        let env = match &arguments {
            None => self.entered_loaded(env, self_type)?,
            Some(arguments) => self.entered_under(env, self_type, arguments)?,
        };

        let declared = method_type
            .as_ref()
            .map(|method_type| {
                crate::type_text::method_type(&mut self.builder.factory.steep, method_type)
            })
            .unwrap_or_default();
        for &(class, error_node) in &params.errors {
            let header = match class {
                "Ruby::MethodParameterMismatch" => {
                    format!(
                        "The method parameter is incompatible with the declaration `{declared}`"
                    )
                }
                "Ruby::DifferentMethodParameterKind" => format!(
                    "The method parameter has different kind from the declaration `{declared}`"
                ),
                _ => format!("Method parameters are incompatible with declaration `{declared}`"),
            };
            self.typing.borrow_mut().add_noted_error(
                class,
                unsafe { &*error_node },
                crate::construction::Note::says(header),
            );
        }

        let self_type = match specialized_self.or(annots.self_type).or(self_type) {
            Some(self_type) => self_type,
            None => self
                .builder
                .factory
                .steep
                .base(self.builder.factory.steep.k.any),
        };
        let new = Context {
            env: Rc::new(env),
            self_type,
            instance_type: ctx.instance_type,
            module_type: ctx.module_type,
            method: Some(method_context),
            type_variables,
            constant_context: ctx.constant_context.clone(),
            nesting: ctx.nesting.clone(),
            annotated_methods: Rc::from(annots.methods.clone()),
            block_body_type: None,
            reopened_modules: Default::default(),
            break_context: None,
            class_name: ctx.class_name.clone(),
            instance_definition: ctx.instance_definition.clone(),
            module_definition: ctx.module_definition.clone(),
            implement_name: ctx.implement_name.clone(),
            defined: ctx.defined.clone(),
        };
        let new = match &arguments {
            Some(arguments) => {
                let new = self.escaped_entered_ivars(new, arguments)?;
                self.ivars_by_state(new, arguments, node)?
            }
            None => new,
        };
        Ok((new, params))
    }

    /// The ivars a call hands an instance body, each the body lets out of
    /// `self` reduced to what holds under any name (`ClassStates.entered_method`).
    fn escaped_entered_ivars(
        &mut self,
        new: Context,
        arguments: &crate::arguments::Arguments,
    ) -> Res<Context> {
        let steep = &self.builder.factory.steep;
        if arguments.self_ivars.is_empty() || steep.kind(new.self_type()) != steep.k.name_instance {
            return Ok(new);
        }
        let method = new.method.clone().expect("a method context");
        let held = self.held_ivars(&new, &method)?;
        let mut moved = Vec::new();
        for (ivar, ty) in &arguments.self_ivars {
            if held.escapes(ivar) {
                let settled = self.settled(&new, *ty)?;
                moved.push((ivar.clone(), self.flatten(settled)));
            }
        }
        if moved.is_empty() {
            return Ok(new);
        }
        let env = new.env.refine_types(&[], &moved, &[]);
        Ok(new.with_env(env))
    }

    /// `ClassStates.entered_method` for a body checked under a call: it
    /// starts with the ivars and class states the call handed it.
    fn entered_under(
        &mut self,
        env: TypeEnv,
        self_type: Option<TypeId>,
        arguments: &crate::arguments::Arguments,
    ) -> Res<TypeEnv> {
        let _ = self_type;
        let mut env = env.refine_types(&[], &arguments.self_ivars, &[]);
        env.class_states = arguments.class_states.iter().cloned().collect();
        Ok(env)
    }

    /// `Specializations.param_type`: what a parameter holds in a body
    /// checked under `arguments`; the block parameter holds what the call
    /// passed.
    fn specialized_param_type(
        &mut self,
        param: &MethodParam,
        arguments: Option<&crate::arguments::Arguments>,
    ) -> TypeId {
        let Some(arguments) = arguments.filter(|_| param.kind == ParamKind::Block) else {
            return self.param_var_type(param);
        };
        if !arguments.passes_block() {
            return self.base_of(|k| k.nil);
        }
        let Some(block) = &param.block else {
            return self.param_var_type(param);
        };
        let proc_type = self.builder.factory.steep.write_proc(&ProcType {
            function: block.function.clone(),
            block: None,
            self_type: block.self_type,
        });
        if let (true, Some(source)) = (arguments.closed_block, &arguments.block_source) {
            return self.builder.factory.steep.closed_proc(
                proc_type,
                source,
                arguments.captures.clone(),
            );
        }
        proc_type
    }

    /// `ClassStates.entered_method` for a body checked under its
    /// declaration: it runs after the program has loaded, so it starts with
    /// the class states the load leaves, a class method with its own class's
    /// as `self`'s ivars.
    fn entered_loaded(&mut self, mut env: TypeEnv, self_type: Option<TypeId>) -> Res<TypeEnv> {
        let states = self.specializations.loaded(&mut self.builder.factory)?;
        if states.is_empty() {
            return Ok(env);
        }
        self.typing.borrow_mut().start_loaded();
        let steep = &self.builder.factory.steep;
        let own_name = self_type
            .filter(|&ty| steep.kind(ty) == steep.k.singleton)
            .map(|ty| steep.types.text(steep.atom(ty)).to_string());
        let own = own_name
            .as_ref()
            .and_then(|name| states.iter().find(|(class, _)| class == name));
        if let Some((_, ivars)) = own {
            env = env.refine_types(&[], ivars, &[]);
        }
        env.class_states = states
            .iter()
            .filter(|(class, _)| own.is_none() || Some(class) != own_name.as_ref())
            .cloned()
            .collect();
        Ok(env)
    }

    /// `ImportInstanceVariableDefinition`.
    pub(crate) fn import_definition_ivars(
        &mut self,
        env: TypeEnv,
        definition: Option<&Definition>,
        merge: bool,
    ) -> Res<TypeEnv> {
        let Some(definition) = definition else {
            return Ok(env);
        };
        let mut types = Vec::new();
        for (tag, name, ty) in definition.variable_types() {
            if tag == "IV" {
                types.push((name.to_string(), self.builder.factory.ty(ty)));
            }
        }
        Ok(env.with_ivar_declarations(&types, merge))
    }

    /// `ImportClassVariableDefinition`.
    pub(crate) fn import_definition_cvars(
        &mut self,
        env: TypeEnv,
        definition: Option<&Definition>,
    ) -> Res<TypeEnv> {
        let Some(definition) = definition else {
            return Ok(env);
        };
        let mut types = Vec::new();
        for (tag, name, ty) in definition.variable_types() {
            if tag == "CV" {
                types.push((name.to_string(), self.builder.factory.ty(ty)));
            }
        }
        Ok(env.with_ivar_declarations(&types, true))
    }

    /// `ivar_import_commands_for_type(self_type, except_definition:)`.
    pub(crate) fn import_self_ivars(
        &mut self,
        env: TypeEnv,
        self_type: TypeId,
        except: Option<&str>,
    ) -> Res<TypeEnv> {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(self_type);
        if kind == steep.k.intersection {
            let members = steep.kids(self_type).to_vec();
            let mut env = env;
            for member in members {
                env = self.import_self_ivars(env, member, except)?;
            }
            return Ok(env);
        }
        let singleton = kind == steep.k.singleton;
        if kind != steep.k.name_instance && !singleton {
            return Ok(env);
        }
        let name: Rc<str> = Rc::from(steep.types.text(steep.atom(self_type)));
        if except == Some(&*name) {
            return Ok(env);
        }
        let built = if singleton {
            self.builder.factory.builder.build_singleton(&name)
        } else {
            self.builder.factory.builder.build_instance(&name)
        };
        match built {
            Ok(definition) => self.import_definition_ivars(env, Some(&definition), true),
            Err(_) => Ok(env),
        }
    }

    /// `when :def`.
    pub(crate) fn synthesize_def(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let name = sym(node.children.first()).ok_or("method name")?;
        let args_node = node.node(1).ok_or("args")?;
        let body = node.node(2);
        let definition = match ctx.instance_definition.clone() {
            Some((type_name, singleton)) => {
                let builder = &mut self.builder.factory.builder;
                let definition = if singleton {
                    builder.build_singleton(&type_name)?
                } else {
                    builder.build_instance(&type_name)?
                };
                Some((type_name, singleton, definition))
            }
            None => None,
        };
        let (new, _params) =
            self.for_new_method(ctx, &name, node, args_node, ctx.instance_type, definition)?;
        let bounds: Vec<(Symbol, Option<TypeId>)> =
            new.upper_bounds().map(|(n, t)| (n, Some(t))).collect();
        self.builder.push_bounds(0, bounds);
        self.add_method_definition(&new, node, '#');
        self.typing.borrow_mut().set_node_cursor(node, &new);
        self.typing.borrow_mut().set_body_cursor(node, &new);
        let result = self
            .def_body(&new, node, args_node, body, true)
            .and_then(|pair| {
                if let Some(body) = body {
                    self.typing
                        .borrow_mut()
                        .set_cursor_after(body, node, &pair.1);
                }
                self.record_exit(&new, node, &pair)
            });
        self.builder.pop_bounds(0);
        result?;
        ctx.defined.borrow_mut().instance.insert(name.clone());
        let atom = format!("y:{}", crate::literal::escape(name.as_bytes()));
        let ty = match self.test_literal_type(ctx, &atom, hint)? {
            Some(literal) => literal,
            None => self.instance("::Symbol"),
        };
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, ctx.clone()))
    }

    /// `when :defs`.
    pub(crate) fn synthesize_defs(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let receiver = node.node(0).ok_or("defs receiver")?;
        let (receiver_type, _) = self.synthesize(ctx, receiver, None, false)?;
        let self_type = if self.is_kind(receiver_type, |k| k.self_type) {
            ctx.self_type()
        } else {
            receiver_type
        };
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(self_type);
        let type_name: Rc<str> = Rc::from(steep.types.text(steep.atom(self_type)));
        let definition = if kind == steep.k.name_instance {
            Some((
                type_name.clone(),
                false,
                self.builder.factory.builder.build_instance(&type_name)?,
            ))
        } else if kind == steep.k.singleton {
            Some((
                type_name.clone(),
                true,
                self.builder.factory.builder.build_singleton(&type_name)?,
            ))
        } else {
            None
        };
        let name = sym(node.children.get(1)).ok_or("method name")?;
        let args_node = node.node(2).ok_or("args")?;
        let (new, _params) =
            self.for_new_method(ctx, &name, node, args_node, Some(self_type), definition)?;
        let singleton = kind == self.builder.factory.steep.k.singleton;
        self.add_method_definition(&new, node, if singleton { '.' } else { '#' });
        self.typing.borrow_mut().set_node_cursor(node, &new);
        self.typing.borrow_mut().set_body_cursor(node, &new);
        let constr = self.synthesize_children(&new, args_node)?;
        for arg in nodes(args_node) {
            self.synthesize(&constr, arg, None, false)?;
        }
        let pair = match node.node(3) {
            Some(body) => self.method_body_check(&constr, node, body, false)?,
            None => {
                let nil = self.base_of(|k| k.nil);
                (nil, constr.clone())
            }
        };
        self.record_exit(&new, node, &pair)?;
        if receiver.kind == "self" {
            ctx.defined.borrow_mut().module.insert(name.clone());
        }
        let atom = format!("y:{}", crate::literal::escape(name.as_bytes()));
        let ty = match self.test_literal_type(ctx, &atom, hint)? {
            Some(literal) => literal,
            None => self.instance("::Symbol"),
        };
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, ctx.clone()))
    }

    /// Indexes the method `node` defines, `separator` between its owner and
    /// its name.
    fn add_method_definition(&mut self, new: &Context, node: &Tree, separator: char) {
        let Some(method_context) = &new.method else {
            return;
        };
        let definition = method_context
            .definition
            .as_ref()
            .and_then(|definition| definition.method(&method_context.name)?.defs().last());
        if let Some(definition) = definition {
            let owner = definition
                .implemented_in()
                .unwrap_or_else(|| definition.defined_in());
            let name = format!("{owner}{separator}{}", method_context.name);
            self.typing.borrow_mut().add_definition(&name, node);
        }
    }

    fn def_body(
        &mut self,
        new: &Context,
        node: &Tree,
        args_node: &Tree,
        body: Option<&Tree>,
        setters: bool,
    ) -> Res<Pair> {
        let new = self.synthesize_children(new, args_node)?;
        match body {
            Some(body) => self.method_body_check(&new, node, body, setters),
            None => {
                let method = new.method.clone().expect("a method context");
                let return_type = self.builder.factory.expand_alias(method.return_type)?;
                if !self.is_kind(return_type, |k| k.void) {
                    let nil = self.base_of(|k| k.nil);
                    let result = self.check_relation(&new, nil, return_type)?;
                    if result.failure() {
                        let class = if method.name.ends_with('=') {
                            "Ruby::SetterBodyTypeMismatch"
                        } else {
                            "Ruby::MethodBodyTypeMismatch"
                        };
                        let note = self.mismatch(
                            class,
                            node,
                            return_type,
                            nil,
                            Some(&method.name),
                            &result,
                        );
                        self.typing.borrow_mut().add_noted_error(class, node, note);
                    }
                }
                let nil = self.base_of(|k| k.nil);
                Ok((nil, new))
            }
        }
    }

    /// `MethodBody.check`: a body checked under its declaration, and, where
    /// every call runs it on other `self`s, only with the errors one of
    /// those reports too.
    pub(crate) fn method_body_check(
        &mut self,
        ctx: &Context,
        node: &Tree,
        body: &Tree,
        setters: bool,
    ) -> Res<Pair> {
        let Some(selves) = self.body_selves(ctx, node as *const Tree)? else {
            return self.method_body_checked(ctx, node, body, setters);
        };
        let generic = self.typing.borrow().top_errors();
        let pair = self.method_body_checked(ctx, node, body, setters)?;
        if self.typing.borrow().top_errors() == generic {
            return Ok(pair);
        }
        let mut reported = Vec::new();
        for self_type in selves {
            match self.errors_on(ctx, node, body, self_type, setters)? {
                Some(errors) => reported.extend(errors),
                None => return Ok(pair),
            }
        }
        self.typing
            .borrow_mut()
            .retain_top_errors(generic, |error| reported.contains(error));
        Ok(pair)
    }

    /// `MethodBody.errors_on`: what the body reports checked on `self_type`,
    /// its declared parameters unchanged. Nothing it types is kept.
    fn errors_on(
        &mut self,
        ctx: &Context,
        node: &Tree,
        body: &Tree,
        self_type: TypeId,
        setters: bool,
    ) -> Res<Option<Vec<ErrorKey>>> {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(self_type);
        if kind != steep.k.singleton && kind != steep.k.name_instance {
            return Ok(None);
        }
        let type_name: Rc<str> = Rc::from(steep.types.text(steep.atom(self_type)));
        if !self
            .builder
            .factory
            .builder
            .env()
            .contains_class(&type_name)
        {
            return Ok(None);
        }
        let on_singleton = kind == steep.k.singleton;
        let builder = &mut self.builder.factory.builder;
        let definition = if on_singleton {
            builder.build_singleton(&type_name)
        } else {
            builder.build_instance(&type_name)
        };
        let Ok(definition) = definition else {
            return Ok(None);
        };
        let method = ctx.method.clone().expect("a method context");
        let args_node = if node.kind == "defs" {
            node.node(2)
        } else {
            node.node(1)
        };
        let args_node = args_node.ok_or("args")?;
        self.typing.borrow_mut().new_child();
        let checked = (|| -> Res<()> {
            let (new, _) = self.for_new_method(
                ctx,
                &method.name,
                node,
                args_node,
                Some(self_type),
                Some((type_name.clone(), on_singleton, definition)),
            )?;
            let bounds: Vec<(Symbol, Option<TypeId>)> =
                new.upper_bounds().map(|(n, t)| (n, Some(t))).collect();
            self.builder.push_bounds(0, bounds);
            let result = self.synthesize_children(&new, args_node).and_then(|inner| {
                self.method_body_checked(&inner, node, body, setters)
                    .map(|_| ())
            });
            self.builder.pop_bounds(0);
            result
        })();
        let layer = self.typing.borrow_mut().take_child();
        checked?;
        Ok(Some(crate::construction::Typing::layer_error_keys(&layer)))
    }

    /// `MethodBody.checked`.
    fn method_body_checked(
        &mut self,
        ctx: &Context,
        node: &Tree,
        body: &Tree,
        setters: bool,
    ) -> Res<Pair> {
        let method = ctx.method.clone().expect("a method context");
        let return_type = self.builder.factory.expand_alias(method.return_type)?;
        if self.is_kind(return_type, |k| k.void) {
            return self.synthesize(ctx, body, None, false);
        }
        let (actual, after) = self.synthesize(ctx, body, Some(return_type), false)?;
        if let Some(answer) = self.body_answer(method.node)? {
            let result = self.check_relation(ctx, answer, return_type)?;
            if result.failure() {
                let class = if setters && method.name.ends_with('=') {
                    "Ruby::SetterBodyTypeMismatch"
                } else {
                    "Ruby::MethodBodyTypeMismatch"
                };
                let note = self.mismatch(
                    class,
                    node,
                    return_type,
                    answer,
                    Some(&method.name),
                    &result,
                );
                self.typing.borrow_mut().add_noted_error(class, node, note);
            }
            self.typing.borrow_mut().add_typing(body, answer);
            return Ok((answer, after));
        }
        let result = self.check_relation(ctx, actual, return_type)?;
        if result.failure() {
            let class = if setters && method.name.ends_with('=') {
                "Ruby::SetterBodyTypeMismatch"
            } else {
                "Ruby::MethodBodyTypeMismatch"
            };
            let note = self.mismatch(
                class,
                node,
                return_type,
                actual,
                Some(&method.name),
                &result,
            );
            self.typing.borrow_mut().add_noted_error(class, node, note);
            return Ok((return_type, after));
        }
        Ok((actual, after))
    }

    /// `when :args`.
    pub(crate) fn synthesize_args(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        let mut constr = ctx.clone();
        for child in nodes(node) {
            constr = self.synthesize(&constr, child, None, false)?.1;
        }
        let any = self.base_of(|k| k.any);
        self.typing.borrow_mut().add_typing(node, any);
        Ok((any, constr))
    }

    /// `when :arg, :kwarg` and the rest of the parameter nodes.
    pub(crate) fn synthesize_param(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        let any = self.base_of(|k| k.any);
        let name = sym(node.children.first());
        let special = name
            .as_deref()
            .is_none_or(|n| SPECIAL_LVAR_NAMES.contains(&n));
        match node.kind {
            "arg" | "kwarg" => {
                let name = name.ok_or("parameter name")?;
                if SPECIAL_LVAR_NAMES.contains(&name.as_str()) {
                    self.typing.borrow_mut().add_typing(node, any);
                    return Ok((any, ctx.clone()));
                }
                match ctx.env.name(&name) {
                    Some(ty) => {
                        self.typing.borrow_mut().add_typing(node, ty);
                        Ok((ty, ctx.clone()))
                    }
                    None => self.lvasgn_type(ctx, node, &name, any),
                }
            }
            "optarg" | "kwoptarg" => {
                let name = name.ok_or("parameter name")?;
                let rhs = node.node(1).ok_or("default value")?;
                if SPECIAL_LVAR_NAMES.contains(&name.as_str()) {
                    self.synthesize(ctx, rhs, None, false)?;
                    self.typing.borrow_mut().add_typing(node, any);
                    return Ok((any, ctx.clone()));
                }
                let (ty, constr) = match ctx.env.name(&name) {
                    Some(var_type) => {
                        let (actual, after) = self.synthesize(ctx, rhs, Some(var_type), false)?;
                        let result = self.check_relation(ctx, actual, var_type)?;
                        if result.failure() {
                            let note = self.mismatch(
                                "Ruby::IncompatibleAssignment",
                                node,
                                var_type,
                                actual,
                                None,
                                &result,
                            );
                            self.typing.borrow_mut().add_noted_error(
                                "Ruby::IncompatibleAssignment",
                                node,
                                note,
                            );
                            (var_type, after)
                        } else {
                            (actual, after)
                        }
                    }
                    None => self.synthesize(ctx, rhs, None, false)?,
                };
                let constr = self.default_locals_settled(&constr, node, rhs);
                self.typing.borrow_mut().add_typing(node, ty);
                Ok((ty, constr))
            }
            "restarg" | "kwrestarg" => {
                if special {
                    self.typing.borrow_mut().add_typing(node, any);
                    return Ok((any, ctx.clone()));
                }
                let name = name.expect("a name");
                let ty = match ctx.env.name(&name) {
                    Some(ty) => ty,
                    None => {
                        self.typing
                            .borrow_mut()
                            .add_error("Ruby::FallbackAny", node);
                        let k = self.builder.factory.steep.k.name_instance;
                        if node.kind == "restarg" {
                            self.builder.factory.steep.intern(k, "::Array", &[any])
                        } else {
                            let symbol = self.instance("::Symbol");
                            self.builder
                                .factory
                                .steep
                                .intern(k, "::Hash", &[symbol, any])
                        }
                    }
                };
                self.typing.borrow_mut().add_typing(node, ty);
                Ok((ty, ctx.clone()))
            }
            other => Err(format!("{UNSUPPORTED} `{other}`")),
        }
    }

    /// `DefaultLocals.settled`: a local a default value assigns is nil
    /// where the call passed the parameter, and may be either where the body
    /// is not checked for one call.
    fn default_locals_settled(&mut self, ctx: &Context, param: &Tree, value: &Tree) -> Context {
        let mut names = Vec::new();
        default_assigned(value, &mut names);
        if names.is_empty() {
            return ctx.clone();
        }
        let passed = self.default_passed(ctx, param);
        let nil = self.base_of(|k| k.nil);
        let mut env: TypeEnv = (*ctx.env).clone();
        for name in names {
            let Some(ty) = env.name(&name) else { continue };
            let settled = match passed {
                None => self.builder.factory.steep.union(&[ty, nil]),
                Some(true) => nil,
                Some(false) => ty,
            };
            env = env.assign_local_variable(&name, settled, None);
        }
        ctx.with_env(env)
    }

    /// `DefaultLocals.passed?`: whether the call the body is checked for
    /// passed `param`.
    fn default_passed(&self, ctx: &Context, param: &Tree) -> Option<bool> {
        let def_node = ctx.method.as_ref()?.def_node();
        let arguments = self.specialization_arguments(def_node)?;
        let name = sym(param.children.first())?;
        if param.kind == "kwoptarg" {
            return Some(
                arguments
                    .keywords
                    .iter()
                    .any(|(keyword, _)| *keyword == name),
            );
        }
        let args = def_node.node(if def_node.kind == "defs" { 2 } else { 1 })?;
        let index = nodes(args)
            .take_while(|arg| !std::ptr::eq(*arg, param))
            .filter(|arg| matches!(arg.kind, "arg" | "optarg"))
            .count();
        Some(arguments.positionals.len() > index)
    }

    /// `lvasgn(node, type)`.
    pub(crate) fn lvasgn_type(
        &mut self,
        ctx: &Context,
        node: &Tree,
        name: &str,
        ty: TypeId,
    ) -> Res<Pair> {
        if self.cast_lvar(name) {
            let any = self.base_of(|k| k.any);
            self.typing.borrow_mut().add_typing(node, any);
            return Ok((any, ctx.clone()));
        }
        let enforced = ctx.env.locals.get(name).and_then(|entry| entry.1);
        let mut ty = ty;
        if let Some(enforced) = enforced {
            let result = self.check_relation(ctx, ty, enforced)?;
            if result.failure() {
                let note = self.mismatch(
                    "Ruby::IncompatibleAssignment",
                    node,
                    enforced,
                    ty,
                    None,
                    &result,
                );
                self.typing.borrow_mut().add_noted_error(
                    "Ruby::IncompatibleAssignment",
                    node,
                    note,
                );
                ty = enforced;
            }
        }
        let env = ctx.env.assign_local_variable(name, ty, enforced);
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, ctx.with_env(env)))
    }
}

/// `DefaultLocals.assigned`: the locals a default value assigns, in order.
fn default_assigned(node: &Tree, out: &mut Vec<String>) {
    if node.kind == "lvasgn" {
        if let Some(name) = sym(node.children.first()) {
            out.push(name);
        }
    }
    for child in nodes(node) {
        default_assigned(child, out);
    }
}

fn head(ps: Option<&[(Pos, TypeId)]>) -> Option<(Pos, TypeId)> {
    ps.and_then(|ps| ps.first().copied())
}

fn tail(ps: Option<&[(Pos, TypeId)]>) -> Option<&[(Pos, TypeId)]> {
    ps.and_then(|ps| ps.get(1..)).filter(|ps| !ps.is_empty())
}
