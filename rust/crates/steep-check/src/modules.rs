//! `:class`, `:module` and `:sclass`: the bodies typed under the module
//! context `for_class`, `for_module` and `for_sclass` build.
//!
//! What a body leaves of the class states (`ObjectStates::ClassStates`,
//! `ClassMemos`) reads the constructor binding registry: the memos start
//! `nil` where the body begins, and the class's state is what the env knows
//! of them, and of the objects its ivars hold, where it ends.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;

use steep_rbs::definition::{Name, Res};
use steep_syntax::builder::Map;
use steep_syntax::{Child, Tree};
use steep_types::{Symbol, TypeId};

use crate::annotation::{Annotation, DynamicKind};
use crate::construction::{sym, Construction, Context, Pair};
use crate::type_env::TypeEnv;

/// `ModuleContext#defined_instance_methods` and `defined_module_methods`.
#[derive(Clone, Debug, Default)]
pub struct Defined {
    pub instance: BTreeSet<String>,
    pub module: BTreeSet<String>,
}

/// `AST::Annotation::Collection` of a class, module or `class << self`
/// body.
#[derive(Default)]
pub(crate) struct ModuleAnnots {
    pub(crate) vars: Vec<(String, TypeId)>,
    pub(crate) ivars: Vec<(String, TypeId)>,
    pub(crate) consts: Vec<(String, TypeId)>,
    pub(crate) methods: Vec<(String, TypeId)>,
    pub(crate) self_type: Option<TypeId>,
    /// `self_method_name`.
    pub(crate) self_method: Option<String>,
    instance_type: Option<TypeId>,
    module_type: Option<TypeId>,
    implements: Option<crate::annotation::ImplementsModule>,
    instance_dynamics: Vec<String>,
    module_dynamics: Vec<String>,
}

fn put(list: &mut Vec<(String, TypeId)>, name: &str, ty: TypeId) {
    match list.iter_mut().find(|(n, _)| n == name) {
        Some(slot) => slot.1 = ty,
        None => list.push((name.to_string(), ty)),
    }
}

/// `implement_module`: the module the body implements, its type parameter
/// names, and whether it is the singleton.
struct Implement {
    name: Name,
    args: Vec<Symbol>,
    singleton: bool,
}

/// A `ModuleContext`, as the port's `Context` keeps it.
struct Module {
    instance_type: TypeId,
    module_type: TypeId,
    class_name: Option<Rc<str>>,
    instance_definition: Option<(Rc<str>, bool)>,
    module_definition: Option<Rc<str>>,
    implement_name: Option<(Rc<str>, bool)>,
}

impl Construction<'_, '_> {
    pub(crate) fn module_annotations(&mut self, nesting: &[Name], node: &Tree) -> ModuleAnnots {
        let list: Vec<Annotation> = match self.source.annotations.get(&(node as *const Tree)) {
            Some(list) => list.clone(),
            None => return ModuleAnnots::default(),
        };
        let mut annots = ModuleAnnots::default();
        for annotation in list {
            match annotation {
                Annotation::VarType { name, ty } => {
                    let ty = self.absolute_type_in(ty, nesting);
                    put(&mut annots.vars, &name, ty);
                }
                Annotation::IvarType { name, ty } => {
                    let ty = self.absolute_type_in(ty, nesting);
                    put(&mut annots.ivars, &name, ty);
                }
                Annotation::ConstType { name, ty } => {
                    let ty = self.absolute_type_in(ty, nesting);
                    put(&mut annots.consts, &name, ty);
                }
                Annotation::MethodType { name, ty } => {
                    let ty = self.absolute_type_in(ty, nesting);
                    put(&mut annots.methods, &name, ty);
                }
                Annotation::SelfType(ty) => {
                    annots.self_type = Some(self.absolute_type_in(ty, nesting))
                }
                Annotation::SelfMethod { ty, method } => {
                    annots.self_type = Some(self.absolute_type_in(ty, nesting));
                    annots.self_method = Some(method);
                }
                Annotation::InstanceType(ty) => {
                    annots.instance_type = Some(self.absolute_type_in(ty, nesting))
                }
                Annotation::ModuleType(ty) => {
                    annots.module_type = Some(self.absolute_type_in(ty, nesting))
                }
                Annotation::Implements(names) => annots.implements = names.last().cloned(),
                Annotation::Dynamic(names) => {
                    for (name, kind) in names {
                        if matches!(kind, DynamicKind::Instance | DynamicKind::ModuleInstance) {
                            annots.instance_dynamics.push(name.clone());
                        }
                        if matches!(kind, DynamicKind::Module | DynamicKind::ModuleInstance) {
                            annots.module_dynamics.push(name);
                        }
                    }
                }
                Annotation::ReturnType(_) | Annotation::BlockType(_) | Annotation::BreakType(_) => {
                }
            }
        }
        annots
    }

    fn named(
        &mut self,
        kind: fn(&crate::types::Kinds) -> Symbol,
        name: &str,
        args: &[TypeId],
    ) -> TypeId {
        let k = kind(&self.builder.factory.steep.k);
        self.builder.factory.steep.intern(k, name, args)
    }

    /// `absolute_name` in the nesting `ctx` is read in.
    fn absolute_name(&self, ctx: &Context, name: &str) -> Name {
        let context: Vec<Name> = ctx.nesting.iter().flatten().flatten().cloned().collect();
        match self
            .builder
            .factory
            .builder
            .env()
            .resolve_type_name(name, &context)
        {
            Some(resolved) => resolved,
            None if name.starts_with("::") => Rc::from(name),
            None => Rc::from(format!("::{name}").as_str()),
        }
    }

    /// `implement_module`.
    fn implement_module(
        &mut self,
        ctx: &Context,
        module_name: Option<&str>,
        super_name: Option<&str>,
        annots: &ModuleAnnots,
    ) -> Res<Option<Implement>> {
        if let Some(annotation) = &annots.implements {
            let name = self.absolute_name(ctx, &annotation.name);
            if !self.builder.factory.builder.env().is_module_name(&name) {
                return Ok(None);
            }
            let args = annotation
                .args
                .iter()
                .map(|a| self.builder.factory.steep.types.symbol(a))
                .collect();
            return Ok(Some(Implement {
                name,
                args,
                singleton: annotation.singleton,
            }));
        }
        let Some(name) = module_name.or(super_name) else {
            return Ok(None);
        };
        if !self.builder.factory.builder.env().is_module_name(name) {
            return Ok(None);
        }
        let name: Name = Rc::from(name);
        let args = self
            .builder
            .factory
            .builder
            .class_type_param_bounds(&name)
            .into_iter()
            .map(|(param, _)| self.builder.factory.steep.types.symbol(&param))
            .collect();
        Ok(Some(Implement {
            name,
            args,
            singleton: false,
        }))
    }

    /// `default_module_context`.
    fn default_module_context(
        &mut self,
        ctx: &Context,
        implement: Option<&Implement>,
    ) -> Res<Module> {
        let Some(implement) = implement else {
            let instance_type = self.instance("::Object");
            let module_type = self.named(|k| k.singleton, "::Object", &[]);
            return Ok(Module {
                instance_type,
                module_type,
                class_name: ctx.class_name.clone(),
                instance_definition: None,
                module_definition: None,
                implement_name: None,
            });
        };
        let name = implement.name.clone();
        let implement_name = Some((name.clone(), implement.singleton));
        if implement.singleton {
            self.builder.factory.builder.build_singleton(&name)?;
            let instance_type = self.named(|k| k.singleton, &name, &[]);
            let module_type = if self.builder.factory.builder.env().is_module(&name) {
                self.instance("::Module")
            } else {
                self.instance("::Class")
            };
            return Ok(Module {
                instance_type,
                module_type,
                class_name: Some(name.clone()),
                instance_definition: Some((name, true)),
                module_definition: None,
                implement_name,
            });
        }
        self.builder.factory.builder.build_instance(&name)?;
        self.builder.factory.builder.build_singleton(&name)?;
        let args: Vec<TypeId> = implement
            .args
            .iter()
            .map(|&arg| {
                let k = self.builder.factory.steep.k.var;
                let text = self.builder.factory.steep.types.text(arg).to_string();
                self.builder.factory.steep.intern(k, &text, &[])
            })
            .collect();
        let instance_type = self.named(|k| k.name_instance, &name, &args);
        let module_type = self.named(|k| k.singleton, &name, &[]);
        Ok(Module {
            instance_type,
            module_type,
            class_name: Some(name.clone()),
            instance_definition: Some((name.clone(), false)),
            module_definition: Some(name),
            implement_name,
        })
    }

    /// The type parameters of the class `name`, with their upper bounds
    /// (`TypeVariableContext.new(definition.type_params_decl)`).
    fn class_bounds(&mut self, name: &str) -> Vec<(Symbol, Option<TypeId>)> {
        let bounds = self.builder.factory.builder.class_type_param_bounds(name);
        bounds
            .into_iter()
            .map(|(param, upper)| {
                let param = self.builder.factory.steep.types.symbol(&param);
                (param, upper.map(|upper| self.builder.factory.ty(upper)))
            })
            .collect()
    }

    /// The env a module body starts with: its annotations and the
    /// variables `definition` declares.
    fn module_env(
        &mut self,
        annots: &ModuleAnnots,
        definition: Option<(Rc<str>, bool)>,
        ivar_annotations: bool,
    ) -> Res<TypeEnv> {
        let mut env = TypeEnv::default();
        for (name, ty) in &annots.consts {
            env.constant_types.insert(name.clone(), *ty);
        }
        let locals: Vec<(String, (TypeId, Option<TypeId>))> = annots
            .vars
            .iter()
            .map(|(name, ty)| (name.clone(), (*ty, Some(*ty))))
            .collect();
        let env = env.merge_locals(&locals);
        let definition = match definition {
            Some((name, singleton)) => Some(if singleton {
                self.builder.factory.builder.build_singleton(&name)?
            } else {
                self.builder.factory.builder.build_instance(&name)?
            }),
            None => None,
        };
        let env = self.import_definition_ivars(env, definition.as_deref(), false)?;
        let env = self.import_definition_cvars(env, definition.as_deref())?;
        Ok(if ivar_annotations {
            env.with_ivar_declarations(&annots.ivars, true)
        } else {
            env
        })
    }

    fn module_body_context(
        &mut self,
        module: Module,
        env: TypeEnv,
        self_type: TypeId,
        nesting: steep_rbs::constant_resolver::ContextKey,
        type_variables: Vec<(Symbol, Option<TypeId>)>,
        annots: &ModuleAnnots,
    ) -> Context {
        Context {
            env: Rc::new(env),
            self_type,
            instance_type: Some(module.instance_type),
            module_type: Some(module.module_type),
            method: None,
            type_variables,
            constant_context: nesting.clone(),
            nesting: Some(nesting),
            class_name: module.class_name,
            instance_definition: module.instance_definition,
            annotated_methods: Rc::from(annots.methods.clone()),
            block_body_type: None,
            reopened_modules: Default::default(),
            break_context: None,
            module_definition: module.module_definition,
            implement_name: module.implement_name,
            defined: Rc::new(RefCell::new(Defined::default())),
        }
    }

    /// `for_class`.
    fn for_class(
        &mut self,
        ctx: &Context,
        node: &Tree,
        class_name: Option<&str>,
        super_name: Option<&str>,
    ) -> Res<(Context, ModuleAnnots)> {
        let mut nesting = ctx.nesting.clone().unwrap_or_default();
        nesting.push(class_name.map(Rc::from));
        let names: Vec<Name> = nesting.iter().flatten().cloned().collect();
        let annots = self.module_annotations(&names, node);
        let implement = self.implement_module(ctx, class_name, super_name, &annots)?;
        let mut module = self.default_module_context(ctx, implement.as_ref())?;
        match &implement {
            Some(implement) => {
                if let Some(super_name) = super_name {
                    if *implement.name == *self.absolute_name(ctx, super_name) {
                        module.instance_definition = None;
                        module.module_definition = None;
                    }
                }
                let env = self.builder.factory.builder.env();
                if !env.is_class(&implement.name) && env.is_module(&implement.name) {
                    let note = class_module_mismatch(node.kind, &implement.name);
                    self.typing.borrow_mut().add_noted_error(
                        "Ruby::ClassModuleMismatch",
                        node,
                        note,
                    );
                }
            }
            None => {
                module.instance_type = self.instance("::Object");
                module.module_type = self.named(|k| k.singleton, "::Object", &[]);
            }
        }
        if let Some(ty) = annots.instance_type {
            module.instance_type = ty;
        }
        if let Some(ty) = annots.module_type {
            module.module_type = ty;
        }
        if let Some(ty) = annots.self_type {
            module.module_type = ty;
        }
        let class_name = module
            .class_name
            .clone()
            .ok_or("a module context's class name")?;
        self.builder.factory.builder.build_instance(&class_name)?;
        let bounds = self.class_bounds(&class_name);
        let env = self.module_env(&annots, Some((class_name, true)), false)?;
        let self_type = module.module_type;
        let ctx = self.module_body_context(module, env, self_type, nesting, bounds, &annots);
        Ok((ctx, annots))
    }

    /// `for_module`.
    fn for_module(
        &mut self,
        ctx: &Context,
        node: &Tree,
        module_name: Option<&str>,
    ) -> Res<(Context, ModuleAnnots)> {
        let mut nesting = ctx.nesting.clone().unwrap_or_default();
        nesting.push(module_name.map(Rc::from));
        let names: Vec<Name> = nesting.iter().flatten().cloned().collect();
        let annots = self.module_annotations(&names, node);
        let implement = self.implement_module(ctx, module_name, None, &annots)?;
        let mut module = self.default_module_context(ctx, implement.as_ref())?;
        match &implement {
            None => {
                module.module_type = self.instance("::Module");
                module.instance_type = self.instance("::BasicObject");
            }
            Some(implement) => {
                let is_module = self
                    .builder
                    .factory
                    .builder
                    .env()
                    .is_module(&implement.name);
                if is_module {
                    let mut types = vec![self.instance("::Object")];
                    for (name, args) in self
                        .builder
                        .factory
                        .builder
                        .env()
                        .module_self_types(&implement.name)
                    {
                        let args: Vec<TypeId> =
                            args.iter().map(|&a| self.builder.factory.ty(a)).collect();
                        let ty = if name.split("::").last().is_some_and(|n| n.starts_with('_')) {
                            self.named(|k| k.interface, &name, &args)
                        } else {
                            self.named(|k| k.name_instance, &name, &args)
                        };
                        types.push(ty);
                    }
                    types.push(module.instance_type);
                    module.instance_type = self.builder.factory.steep.intersection(&types);
                } else if self.builder.factory.builder.env().is_class(&implement.name) {
                    let note = class_module_mismatch(node.kind, &implement.name);
                    self.typing.borrow_mut().add_noted_error(
                        "Ruby::ClassModuleMismatch",
                        node,
                        note,
                    );
                }
            }
        }
        if let Some(ty) = annots.instance_type {
            module.instance_type = ty;
        }
        if let Some(ty) = annots.module_type {
            module.module_type = ty;
        }
        if let Some(ty) = annots.self_type {
            module.module_type = ty;
        }
        let bounds = match &implement {
            Some(implement) => {
                let name = implement.name.clone();
                self.builder.factory.builder.build_instance(&name)?;
                self.class_bounds(&name)
            }
            None => Vec::new(),
        };
        let definition = module.module_definition.clone().map(|name| (name, true));
        let env = self.module_env(&annots, definition, true)?;
        let self_type = module.module_type;
        let ctx = self.module_body_context(module, env, self_type, nesting, bounds, &annots);
        Ok((ctx, annots))
    }

    /// The class or module name a `class`/`module` node declares, typed.
    fn declared_name(
        &mut self,
        ctx: &Context,
        name_node: &Tree,
        kind: &'static str,
    ) -> Res<(Context, Option<String>)> {
        if name_node.kind != "const" {
            let (_, ctx) = self.synthesize(ctx, name_node, None, false)?;
            return Ok((ctx, None));
        }
        let name = sym(name_node.children.get(1)).ok_or("constant name")?;
        let parent = name_node.node(0);
        if let Some(annotated) = Self::module_name_from_node(parent, &name)
            .and_then(|full| ctx.env.constant_types.get(&full).copied())
        {
            let ctx = self.synthesize_children(ctx, name_node)?;
            self.typing.borrow_mut().add_typing(name_node, annotated);
            return Ok((ctx, None));
        }
        let (ctx, found) = match (parent, &ctx.nesting) {
            (Some(_), _) | (None, None) => {
                let (_, ctx, found) = self.synthesize_constant(
                    ctx,
                    Some(name_node),
                    parent,
                    &name,
                    Some((name_node, kind)),
                )?;
                (ctx, found)
            }
            (None, Some(nesting)) => {
                let found = match nesting.last() {
                    Some(Some(parent_nesting)) => self
                        .resolver
                        .borrow()
                        .table_children(parent_nesting)
                        .and_then(|children| children.get(&name).cloned().flatten()),
                    _ => None,
                };
                match found {
                    Some(constant) => (ctx.clone(), Some(constant.name.to_string())),
                    None => {
                        self.typing.borrow_mut().add_noted_error(
                            "Ruby::UnknownConstant",
                            name_node,
                            crate::construction::unknown_constant(kind, &name),
                        );
                        let any = self.any();
                        self.typing.borrow_mut().add_typing(name_node, any);
                        (ctx.clone(), None)
                    }
                }
            }
        };
        if let Some(found) = &found {
            let location = name_node.loc.as_ref().and_then(|l| l.expression);
            self.check_deprecation_constant(found, name_node, location);
        }
        Ok((ctx, found))
    }

    /// The module type typed at the name node, or untyped where there is
    /// none.
    fn type_declared_name(&mut self, body: &Context, name_node: &Tree) {
        match body.module_type {
            Some(module_type) => self.typing.borrow_mut().add_typing(name_node, module_type),
            None => {
                self.fallback_to_any(name_node, body.clone());
            }
        }
    }

    /// `ClassStates.entered`: the body starts knowing the outer class
    /// states but its own, with its memos `nil` (`ClassMemos.entered_class`).
    fn class_states_entered(
        &mut self,
        body: &Context,
        outer: &Context,
        inherited_runs: bool,
    ) -> Res<Context> {
        let mut states = outer.env.class_states.clone();
        let steep = &self.builder.factory.steep;
        if steep.kind(body.self_type) == steep.k.singleton {
            states.shift_remove(steep.types.text(steep.atom(body.self_type)));
        }
        let mut env = (*body.env).clone();
        env.class_states = states;
        self.entered_class(body.with_env(env), inherited_runs)
    }

    /// `Inherited.runs?`: the class is created by this body, the one the
    /// project writes, under a superclass whose ancestry defines `inherited`
    /// in the project.
    fn inherited_runs(&mut self, body: &Context, super_node: Option<&Tree>) -> Res<bool> {
        let steep = &self.builder.factory.steep;
        if super_node.is_none_or(|node| node.kind != "const")
            || steep.kind(body.self_type) != steep.k.singleton
        {
            return Ok(false);
        }
        let singleton = steep.types.text(steep.atom(body.self_type)).to_string();
        if self.bindings.borrow().class_body_count(&singleton) > 1 {
            return Ok(false);
        }
        let Some(ancestors) = self
            .builder
            .factory
            .builder
            .ancestor_chain(&singleton, true)
        else {
            return Ok(false);
        };
        Ok(ancestors
            .iter()
            .skip(1)
            .any(|(name, _)| self.bindings.borrow().defines(name, "inherited", true)))
    }

    /// `Inherited.body_exit`'s hook run: the body starts with
    /// `Superclass.send(:inherited, self)` checked. `left_by_hook` reads the
    /// hook's exit from the specializations store, which is empty here, so
    /// the class keeps what the call's check left in the env.
    fn run_inherited_hook(&mut self, entered: &Context, super_node: &Tree) -> Res<Context> {
        let hook = Box::new(inherited_hook_call(super_node));
        let result = self.synthesize(entered, &hook, None, false);
        self.typing.borrow_mut().keep(hook);
        Ok(result?.1)
    }

    /// `ClassMemos.record_hash_exits`: what each hash memo of the class
    /// holds where its body ends, for a method run after it.
    fn record_hash_exits(&mut self, exit: &Context) {
        let steep = &self.builder.factory.steep;
        if steep.kind(exit.self_type) != steep.k.singleton {
            return;
        }
        let singleton = steep.types.text(steep.atom(exit.self_type)).to_string();
        let mut ivars: Vec<String> = Vec::new();
        for (_, _, body) in self.class_side_bodies(&singleton).iter() {
            if let Some(ivar) = body.as_ref().and_then(|body| body.memoized_hash.clone()) {
                if !ivars.contains(&ivar.0) {
                    ivars.push(ivar.0);
                }
            }
        }
        if ivars.is_empty() {
            return;
        }
        let left = ivars
            .into_iter()
            .map(|ivar| {
                let ty = exit.env.name(&ivar);
                (ivar, ty)
            })
            .collect();
        self.typing.borrow_mut().add_class_exit(singleton, left);
    }

    /// `ClassStates.left`: the outer env, holding the class states the body
    /// left: its own, the objects its ivars hold that it keeps and its memos
    /// still `nil` or holding a record, where there is any.
    fn class_states_left(
        &mut self,
        outer: &Context,
        exit: Option<&Context>,
        node: &Tree,
    ) -> Res<Context> {
        let Some(exit) = exit else {
            return Ok(outer.clone());
        };
        self.record_hash_exits(exit);
        let mut states = exit.env.class_states.clone();
        let steep = &self.builder.factory.steep;
        if steep.kind(exit.self_type) == steep.k.singleton {
            let singleton = steep.types.text(steep.atom(exit.self_type)).to_string();
            let coded = !self.inert_body(node);
            self.typing
                .borrow_mut()
                .add_defined_class(singleton.clone(), coded);
            let mut ivars = self.class_held(exit, &singleton)?;
            for (ivar, ty) in self.memo_values(exit)? {
                let steep = &self.builder.factory.steep;
                let kind = steep.kind(ty);
                if kind != steep.k.nil && kind != steep.k.record {
                    continue;
                }
                match ivars.iter_mut().find(|(name, _)| *name == ivar) {
                    Some(slot) => slot.1 = ty,
                    None => ivars.push((ivar, ty)),
                }
            }
            if ivars.is_empty() {
                states.shift_remove(&singleton);
            } else {
                states.insert(singleton, ivars);
            }
        }
        let mut env = (*outer.env).clone();
        env.class_states = states;
        Ok(outer.with_env(env))
    }

    /// `BodyCode.inert?`: whether a `class`/`module` body sets nothing on
    /// the class.
    fn inert_body(&self, node: &Tree) -> bool {
        if node.kind != "module" && node.node(1).is_some() {
            return false;
        }
        let body = match node.children.last() {
            Some(Child::Node(body)) => Some(body),
            _ => None,
        };
        if self.runs_pruned_def(body) {
            return false;
        }
        let typing = self.typing.borrow();
        let steep = &self.builder.factory.steep;
        let mixed = |argument: &Tree, _: &[String]| -> Vec<String> {
            typing
                .type_of(argument)
                .filter(|&ty| steep.kind(ty) == steep.k.singleton)
                .map(|ty| {
                    let name = steep.types.text(steep.atom(ty));
                    vec![name.trim_start_matches("::").to_string()]
                })
                .unwrap_or_default()
        };
        match crate::constructor_bindings::helpers::code(body, &[], &mixed) {
            None => true,
            Some(crate::constructor_bindings::helpers::Code::Runs) => false,
            Some(crate::constructor_bindings::helpers::Code::Mixins(mixins)) => {
                let bindings = self.bindings.borrow();
                mixins.iter().any(|mixed| bindings.inert(mixed))
            }
        }
    }

    /// Whether `BodyCode.code` meets a `def` the check leaves out, which
    /// `Source.delete_defs` turns into an expression that runs.
    fn runs_pruned_def(&self, body: Option<&Tree>) -> bool {
        crate::constructor_bindings::helpers::each_stmt(body)
            .into_iter()
            .any(|stmt| match stmt.kind {
                "def" | "defs" => self.pruned(stmt),
                "module" => self.runs_pruned_def(stmt.node(1)),
                "class" if stmt.node(1).is_none() => self.runs_pruned_def(stmt.node(2)),
                _ => false,
            })
    }

    fn with_bounds<T>(&mut self, ctx: &Context, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        let bounds = ctx.upper_bounds().map(|(n, t)| (n, Some(t))).collect();
        self.builder.push_bounds(0, bounds);
        let result = f(self);
        self.builder.pop_bounds(0);
        result
    }

    pub(crate) fn synthesize_class(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        let name_node = node.node(0).ok_or("class name")?;
        let (constr, class_name) = self.declared_name(ctx, name_node, "class")?;
        if let Some(class_name) = &class_name {
            self.typing
                .borrow_mut()
                .add_definition(class_name, name_node);
        }
        let super_name = match node.node(1) {
            Some(super_node) if super_node.kind == "const" => {
                let name = sym(super_node.children.get(1)).ok_or("superclass name")?;
                let (_, _, found) = self.synthesize_constant(
                    &constr,
                    Some(super_node),
                    super_node.node(0),
                    &name,
                    Some((super_node, "class")),
                )?;
                if let Some(found) = &found {
                    self.typing.borrow_mut().add_superclass(found, super_node);
                }
                found
            }
            Some(super_node) => {
                self.synthesize(&constr, super_node, None, false)?;
                None
            }
            None => None,
        };
        let (body, annots) =
            self.for_class(ctx, node, class_name.as_deref(), super_name.as_deref())?;
        let exit = self.with_bounds(&body, |this| {
            this.type_declared_name(&body, name_node);
            this.typing.borrow_mut().set_node_cursor(node, &body);
            this.typing.borrow_mut().set_body_cursor(node, &body);
            let super_node = node.node(1);
            let runs = this.inherited_runs(&body, super_node)?;
            let mut entered = this.class_states_entered(&body, ctx, runs)?;
            if let (true, Some(super_node)) = (runs, super_node) {
                entered = this.run_inherited_hook(&entered, super_node)?;
            }
            let exit = match node.node(2) {
                Some(statements) => Some(this.synthesize(&entered, statements, None, false)?.1),
                None => runs.then_some(entered),
            };
            if body.implement_name.is_some() && !namespace_module(node) {
                this.validate_method_definitions(&body, node, &annots)?;
            }
            Ok(exit)
        })?;
        let outer = self.class_states_left(ctx, exit.as_ref(), node)?;
        let nil = self.base_of(|k| k.nil);
        self.typing.borrow_mut().add_typing(node, nil);
        Ok((nil, outer))
    }

    pub(crate) fn synthesize_module(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        let name_node = node.node(0).ok_or("module name")?;
        let (_, module_name) = self.declared_name(ctx, name_node, "module")?;
        if let Some(module_name) = &module_name {
            self.typing
                .borrow_mut()
                .add_definition(module_name, name_node);
        }
        let (body, annots) = self.for_module(ctx, node, module_name.as_deref())?;
        let exit = self.with_bounds(&body, |this| {
            this.type_declared_name(&body, name_node);
            this.typing.borrow_mut().set_node_cursor(node, &body);
            this.typing.borrow_mut().set_body_cursor(node, &body);
            let exit = match node.node(1) {
                Some(statements) => {
                    let entered = this.class_states_entered(&body, ctx, false)?;
                    Some(this.synthesize(&entered, statements, None, false)?.1)
                }
                None => None,
            };
            if body.implement_name.is_some() && !namespace_module(node) {
                this.validate_method_definitions(&body, node, &annots)?;
            }
            Ok(exit)
        })?;
        let outer = self.class_states_left(ctx, exit.as_ref(), node)?;
        let nil = self.base_of(|k| k.nil);
        self.typing.borrow_mut().add_typing(node, nil);
        Ok((nil, outer))
    }

    pub(crate) fn synthesize_sclass(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        let receiver = node.node(0).ok_or("sclass receiver")?;
        let (ty, constr) = self.synthesize(ctx, receiver, None, false)?;
        let nil = self.base_of(|k| k.nil);
        let Some(body) = self.for_sclass(ctx, node, ty)? else {
            let header = format!(
                "sclass receiver must be instance type or singleton type, but type given `{}`",
                self.type_s(ty)
            );
            self.typing.borrow_mut().add_noted_error(
                "Ruby::UnsupportedSyntax",
                node,
                crate::construction::Note::says(header),
            );
            self.typing.borrow_mut().add_typing(node, nil);
            return Ok((nil, constr));
        };
        self.typing.borrow_mut().set_node_cursor(node, &body);
        self.typing.borrow_mut().set_body_cursor(node, &body);
        self.with_bounds(&body, |this| {
            if let Some(statements) = node.node(1) {
                this.synthesize(&body, statements, None, false)?;
            }
            Ok(())
        })?;
        if let (Some((instance, _)), Some(module)) =
            (&body.instance_definition, &ctx.module_definition)
        {
            if instance == module {
                let defined = body.defined.borrow().instance.clone();
                ctx.defined.borrow_mut().module.extend(defined);
            }
        }
        self.typing.borrow_mut().add_typing(node, nil);
        Ok((nil, constr))
    }

    /// `for_sclass`: `None` where the receiver is neither an instance nor a
    /// class object.
    fn for_sclass(&mut self, ctx: &Context, node: &Tree, ty: TypeId) -> Res<Option<Context>> {
        let names: Vec<Name> = ctx.nesting.iter().flatten().flatten().cloned().collect();
        let annots = self.module_annotations(&names, node);
        let instance_type = if self.is_kind(ty, |k| k.self_type) {
            ctx.self_type()
        } else {
            ty
        };
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(instance_type);
        let name: Rc<str> = Rc::from(steep.types.text(steep.atom(instance_type)));
        let (module_type, instance_definition, module_definition) = if kind == steep.k.singleton {
            let env = self.builder.factory.builder.env();
            let module_type = if env.is_module(&name) {
                self.instance("::Module")
            } else if env.is_class(&name) {
                self.instance("::Class")
            } else {
                return Err(format!("no constant entry for {name}"));
            };
            (module_type, (name.clone(), true), None)
        } else if kind == steep.k.name_instance {
            let module_type = self.named(|k| k.singleton, &name, &[]);
            (module_type, (name.clone(), false), Some(name.clone()))
        } else {
            return Ok(None);
        };
        let module = Module {
            instance_type: annots.instance_type.unwrap_or(instance_type),
            module_type: annots
                .self_type
                .or(annots.module_type)
                .unwrap_or(module_type),
            class_name: ctx.class_name.clone(),
            instance_definition: Some(instance_definition.clone()),
            module_definition,
            implement_name: None,
        };
        let env = self.module_env(&annots, Some(instance_definition), false)?;
        let shown = annots.self_type.unwrap_or(ty);
        let steep = &self.builder.factory.steep;
        let self_type = if steep.kind(shown) == steep.k.name_instance {
            let name = steep.types.text(steep.atom(shown)).to_string();
            self.named(|k| k.singleton, &name, &[])
        } else if steep.kind(shown) == steep.k.singleton {
            self.instance("::Class")
        } else {
            self.named(|k| k.singleton, "::Class", &[])
        };
        let nesting = ctx.nesting.clone().unwrap_or_default();
        let mut body =
            self.module_body_context(module, env, self_type, nesting, Vec::new(), &annots);
        body.constant_context = ctx.constant_context.clone();
        body.nesting = ctx.nesting.clone();
        Ok(Some(body))
    }

    /// `validate_method_definitions`.
    fn validate_method_definitions(
        &mut self,
        body: &Context,
        node: &Tree,
        annots: &ModuleAnnots,
    ) -> Res<()> {
        let Some((name, singleton)) = body.implement_name.clone() else {
            return Ok(());
        };
        if singleton {
            return Ok(());
        }
        let env = self.builder.factory.builder.env();
        if !env.is_module_name(&name) {
            return Err(format!("no module entry for {name}"));
        }
        if env.member_decl_count(&name) != 1 {
            return Ok(());
        }
        let implemented =
            |definition: &steep_rbs::definition::Definition, owner: &str, skip_new: bool| {
                definition
                    .methods()
                    .into_iter()
                    .filter(|(method_name, method)| {
                        !(skip_new && &***method_name == "new")
                            && method
                                .defs()
                                .last()
                                .and_then(|d| d.implemented_in())
                                .is_some_and(|i| **i == *owner)
                    })
                    .map(|(method_name, _)| method_name.to_string())
                    .collect::<Vec<String>>()
            };
        let expected_instance = match &body.instance_definition {
            Some((owner, singleton)) => {
                let definition = if *singleton {
                    self.builder.factory.builder.build_singleton(owner)?
                } else {
                    self.builder.factory.builder.build_instance(owner)?
                };
                implemented(&definition, owner, false)
            }
            None => Vec::new(),
        };
        let expected_module = match &body.module_definition {
            Some(owner) => {
                let definition = self.builder.factory.builder.build_singleton(owner)?;
                implemented(&definition, owner, true)
            }
            None => Vec::new(),
        };
        let own = body.class_name.as_deref() == Some(&*name);
        let defined = body.defined.borrow().clone();
        let mut typing = self.typing.borrow_mut();
        for method in &expected_instance {
            if !defined.instance.contains(method)
                && !annots.instance_dynamics.contains(method)
                && own
            {
                typing.add_noted_error(
                    "Ruby::MethodDefinitionMissing",
                    node,
                    definition_missing(&name, "#", method),
                );
            }
        }
        for method in &expected_module {
            if !defined.module.contains(method) && !annots.module_dynamics.contains(method) && own {
                typing.add_noted_error(
                    "Ruby::MethodDefinitionMissing",
                    node,
                    definition_missing(&name, ".", method),
                );
            }
        }
        for method in &annots.instance_dynamics {
            if !expected_instance.contains(method) {
                typing.add_noted_error(
                    "Ruby::UnexpectedDynamicMethod",
                    node,
                    unknown_dynamic(method),
                );
            }
        }
        for method in &annots.module_dynamics {
            if !expected_module.contains(method) {
                typing.add_noted_error(
                    "Ruby::UnexpectedDynamicMethod",
                    node,
                    unknown_dynamic(method),
                );
            }
        }
        Ok(())
    }
}

/// `namespace_module?`: a body that holds nothing but classes and modules.
fn namespace_module(node: &Tree) -> bool {
    let Some(Child::Node(body)) = node.children.last() else {
        return false;
    };
    let nodes: Vec<&Tree> = if body.kind == "begin" {
        crate::local_assignments::nodes(body).collect()
    } else {
        vec![body]
    };
    !nodes.is_empty()
        && nodes
            .iter()
            .all(|n| n.kind == "class" || n.kind == "module")
}

/// `Inherited.hook_call`: `Superclass.send(:inherited, self)`, written where
/// the superclass is.
fn inherited_hook_call(super_node: &Tree) -> Tree {
    let range = super_node.loc.as_ref().and_then(|map| map.expression);
    let leaf = |kind: &'static str, children: Vec<Child>| Tree {
        kind,
        children,
        loc: Some(Map::new("", range, &[])),
    };
    Tree {
        kind: "send",
        children: vec![
            Child::Node(super_node.clone()),
            Child::Sym(b"send".to_vec()),
            Child::Node(leaf("sym", vec![Child::Sym(b"inherited".to_vec())])),
            Child::Node(leaf("self", vec![])),
        ],
        loc: Some(Map::new(
            "Send",
            range,
            &[
                ("dot", None),
                ("selector", range),
                ("begin", None),
                ("end", None),
            ],
        )),
    }
}

/// `Diagnostic::Ruby::MethodDefinitionMissing`.
fn definition_missing(
    module_name: &str,
    separator: &str,
    method: &str,
) -> crate::construction::Note {
    crate::construction::Note {
        actual: None,
        detail: None,
        header: Some(format!(
            "Cannot find implementation of method `{module_name}{separator}{method}`"
        )),
        range: None,
    }
}

/// `Diagnostic::Ruby::UnexpectedDynamicMethod`.
fn unknown_dynamic(method: &str) -> crate::construction::Note {
    crate::construction::Note::says(format!(
        "@dynamic annotation contains unknown method name `{method}`"
    ))
}

/// `Diagnostic::Ruby::ClassModuleMismatch` of a `class` or `module` node.
fn class_module_mismatch(kind: &str, name: &str) -> crate::construction::Note {
    crate::construction::Note::says(if kind == "module" {
        format!("{name} is declared as a class in RBS")
    } else {
        format!("{name} is declared as a module in RBS")
    })
}
