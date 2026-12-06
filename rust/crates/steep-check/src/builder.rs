//! `Steep::Interface::Builder`: the shape of a type, built from the RBS
//! definitions of the classes and interfaces it names.
//!
//! A union's and an intersection's shape folds its members' overloads with
//! `MethodType.union` and `.intersection`, which ask `Subtyping::Check`: the
//! builder holds the checks (`subtyping.rs`) and the folds (`fold.rs`).

use std::collections::HashMap;
use std::rc::Rc;

use steep_rbs::ast::MethodKind;
use steep_rbs::definition::{MemberKind, Name, Res, TypeDef};
use steep_types::{Symbol, TypeId};

use crate::factory::Factory;
use crate::shape::{Entry, MethodDef, Overload, Shape};
use crate::subtyping::CheckState;
use crate::types::Substitution;

/// `Interface::Builder::Config`.
#[derive(Clone, Default)]
pub struct Config {
    pub self_type: Option<TypeId>,
    pub class_type: Option<TypeId>,
    pub instance_type: Option<TypeId>,
    pub variable_bounds: HashMap<Symbol, TypeId>,
}

impl Config {
    fn subst(&self) -> Option<Substitution> {
        (self.self_type.is_some() || self.class_type.is_some() || self.instance_type.is_some())
            .then(|| Substitution {
                dictionary: Vec::new(),
                instance_type: self.instance_type,
                module_type: self.class_type,
                self_type: self.self_type,
            })
    }
}

pub struct Builder<'a> {
    pub factory: Factory<'a>,
    implicitly_returns_nil: bool,
    object_shapes: HashMap<Name, Shape>,
    singleton_shapes: HashMap<Name, Shape>,
    closed_shapes: HashMap<TypeId, Option<Shape>>,
    union_shapes: HashMap<TypeId, Shape>,
    pub(crate) checks: Vec<CheckState>,
}

impl<'a> Builder<'a> {
    pub fn new(factory: Factory<'a>, implicitly_returns_nil: bool) -> Builder<'a> {
        Builder {
            factory,
            implicitly_returns_nil,
            object_shapes: HashMap::new(),
            singleton_shapes: HashMap::new(),
            closed_shapes: HashMap::new(),
            union_shapes: HashMap::new(),
            checks: vec![CheckState::default()],
        }
    }

    /// `body` run on this builder's factory with shape and subtyping caches
    /// of its own, as on a new `Interface::Builder` over the same factory.
    /// Drops what `Subtyping::Check` has cached: `Check#cache` answers a
    /// relation by what an earlier query found, even one asked while a
    /// variable was still being solved.
    pub fn reset_check_cache(&mut self) {
        self.checks = vec![CheckState::default()];
    }

    pub fn with_fresh_caches<T>(&mut self, body: impl FnOnce(&mut Self) -> T) -> T {
        let saved = (
            std::mem::take(&mut self.object_shapes),
            std::mem::take(&mut self.singleton_shapes),
            std::mem::take(&mut self.closed_shapes),
            std::mem::take(&mut self.union_shapes),
            std::mem::replace(&mut self.checks, vec![CheckState::default()]),
        );
        let result = body(self);
        self.object_shapes = saved.0;
        self.singleton_shapes = saved.1;
        self.closed_shapes = saved.2;
        self.union_shapes = saved.3;
        self.checks = saved.4;
        result
    }

    /// `Builder#shape`.
    pub fn shape(&mut self, ty: TypeId, config: &Config) -> Res<Option<Shape>> {
        if self.closed_shape(ty)? {
            return self.closed(ty, config);
        }
        let Some(shape) = self.raw_shape(ty, config)? else {
            return Ok(None);
        };
        if self.factory.steep.mentions_self(ty) {
            return Ok(Some(shape));
        }
        Ok(Some(match config.subst() {
            Some(s) => self.shape_subst(&shape, s, None),
            None => shape,
        }))
    }

    fn closed_shape(&mut self, ty: TypeId) -> Res<bool> {
        if self.factory.steep.has_free_variables(ty) {
            return Ok(false);
        }
        let key = self.factory.steep.equality_key(ty);
        Ok(self.closed_shapes.contains_key(&key) || self.config_free_shape(ty)?)
    }

    fn closed(&mut self, ty: TypeId, config: &Config) -> Res<Option<Shape>> {
        let key = self.factory.steep.equality_key(ty);
        if let Some(shape) = self.closed_shapes.get(&key) {
            return Ok(shape.clone());
        }
        let shape = self.raw_shape(ty, config)?;
        self.closed_shapes.insert(key, shape.clone());
        Ok(shape)
    }

    fn cached_raw_shape(&mut self, ty: TypeId, config: &Config) -> Res<Option<Shape>> {
        if self.closed_shape(ty)? {
            self.closed(ty, config)
        } else {
            self.raw_shape(ty, config)
        }
    }

    fn config_free_shape(&mut self, ty: TypeId) -> Res<bool> {
        let steep = &self.factory.steep;
        let (kind, k) = (steep.kind(ty), steep.k);
        if [
            k.name_instance,
            k.singleton,
            k.literal,
            k.regexp_literal,
            k.method_object,
            k.meta_class,
            k.finite_set,
            k.anonymous_class,
            k.object_state,
            k.nil,
            k.boolean,
            k.proc,
            k.closed_proc,
            k.tuple,
            k.record,
            k.receiver_is_arg,
            k.receiver_is_nil,
            k.not,
            k.arg_is_receiver,
            k.arg_equals_receiver,
            k.arg_is_ancestor,
        ]
        .contains(&kind)
        {
            return Ok(true);
        }
        if kind == k.union || kind == k.intersection {
            for member in steep.kids(ty).to_vec() {
                if !self.config_free_shape(member)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        if kind == k.alias {
            let expanded = self.factory.expand_alias(ty)?;
            return Ok(!self.factory.steep.has_free_variables(expanded)
                && self.config_free_shape(expanded)?);
        }
        Ok(false)
    }

    pub(crate) fn name_of(&self, ty: TypeId) -> Name {
        let steep = &self.factory.steep;
        Rc::from(steep.types.text(steep.atom(ty)))
    }

    pub(crate) fn instance_of(&mut self, name: &str, args: &[TypeId]) -> TypeId {
        let kind = self.factory.steep.k.name_instance;
        self.factory.steep.intern(kind, name, args)
    }

    pub(crate) fn singleton_of(&mut self, name: &str) -> TypeId {
        let kind = self.factory.steep.k.singleton;
        self.factory.steep.intern(kind, name, &[])
    }

    /// `Builder#raw_shape`.
    pub fn raw_shape(&mut self, ty: TypeId, config: &Config) -> Res<Option<Shape>> {
        let kind = self.factory.steep.kind(ty);
        let k = self.factory.steep.k;
        if kind == k.self_type {
            let self_type = config.self_type.ok_or("no self type")?;
            return self.self_shape(self_type, config);
        }
        if kind == k.instance {
            let instance_type = config.instance_type.ok_or("no instance type")?;
            return self.raw_shape(instance_type, config);
        }
        if kind == k.class {
            let class_type = config.class_type.ok_or("no class type")?;
            return self.raw_shape(class_type, config);
        }
        if kind == k.singleton || kind == k.anonymous_class {
            let shape = self.singleton_shape(&self.name_of(ty))?;
            let s = self.class_subst(ty)?;
            return Ok(Some(self.shape_subst(&shape, s, None)));
        }
        if kind == k.name_instance {
            let shape = self.object_shape(&self.name_of(ty))?;
            let s = self.class_subst(ty)?;
            let app = self.app_subst(ty);
            let s = s.merge(&app, false, &mut self.factory.steep)?;
            return Ok(Some(self.shape_subst(&shape, s, Some(ty))));
        }
        if kind == k.interface {
            let shape = self.object_shape(&self.name_of(ty))?;
            let s = Substitution {
                self_type: Some(ty),
                ..Substitution::default()
            };
            let app = self.app_subst(ty);
            let s = s.merge(&app, false, &mut self.factory.steep)?;
            return Ok(Some(self.shape_subst(&shape, s, Some(ty))));
        }
        if kind == k.alias {
            let expanded = self.factory.expand_alias(ty)?;
            return Ok(self
                .cached_raw_shape(expanded, config)?
                .map(|shape| shape.update(ty)));
        }
        if kind == k.finite_set {
            let set = self.finite_set_back_type(ty);
            return self.collection_shape(set, ty).map(Some);
        }
        if kind == k.object_state {
            let instance = self.factory.steep.kids(ty)[0];
            return self.state_shape(instance, Some(ty), ty).map(Some);
        }
        if crate::types::not_in_rbs_leaf(&k, kind) {
            let back = self.literal_back_type(ty);
            return self.object_shape_as(back, Some(ty), ty).map(Some);
        }
        if kind == k.nil {
            let nil_class = self.instance_of("::NilClass", &[]);
            return self.object_shape_as(nil_class, Some(ty), ty).map(Some);
        }
        if kind == k.proc || kind == k.closed_proc {
            let proc_class = self.instance_of("::Proc", &[]);
            let shape = {
                let bot = self.factory.steep.base(k.bot);
                self.object_shape_as(proc_class, Some(ty), bot)?
            };
            return self.proc_shape(ty, &shape).map(Some);
        }
        if kind == k.tuple {
            return self.tuple_shape(ty).map(Some);
        }
        if kind == k.record {
            return self.record_shape(ty).map(Some);
        }
        if kind == k.var {
            let Some(&bound) = config.variable_bounds.get(&self.factory.steep.atom(ty)) else {
                return Ok(None);
            };
            let config = Config {
                self_type: Some(bound),
                variable_bounds: config.variable_bounds.clone(),
                ..Config::default()
            };
            let s = Substitution {
                self_type: Some(ty),
                ..Substitution::default()
            };
            return Ok(self
                .self_shape(bound, &config)?
                .map(|shape| self.shape_subst(&shape, s, Some(ty))));
        }
        if kind == k.union {
            return self.raw_union_shape(ty, config);
        }
        if kind == k.intersection {
            let mut shapes = Vec::new();
            for member in self.factory.steep.kids(ty).to_vec() {
                match self.cached_raw_shape(member, config)? {
                    Some(shape) => shapes.push(shape),
                    None => return Ok(None),
                }
            }
            return self.intersection_shape(ty, &shapes).map(Some);
        }
        if kind == k.boolean || self.is_logic(kind) {
            return self.boolean_shape(ty, Some(ty)).map(Some);
        }
        Ok(None)
    }

    /// The union branch of `raw_shape`: literals grouped under the class
    /// they are instances of, so `1 | 2` reads as one `Integer`.
    fn raw_union_shape(&mut self, ty: TypeId, config: &Config) -> Res<Option<Shape>> {
        let mut groups: Vec<(Option<TypeId>, Vec<TypeId>)> = Vec::new();
        for member in self.factory.steep.kids(ty).to_vec() {
            let key = if self.factory.steep.kind(member) == self.factory.steep.k.literal {
                Some(self.literal_back_type(member))
            } else {
                None
            };
            match groups.iter_mut().find(|(k, _)| *k == key) {
                Some((_, members)) => members.push(member),
                None => groups.push((key, vec![member])),
            }
        }
        let mut shapes = Vec::new();
        for (key, members) in groups {
            match key {
                Some(back) => {
                    let union = self.factory.steep.union(&members);
                    let shape = self.object_shape(&self.name_of(back))?;
                    let mut s = self.class_subst(back)?;
                    s.self_type = Some(union);
                    shapes.push(self.shape_subst(&shape, s, Some(union)));
                }
                None => {
                    for member in members {
                        match self.cached_raw_shape(member, config)? {
                            Some(shape) => shapes.push(shape),
                            None => return Ok(None),
                        }
                    }
                }
            }
        }
        let key = self.factory.steep.equality_key(ty);
        if let Some(shape) = self.union_shapes.get(&key) {
            return Ok(Some(shape.clone()));
        }
        let shape = self.union_shape(ty, &shapes)?;
        self.union_shapes.insert(key, shape.clone());
        Ok(Some(shape))
    }

    /// `bool` and the `Logic` types: `true | false`, read with `self_type`.
    fn boolean_shape(&mut self, ty: TypeId, self_type: Option<TypeId>) -> Res<Shape> {
        let bot = self.factory.steep.base(self.factory.steep.k.bot);
        let mut shapes = Vec::new();
        for class in ["::TrueClass", "::FalseClass"] {
            let instance = self.instance_of(class, &[]);
            shapes.push(self.object_shape_as(instance, self_type, bot)?);
        }
        self.union_shape(ty, &shapes)
    }

    pub(crate) fn is_logic(&self, kind: Symbol) -> bool {
        let k = self.factory.steep.k;
        [
            k.receiver_is_arg,
            k.receiver_is_nil,
            k.not,
            k.arg_is_receiver,
            k.arg_equals_receiver,
            k.arg_is_ancestor,
            k.logic_env,
        ]
        .contains(&kind)
    }

    /// `object_shape(instance.name).subst(class_subst(instance).update(self_type:), type:)`.
    pub(crate) fn object_shape_as(
        &mut self,
        instance: TypeId,
        self_type: Option<TypeId>,
        ty: TypeId,
    ) -> Res<Shape> {
        let shape = self.object_shape(&self.name_of(instance))?;
        let mut s = self.class_subst(instance)?;
        s.self_type = self_type;
        Ok(self.shape_subst(&shape, s, Some(ty)))
    }

    /// `Builder#self_shape`.
    fn self_shape(&mut self, ty: TypeId, config: &Config) -> Res<Option<Shape>> {
        let kind = self.factory.steep.kind(ty);
        let k = self.factory.steep.k;
        if kind == k.self_type || kind == k.instance || kind == k.class {
            return Err("self shape of self, instance or class".to_string());
        }
        if kind == k.singleton || kind == k.anonymous_class {
            let shape = self.singleton_shape(&self.name_of(ty))?;
            let mut s = self.class_subst(ty)?;
            s.self_type = None;
            return Ok(Some(self.shape_subst(&shape, s, None)));
        }
        if kind == k.object_state {
            let instance = self.factory.steep.kids(ty)[0];
            return self.state_shape(instance, None, ty).map(Some);
        }
        if kind == k.name_instance {
            let shape = self.object_shape(&self.name_of(ty))?;
            let mut s = self.class_subst(ty)?;
            s.self_type = None;
            let app = self.app_subst(ty);
            let s = s.merge(&app, false, &mut self.factory.steep)?;
            return Ok(Some(self.shape_subst(&shape, s, Some(ty))));
        }
        if kind == k.interface {
            let shape = self.object_shape(&self.name_of(ty))?;
            let app = self.app_subst(ty);
            return Ok(Some(self.shape_subst(&shape, app, Some(ty))));
        }
        if crate::types::not_in_rbs_leaf(&k, kind) {
            let back = self.literal_back_type(ty);
            return self.object_shape_as(back, None, ty).map(Some);
        }
        if kind == k.proc || kind == k.closed_proc {
            let proc_class = self.instance_of("::Proc", &[]);
            let shape = {
                let bot = self.factory.steep.base(k.bot);
                self.object_shape_as(proc_class, None, bot)?
            };
            return self.proc_shape(ty, &shape).map(Some);
        }
        if kind == k.var {
            let Some(&bound) = config.variable_bounds.get(&self.factory.steep.atom(ty)) else {
                return Ok(None);
            };
            return Ok(self
                .self_shape(bound, config)?
                .map(|shape| shape.update(ty)));
        }
        if kind == k.boolean {
            return self.boolean_shape(ty, None).map(Some);
        }
        if kind == k.union || kind == k.intersection {
            let mut shapes = Vec::new();
            for member in self.factory.steep.kids(ty).to_vec() {
                match self.self_shape(member, config)? {
                    Some(shape) => shapes.push(shape),
                    None => return Ok(None),
                }
            }
            return if kind == k.union {
                self.union_shape(ty, &shapes).map(Some)
            } else {
                self.intersection_shape(ty, &shapes).map(Some)
            };
        }
        self.raw_shape(ty, config)
    }

    /// An `ObjectState`'s shape: its class's own, with `self` as given.
    fn state_shape(
        &mut self,
        instance: TypeId,
        self_type: Option<TypeId>,
        ty: TypeId,
    ) -> Res<Shape> {
        let shape = self.object_shape(&self.name_of(instance))?;
        let mut s = self.class_subst(instance)?;
        s.self_type = self_type;
        let app = self.app_subst(instance);
        let s = s.merge(&app, false, &mut self.factory.steep)?;
        Ok(self.shape_subst(&shape, s, Some(ty)))
    }

    /// `FiniteSet#back_type`: a `Set` of the union of its members.
    pub(crate) fn finite_set_back_type(&mut self, set: TypeId) -> TypeId {
        let members = self.factory.steep.kids(set).to_vec();
        let element = self.factory.steep.union(&members);
        self.instance_of("::Set", &[element])
    }

    /// The class `type.back_type` names for a literal.
    pub(crate) fn literal_back_type(&mut self, literal: TypeId) -> TypeId {
        let steep = &self.factory.steep;
        let kind = steep.kind(literal);
        if kind == steep.k.regexp_literal {
            return self.instance_of("::Regexp", &[]);
        }
        if kind == steep.k.meta_class {
            return self.instance_of("::Class", &[]);
        }
        if kind == steep.k.method_object {
            let unbound = steep.types.text(steep.atom(literal)).starts_with('1');
            let class = if unbound {
                "::UnboundMethod"
            } else {
                "::Method"
            };
            return self.instance_of(class, &[]);
        }
        let atom = steep.types.text(steep.atom(literal));
        let class = match atom.split_at(2).0 {
            "i:" => "::Integer",
            "s:" => "::String",
            "y:" => "::Symbol",
            _ if atom == "b:true" => "::TrueClass",
            _ => "::FalseClass",
        };
        self.instance_of(class, &[])
    }

    /// `Builder#app_subst`.
    fn app_subst(&mut self, ty: TypeId) -> Substitution {
        let args = self.factory.steep.kids(ty).to_vec();
        if args.is_empty() {
            return Substitution::empty(&mut self.factory.steep);
        }
        let name = self.name_of(ty);
        let env = self.factory.builder.env();
        let vars: Vec<Symbol> = env
            .declared_params(&name)
            .unwrap_or_default()
            .iter()
            .map(|param| {
                let text = self.factory.builder.types().text(param.name()).to_string();
                self.factory.steep.types.symbol(&text)
            })
            .collect();
        Substitution::build(&vars, &args)
    }

    /// `Builder#class_subst`.
    pub(crate) fn class_subst(&mut self, ty: TypeId) -> Res<Substitution> {
        let kind = self.factory.steep.kind(ty);
        let k = self.factory.steep.k;
        let module_type = if kind == k.singleton || kind == k.anonymous_class {
            ty
        } else if kind == k.name_instance {
            self.singleton_of(&self.name_of(ty))
        } else {
            return Ok(Substitution::default());
        };
        let instance_type = self.instance_type(&self.name_of(ty))?;
        Ok(Substitution {
            dictionary: Vec::new(),
            instance_type: Some(instance_type),
            module_type: Some(module_type),
            self_type: Some(ty),
        })
    }

    /// `Factory#instance_type`: the class applied to `untyped` for each of
    /// its type parameters.
    fn instance_type(&mut self, name: &str) -> Res<TypeId> {
        let count = self
            .factory
            .builder
            .env()
            .declared_params(name)
            .ok_or_else(|| format!("no class {name}"))?
            .len();
        let any = self.factory.steep.base(self.factory.steep.k.any);
        Ok(self.instance_of(name, &vec![any; count]))
    }

    /// `Builder#singleton_shape`.
    pub fn singleton_shape(&mut self, name: &Name) -> Res<Shape> {
        if let Some(shape) = self.singleton_shapes.get(name) {
            return Ok(shape.clone());
        }
        let ty = self.singleton_of(name);
        let mut shape = Shape::new(ty, true);
        let normalized = self.known_class(name, "build_singleton")?;
        let definition = self.factory.builder.build_singleton(&normalized)?;
        let class_instance = self.instance_of("::Class", &[]);
        for (method_name, method) in definition.methods() {
            let kernel_class = (&**method_name == "class").then_some(class_instance);
            let entry = self.method_entry(
                method_name,
                method.is_private(),
                method.defs(),
                kernel_class,
            );
            shape.methods.set(method_name.clone(), entry);
        }
        self.singleton_shapes.insert(name.clone(), shape.clone());
        Ok(shape)
    }

    /// `Builder#object_shape`.
    pub fn object_shape(&mut self, name: &Name) -> Res<Shape> {
        if let Some(shape) = self.object_shapes.get(name) {
            return Ok(shape.clone());
        }
        let bot = self.factory.steep.base(self.factory.steep.k.bot);
        let mut shape = Shape::new(bot, true);
        let is_interface = name
            .rsplit("::")
            .next()
            .is_some_and(|last| last.starts_with('_'));
        let definition = if is_interface {
            if self.factory.builder.env().declared_params(name).is_none() {
                return Err(format!("NoTypeFoundError: {name}"));
            }
            self.factory.builder.build_interface(name)?
        } else {
            let normalized = self.known_class(name, "build_instance")?;
            self.factory.builder.build_instance(&normalized)?
        };
        let singleton = self.singleton_of(name);
        for (method_name, method) in definition.methods() {
            let kernel_class = (&**method_name == "class" && !is_interface).then_some(singleton);
            let entry = self.method_entry(
                method_name,
                method.is_private(),
                method.defs(),
                kernel_class,
            );
            shape.methods.set(method_name.clone(), entry);
        }
        self.object_shapes.insert(name.clone(), shape.clone());
        Ok(shape)
    }

    /// `name` normalized, where it names a class or module; else the
    /// error `DefinitionBuilder#<operation>` raises.
    fn known_class(&self, name: &Name, operation: &str) -> Res<Name> {
        self.factory
            .builder
            .env()
            .normalize_module_name(name)
            .map(Rc::from)
            .ok_or_else(|| format!("Unknown name for {operation}: {name}"))
    }

    fn method_entry(
        &mut self,
        name: &str,
        private: bool,
        defs: &[TypeDef],
        kernel_class: Option<TypeId>,
    ) -> Entry {
        let overloads: Vec<Overload> = defs
            .iter()
            .map(|def| self.method_overload(name, def, kernel_class))
            .collect();
        Entry {
            private,
            overloads: overloads.into(),
        }
    }

    /// `Builder#build_method_overload`.
    fn method_overload(
        &mut self,
        name: &str,
        def: &TypeDef,
        kernel_class: Option<TypeId>,
    ) -> Overload {
        let mut method_type = self.factory.method_type(def.ty());
        if let Some(logic) = self.primitive_return(name, def) {
            let logic = self.factory.steep.base(logic);
            method_type = self.with_return_type(method_type, logic);
        }
        if let Some(kernel_class) = kernel_class {
            if name == "class"
                && matches!(def.member_kind(), MemberKind::Def(_))
                && &**def.defined_in() == "::Kernel"
            {
                method_type = self.with_return_type(method_type, kernel_class);
            }
        }
        if self.implicitly_returns_nil
            && def
                .annotations()
                .any(|annotation| &**annotation == "implicitly-returns-nil")
        {
            let return_type = self.return_type(method_type);
            let nil = self.factory.steep.base(self.factory.steep.k.nil);
            let optional = self.factory.steep.union(&[return_type, nil]);
            method_type = self.with_return_type(method_type, optional);
        }
        Overload {
            method_type,
            defs: Rc::from([MethodDef {
                defined_in: def.defined_in().clone(),
                implemented_in: def.implemented_in().cloned(),
                rbs_type: def.ty(),
                member: def.member_id(),
                origin: def.identity(),
                member_name: def.member_signature().0.cloned(),
                singleton_member: def.member_signature().1,
                annotations: def.annotations().cloned().collect(),
                attr_ivar: def.attr_ivar(),
                location: def.type_location(),
            }]),
        }
    }

    /// `Builder#replace_primitive_method`: the `Logic` type a builtin
    /// predicate's return is read as.
    fn primitive_return(&self, name: &str, def: &TypeDef) -> Option<Symbol> {
        let MemberKind::Def(kind) = def.member_kind() else {
            return None;
        };
        let instance = matches!(kind, MethodKind::Instance | MethodKind::SingletonInstance);
        let defined_in = &**def.defined_in();
        let k = self.factory.steep.k;
        let value_classes = [
            "::BasicObject",
            "::Object",
            "::Kernel",
            "::String",
            "::Integer",
            "::Symbol",
            "::TrueClass",
            "::FalseClass",
            "::NilClass",
        ];
        match name {
            "is_a?" | "kind_of?" | "instance_of?" => instance.then_some(k.receiver_is_arg),
            "nil?" => (instance && ["::Object", "::NilClass", "::Kernel"].contains(&defined_in))
                .then_some(k.receiver_is_nil),
            "!" => ["::BasicObject", "::TrueClass", "::FalseClass", "::NilClass"]
                .contains(&defined_in)
                .then_some(k.not),
            "===" if defined_in == "::Module" => Some(k.arg_is_receiver),
            "===" => value_classes
                .contains(&defined_in)
                .then_some(k.arg_equals_receiver),
            "==" => value_classes
                .contains(&defined_in)
                .then_some(k.receiver_is_arg),
            "<" | "<=" => (defined_in == "::Module").then_some(k.arg_is_ancestor),
            _ => None,
        }
    }

    fn function_index(&mut self, method_type: TypeId) -> usize {
        self.factory.steep.method_type_params(method_type).len()
    }

    pub(crate) fn return_type(&mut self, method_type: TypeId) -> TypeId {
        let index = self.function_index(method_type);
        let function = self.factory.steep.kids(method_type)[index];
        *self
            .factory
            .steep
            .kids(function)
            .last()
            .expect("return type")
    }

    /// `method_type.with(type: method_type.type.with(return_type:))`.
    fn with_return_type(&mut self, method_type: TypeId, return_type: TypeId) -> TypeId {
        let index = self.function_index(method_type);
        let steep = &mut self.factory.steep;
        let function = steep.kids(method_type)[index];
        let mut function_kids = steep.kids(function).to_vec();
        *function_kids.last_mut().expect("return type") = return_type;
        let (kind, atom) = (steep.kind(function), steep.atom(function));
        let function = steep.types.intern(kind, atom, &function_kids);
        let mut kids = steep.kids(method_type).to_vec();
        kids[index] = function;
        let (kind, atom) = (steep.kind(method_type), steep.atom(method_type));
        steep.types.intern(kind, atom, &kids)
    }

    // ------------------------------------------------- built-in method types ----

    fn params(&mut self, required: &[TypeId]) -> TypeId {
        let k = self.factory.steep.k;
        let (params, keywords) = (k.params, k.keywords);
        let keywords = self.factory.steep.intern(keywords, "0", &[]);
        let mut kids = required.to_vec();
        kids.push(keywords);
        self.factory
            .steep
            .intern(params, &"r".repeat(required.len()), &kids)
    }

    fn function(&mut self, required: &[TypeId], return_type: TypeId) -> TypeId {
        let params = self.params(required);
        let function = self.factory.steep.k.function;
        self.factory
            .steep
            .intern(function, "", &[params, return_type])
    }

    fn method_type(
        &mut self,
        type_params: &[&str],
        function: TypeId,
        block: Option<TypeId>,
    ) -> TypeId {
        let mut kids: Vec<TypeId> = type_params
            .iter()
            .map(|name| {
                let type_param = self.factory.steep.k.type_param;
                self.factory
                    .steep
                    .intern(type_param, &format!("{name}|invariant|0|00"), &[])
            })
            .collect();
        kids.push(function);
        kids.extend(block);
        let atom = format!(
            "{}|{}",
            type_params.join(","),
            if block.is_some() { 1 } else { 0 }
        );
        let method_type = self.factory.steep.k.method_type;
        self.factory.steep.intern(method_type, &atom, &kids)
    }

    fn built(&self, method_types: Vec<TypeId>) -> Vec<Overload> {
        method_types
            .into_iter()
            .map(|method_type| Overload {
                method_type,
                defs: Rc::from([]),
            })
            .collect()
    }

    /// The three `fetch` overloads a known key or index adds.
    fn fetch_overloads(&mut self, key: TypeId, value: TypeId, block_param: TypeId) -> Vec<TypeId> {
        let var = self.factory.steep.k.var;
        let t = self.factory.steep.intern(var, "T", &[]);
        let value_or_t = self.factory.steep.union(&[value, t]);
        let plain = self.function(&[key], value);
        let plain = self.method_type(&[], plain, None);
        let with_default = self.function(&[key, t], value_or_t);
        let with_default = self.method_type(&["T"], with_default, None);
        let block_function = self.function(&[block_param], t);
        let block = self.factory.steep.k.block;
        let block = self.factory.steep.intern(block, "00", &[block_function]);
        let with_block = self.function(&[key], value_or_t);
        let with_block = self.method_type(&["T"], with_block, Some(block));
        vec![plain, with_default, with_block]
    }

    fn entry_with(&mut self, shape: &Shape, name: &str, first: Vec<Overload>) -> Res<Entry> {
        let existing = self
            .entry(&shape.methods, name)?
            .ok_or_else(|| format!("no {name} to extend"))?;
        let mut overloads = first;
        overloads.extend(existing.overloads.iter().cloned());
        Ok(Entry {
            private: false,
            overloads: overloads.into(),
        })
    }

    fn index_literal(&mut self, index: usize) -> TypeId {
        let literal = self.factory.steep.k.literal;
        self.factory
            .steep
            .intern(literal, &format!("i:{index}"), &[])
    }

    /// `Builder#tuple_shape`.
    fn tuple_shape(&mut self, tuple: TypeId) -> Res<Shape> {
        let elements = self.factory.steep.kids(tuple).to_vec();
        let element_type = self.factory.steep.union(&elements);
        let array = self.instance_of("::Array", &[element_type]);
        let array_shape = self.collection_shape(array, tuple)?;
        let mut shape = Shape::new(tuple, true);
        self.merge_methods(&mut shape.methods, &array_shape.methods)?;

        let mut aref = Vec::new();
        let mut update = Vec::new();
        let mut fetch = Vec::new();
        let integer = self.instance_of("::Integer", &[]);
        for (index, &element) in elements.iter().enumerate() {
            let key = self.index_literal(index);
            let function = self.function(&[key], element);
            aref.push(self.method_type(&[], function, None));
            let function = self.function(&[key, element], element);
            update.push(self.method_type(&[], function, None));
            fetch.extend(self.fetch_overloads(key, element, integer));
        }
        let entries = [
            ("[]", self.built(aref)),
            ("[]=", self.built(update)),
            ("fetch", self.built(fetch)),
        ];
        for (name, first) in entries {
            let entry = self.entry_with(&array_shape, name, first)?;
            shape.methods.set(Rc::from(name), entry);
        }
        let nil = self.factory.steep.base(self.factory.steep.k.nil);
        let ends = [
            ("first", elements.first().copied().unwrap_or(nil)),
            ("last", elements.last().copied().unwrap_or(nil)),
            ("to_ary", tuple),
        ];
        for (name, return_type) in ends {
            let function = self.function(&[], return_type);
            let method_type = self.method_type(&[], function, None);
            let overloads = self.built(vec![method_type]);
            shape.methods.set(
                Rc::from(name),
                Entry {
                    private: false,
                    overloads: overloads.into(),
                },
            );
        }
        Ok(shape)
    }

    /// The shape of the class a tuple or record is held in, read as `self`:
    /// `object_shape(c.name).subst(class_subst(c).update(self_type:).merge(app_subst(c)))`.
    fn collection_shape(&mut self, collection: TypeId, self_type: TypeId) -> Res<Shape> {
        let shape = self.object_shape(&self.name_of(collection))?;
        let mut s = self.class_subst(collection)?;
        s.self_type = Some(self_type);
        let app = self.app_subst(collection);
        let s = s.merge(&app, false, &mut self.factory.steep)?;
        Ok(self.shape_subst(&shape, s, None))
    }

    /// `Builder#record_shape`.
    fn record_shape(&mut self, record: TypeId) -> Res<Shape> {
        let fields = self.factory.steep.kids(record).to_vec();
        let mut entries = Vec::new();
        for &field in &fields {
            let steep = &self.factory.steep;
            let optional = steep.kind(field) == steep.k.optional_field;
            let key = steep.types.text(steep.atom(field)).to_string();
            let value = steep.kids(field)[0];
            let key = self.factory.steep.record_key_type(&key);
            entries.push((key, value, optional));
        }
        let key_backs: Vec<TypeId> = entries
            .iter()
            .map(|&(key, _, _)| self.literal_back_type(key))
            .collect();
        let all_key_type = self.factory.steep.union(&key_backs);
        let values: Vec<TypeId> = entries.iter().map(|&(_, value, _)| value).collect();
        let all_value_type = self.factory.steep.union(&values);
        let hash = self.instance_of("::Hash", &[all_key_type, all_value_type]);
        let hash_shape = self.collection_shape(hash, record)?;
        let mut shape = Shape::new(record, true);
        self.merge_methods(&mut shape.methods, &hash_shape.methods)?;

        let (mut aref, mut update, mut fetch) = (Vec::new(), Vec::new(), Vec::new());
        let nil = self.factory.steep.base(self.factory.steep.k.nil);
        for &(key, value, optional) in &entries {
            let read = if optional {
                self.factory.steep.union(&[value, nil])
            } else {
                value
            };
            let function = self.function(&[key], read);
            aref.push(self.method_type(&[], function, None));
            let function = self.function(&[key, value], value);
            update.push(self.method_type(&[], function, None));
            fetch.extend(self.fetch_overloads(key, value, all_key_type));
        }
        let entries = [
            ("[]", self.built(aref)),
            ("[]=", self.built(update)),
            ("fetch", self.built(fetch)),
        ];
        for (name, first) in entries {
            let entry = self.entry_with(&hash_shape, name, first)?;
            shape.methods.set(Rc::from(name), entry);
        }
        Ok(shape)
    }

    /// `Builder#proc_shape`: `[]` and `call` take the proc's own function.
    fn proc_shape(&mut self, proc: TypeId, proc_class_shape: &Shape) -> Res<Shape> {
        let mut shape = Shape::new(proc, true);
        self.merge_methods(&mut shape.methods, &proc_class_shape.methods)?;
        let steep = &self.factory.steep;
        let function = steep.kids(proc)[0];
        let has_block = steep.types.text(steep.atom(proc)).starts_with('1');
        let block = has_block.then(|| steep.kids(proc)[1]);
        let method_type = self.method_type(&[], function, block);
        for name in ["[]", "call"] {
            let overloads = self.built(vec![method_type]);
            shape.methods.set(
                Rc::from(name),
                Entry {
                    private: false,
                    overloads: overloads.into(),
                },
            );
        }
        Ok(shape)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use steep_rbs::definition::{Builder as DefinitionBuilder, Entries};
    use steep_rbs::{ast, env::Environment};
    use steep_types::Types;

    const CORE: &str = "class BasicObject\nend\nclass Object < BasicObject\n  include Kernel\nend\nmodule Kernel : BasicObject\n  def class: () -> untyped\n  def nil?: () -> bool\n  %a{implicitly-returns-nil} def find: () -> Integer\nend\nclass Module\nend\nclass Class < Module\nend\nclass Integer\nend\nclass NilClass\nend\nclass Array[unchecked out E]\n  def []: (Integer) -> E\n  def []=: (Integer, E) -> E\n  def fetch: (Integer) -> E\n  def first: () -> E?\nend\n";

    fn entries(types: &mut Types) -> Entries {
        let signature = ast::read(CORE, types).expect("parse");
        let mut environment = Environment::new();
        environment.insert(&signature);
        let resolved = environment.resolve(&signature, types).expect("resolve");
        Entries::build(&[resolved], types)
    }

    fn method(builder: &mut Builder<'_>, ty: TypeId, name: &str) -> Vec<String> {
        let shape = builder.shape(ty, &Config::default()).unwrap().unwrap();
        let entry = builder.entry(&shape.methods, name).unwrap().unwrap();
        entry
            .overloads
            .iter()
            .map(|overload| {
                let mut out = String::new();
                builder
                    .factory
                    .steep
                    .canonical(overload.method_type, &mut out);
                out
            })
            .collect()
    }

    #[test]
    fn an_instance_shape_reads_kernel_class_predicates_and_implicit_nil() {
        let mut types = Types::new();
        let env = entries(&mut types);
        let factory = Factory::new(DefinitionBuilder::new(&env, &mut types));
        let mut builder = Builder::new(factory, true);
        let integer = builder.instance_of("::Integer", &[]);

        assert_eq!(
            method(&mut builder, integer, "class"),
            ["(MethodType |0 (Function  (Params  (Keywords 0)) (Name::Singleton ::Integer)))"]
        );
        assert_eq!(
            method(&mut builder, integer, "nil?"),
            ["(MethodType |0 (Function  (Params  (Keywords 0)) (Logic::ReceiverIsNil )))"]
        );
        assert_eq!(
            method(&mut builder, integer, "find"),
            ["(MethodType |0 (Function  (Params  (Keywords 0)) (Union  (Name::Instance ::Integer) (Nil ))))"]
        );
    }

    #[test]
    fn a_tuple_shape_answers_each_index_before_the_arrays_methods() {
        let mut types = Types::new();
        let env = entries(&mut types);
        let factory = Factory::new(DefinitionBuilder::new(&env, &mut types));
        let mut builder = Builder::new(factory, false);
        let integer = builder.instance_of("::Integer", &[]);
        let nil = builder.factory.steep.base(builder.factory.steep.k.nil);
        let tuple_kind = builder.factory.steep.k.tuple;
        let tuple = builder
            .factory
            .steep
            .intern(tuple_kind, "", &[integer, nil]);

        let aref = method(&mut builder, tuple, "[]");
        let first = method(&mut builder, tuple, "first");

        assert_eq!(
            aref,
            [
                "(MethodType |0 (Function  (Params r (Literal i:0) (Keywords 0)) (Name::Instance ::Integer)))",
                "(MethodType |0 (Function  (Params r (Literal i:1) (Keywords 0)) (Nil )))",
                "(MethodType |0 (Function  (Params r (Name::Instance ::Integer) (Keywords 0)) (Union  (Name::Instance ::Integer) (Nil ))))",
            ]
        );
        assert_eq!(
            first,
            ["(MethodType |0 (Function  (Params  (Keywords 0)) (Name::Instance ::Integer)))"]
        );
    }
}
