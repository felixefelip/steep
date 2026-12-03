//! Port of RBS's `DefinitionBuilder` (ancestors, `MethodBuilder`, the
//! instance / singleton / interface definitions), run over an RBS environment
//! the Ruby side dumped and checked against a CRC32 of each definition RBS built.
//!
//! usage: definitions <env.tsv> <oracle.tsv> [passes] [dump-name]

use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::rc::Rc;
use std::time::Instant;

type Name = Rc<str>;
type Res<T> = Result<T, String>;

// ---------------------------------------------------------------- types ----

struct Node {
    kind: Name,
    atom: Name,
    kids: Vec<Ty>,
}

type Ty = Rc<Node>;

fn node(kind: &Name, atom: Name, kids: Vec<Ty>) -> Ty {
    Rc::new(Node {
        kind: kind.clone(),
        atom,
        kids,
    })
}

fn canonical(ty: &Ty, out: &mut String) {
    out.push('(');
    out.push_str(&ty.kind);
    out.push(' ');
    out.push_str(&ty.atom);
    for kid in &ty.kids {
        out.push(' ');
        canonical(kid, out);
    }
    out.push(')');
}

fn ty_eq(a: &Ty, b: &Ty) -> bool {
    Rc::ptr_eq(a, b)
        || (a.kind == b.kind
            && a.atom == b.atom
            && a.kids.len() == b.kids.len()
            && a.kids.iter().zip(&b.kids).all(|(x, y)| ty_eq(x, y)))
}

/// The names a `MethodType` binds, from its atom (`names|block`).
fn bound_names(atom: &str) -> impl Iterator<Item = &str> {
    atom.split('|')
        .next()
        .unwrap_or("")
        .split(',')
        .filter(|name| !name.is_empty())
}

/// `RBS::Substitution`: type variables to types.
#[derive(Clone, Default)]
struct Subst {
    mapping: Vec<(Name, Ty)>,
}

impl Subst {
    fn build(variables: &[Name], types: &[Ty]) -> Subst {
        assert_eq!(variables.len(), types.len(), "broken substitution");
        let mut subst = Subst::default();
        for (variable, ty) in variables.iter().zip(types) {
            subst.add(variable, ty.clone());
        }
        subst
    }

    fn is_empty(&self) -> bool {
        self.mapping.is_empty()
    }

    fn add(&mut self, from: &Name, to: Ty) {
        if let Some(slot) = self.mapping.iter_mut().find(|(name, _)| name == from) {
            slot.1 = to;
        } else {
            self.mapping.push((from.clone(), to));
        }
    }

    fn get(&self, name: &str) -> Option<&Ty> {
        self.mapping
            .iter()
            .find(|(from, _)| &**from == name)
            .map(|(_, to)| to)
    }

    /// `Substitution#[]`: replaces `ty` itself where it is a mapped variable.
    fn apply(&self, ty: &Ty) -> Ty {
        if &*ty.kind == "Variable" {
            if let Some(to) = self.get(&ty.atom) {
                return to.clone();
            }
        }
        ty.clone()
    }

    fn without<'a>(&self, names: impl Iterator<Item = &'a str>) -> Subst {
        let names: Vec<&str> = names.collect();
        Subst {
            mapping: self
                .mapping
                .iter()
                .filter(|(from, _)| !names.contains(&&**from))
                .cloned()
                .collect(),
        }
    }

    /// `Substitution#+`.
    fn plus(&self, other: &Subst) -> Subst {
        if other.is_empty() {
            return self.clone();
        }
        if self.is_empty() {
            return other.clone();
        }
        let mut result = self.clone();
        for (var, ty) in &other.mapping {
            if self.get(var).is_some() {
                result.add(var, self.apply(ty));
            } else {
                result.add(var, ty.clone());
            }
        }
        result
    }

    fn sub(&self, ty: &Ty) -> Ty {
        if self.is_empty() {
            return ty.clone();
        }
        match &*ty.kind {
            "Variable" => return self.apply(ty),
            "MethodType" => {
                let inner = self.without(bound_names(&ty.atom));
                if inner.is_empty() {
                    return ty.clone();
                }
                return inner.sub_kids(ty);
            }
            _ => {}
        }
        self.sub_kids(ty)
    }

    fn sub_kids(&self, ty: &Ty) -> Ty {
        if ty.kids.is_empty() {
            return ty.clone();
        }
        let kids: Vec<Ty> = ty.kids.iter().map(|kid| self.sub(kid)).collect();
        if kids.iter().zip(&ty.kids).all(|(a, b)| Rc::ptr_eq(a, b)) {
            return ty.clone();
        }
        Rc::new(Node {
            kind: ty.kind.clone(),
            atom: ty.atom.clone(),
            kids,
        })
    }
}

// ---------------------------------------------------------- environment ----

struct Param {
    name: Name,
    default: Option<Ty>,
}

#[derive(Clone, Copy, PartialEq)]
enum Acc {
    Public,
    Private,
}

impl Acc {
    fn as_str(self) -> &'static str {
        match self {
            Acc::Public => "public",
            Acc::Private => "private",
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum MKind {
    Instance,
    Singleton,
    SingletonInstance,
}

enum Ivar {
    Default,
    None,
    Named(Name),
}

enum Member {
    Visibility(Acc),
    Def {
        kind: MKind,
        name: Name,
        visibility: Option<Acc>,
        overloading: bool,
        overloads: Vec<Ty>,
    },
    Attr {
        reader: bool,
        writer: bool,
        instance: bool,
        name: Name,
        ivar: Ivar,
        visibility: Option<Acc>,
        ty: Ty,
    },
    Alias {
        instance: bool,
        new_name: Name,
        old_name: Name,
    },
    InstanceVariable(Name, Ty),
    ClassInstanceVariable(Name, Ty),
    ClassVariable(Name, Ty),
}

struct Mixin {
    op: Name,
    target: Name,
    args: Vec<Ty>,
}

struct Decl {
    params: Vec<Name>,
    super_class: Option<(Name, Vec<Ty>)>,
    mixins: Vec<Mixin>,
    members: Vec<Rc<Member>>,
}

struct ClassEntry {
    is_class: bool,
    params: Vec<Param>,
    param_nodes: Vec<Ty>,
    decls: Vec<Decl>,
    self_types: Vec<(Name, Vec<Ty>)>,
}

struct InterfaceEntry {
    params: Vec<Param>,
    includes: Vec<(Name, Vec<Ty>)>,
    members: Vec<Rc<Member>>,
}

struct Kinds {
    variable: Name,
    class_instance: Name,
    method_type: Name,
    function: Name,
    empty: Name,
}

struct Env {
    classes: HashMap<Name, ClassEntry>,
    interfaces: HashMap<Name, InterfaceEntry>,
    aliases: HashMap<Name, Name>,
    any: Ty,
    object: Name,
    basic_object: Name,
    class: Name,
    module: Name,
    new_name: Name,
    initialize_name: Name,
    kinds: Kinds,
}

fn is_interface(name: &str) -> bool {
    name.rsplit("::")
        .next()
        .is_some_and(|last| last.starts_with('_'))
}

impl Env {
    fn normalize(&self, name: &Name) -> Name {
        self.aliases
            .get(name)
            .cloned()
            .unwrap_or_else(|| name.clone())
    }

    fn application(&self, params: &[Param], args: &[Ty]) -> Option<Subst> {
        if params.is_empty() {
            return None;
        }
        let required: Vec<&Param> = params.iter().filter(|p| p.default.is_none()).collect();
        let optional: Vec<&Param> = params.iter().filter(|p| p.default.is_some()).collect();
        let mut param_subst = Subst::default();
        let mut app_subst = Subst::default();
        for (index, param) in required.iter().enumerate() {
            let arg = args.get(index).cloned().unwrap_or_else(|| self.any.clone());
            param_subst.add(&param.name, arg.clone());
            app_subst.add(&param.name, arg);
        }
        for param in &optional {
            param_subst.add(&param.name, self.any.clone());
        }
        for (index, param) in optional.iter().enumerate() {
            match args.get(required.len() + index) {
                Some(arg) => app_subst.add(&param.name, arg.clone()),
                None => app_subst.add(
                    &param.name,
                    param_subst.sub(param.default.as_ref().unwrap()),
                ),
            }
        }
        Some(app_subst)
    }

    fn normalize_args(&self, params: &[Param], args: Vec<Ty>) -> Vec<Ty> {
        let Some(app) = self.application(params, &args) else {
            return args;
        };
        let min_count = params.iter().filter(|p| p.default.is_none()).count();
        if !(min_count <= args.len() && args.len() <= params.len()) {
            return args;
        }
        params
            .iter()
            .enumerate()
            .map(|(index, param)| match args.get(index) {
                Some(arg) => arg.clone(),
                None => match &param.default {
                    Some(default) => app.sub(default),
                    None => self.any.clone(),
                },
            })
            .collect()
    }

    fn params_of(&self, name: &Name) -> &[Param] {
        if is_interface(name) {
            &self.interfaces[name].params
        } else {
            &self.classes[&self.normalize(name)].params
        }
    }

    fn tapp_subst(&self, name: &Name, args: &[Ty]) -> Subst {
        self.application(self.params_of(name), args)
            .unwrap_or_default()
    }

    fn variables(&self, params: &[Param]) -> Vec<Ty> {
        params
            .iter()
            .map(|p| node(&self.kinds.variable, p.name.clone(), vec![]))
            .collect()
    }
}

// ------------------------------------------------------------ ancestors ----

#[derive(Clone)]
enum Ancestor {
    Instance(Name, Vec<Ty>),
    Singleton(Name),
}

#[derive(Default)]
struct OneAncestors {
    super_class: Option<Ancestor>,
    self_types: Vec<(Name, Vec<Ty>)>,
    included_modules: Vec<(Name, Vec<Ty>)>,
    included_interfaces: Vec<(Name, Vec<Ty>)>,
    prepended_modules: Vec<(Name, Vec<Ty>)>,
    extended_modules: Vec<(Name, Vec<Ty>)>,
    extended_interfaces: Vec<(Name, Vec<Ty>)>,
}

struct Ancestors {
    params: Vec<Name>,
    ancestors: Vec<Ancestor>,
}

impl Ancestors {
    fn apply(&self, args: &[Ty]) -> Vec<Ancestor> {
        let subst = Subst::build(&self.params, args);
        self.ancestors
            .iter()
            .map(|ancestor| match ancestor {
                Ancestor::Instance(name, ancestor_args) if !ancestor_args.is_empty() => {
                    Ancestor::Instance(
                        name.clone(),
                        ancestor_args.iter().map(|arg| subst.sub(arg)).collect(),
                    )
                }
                other => other.clone(),
            })
            .collect()
    }
}

fn align_params(env: &Env, entry: &ClassEntry, decl: &Decl) -> Option<Subst> {
    if decl.params.len() == entry.params.len()
        && decl
            .params
            .iter()
            .zip(&entry.params)
            .all(|(a, b)| *a == b.name)
    {
        return None;
    }
    Some(Subst::build(&decl.params, &env.variables(&entry.params)))
}

// -------------------------------------------------------- method builder ----

struct MDef {
    name: Name,
    originals: Vec<Rc<Member>>,
    overloads: Vec<Rc<Member>>,
    accessibilities: Vec<Acc>,
}

#[derive(Default)]
struct Methods {
    order: Vec<Name>,
    map: HashMap<Name, MDef>,
}

impl Methods {
    fn entry(&mut self, name: &Name) -> &mut MDef {
        if !self.map.contains_key(name) {
            self.order.push(name.clone());
            self.map.insert(
                name.clone(),
                MDef {
                    name: name.clone(),
                    originals: vec![],
                    overloads: vec![],
                    accessibilities: vec![],
                },
            );
        }
        self.map.get_mut(name).unwrap()
    }

    fn method(&mut self, member: Rc<Member>, accessibility: Acc) {
        let (name, overloading) = match &*member {
            Member::Def {
                name, overloading, ..
            } => (name.clone(), *overloading),
            _ => unreachable!(),
        };
        let defn = self.entry(&name);
        if overloading {
            defn.overloads.push(member);
        } else {
            defn.accessibilities.push(accessibility);
            defn.originals.push(member);
        }
    }

    fn attribute(
        &mut self,
        member: Rc<Member>,
        accessibility: Acc,
        setter_name: &dyn Fn(&Name) -> Name,
    ) {
        let Member::Attr {
            reader,
            writer,
            name,
            ..
        } = &*member
        else {
            unreachable!()
        };
        let (reader, writer, name) = (*reader, *writer, name.clone());
        if reader {
            let defn = self.entry(&name);
            defn.accessibilities.push(accessibility);
            defn.originals.push(member.clone());
        }
        if writer {
            let defn = self.entry(&setter_name(&name));
            defn.accessibilities.push(accessibility);
            defn.originals.push(member);
        }
    }

    fn alias(&mut self, member: Rc<Member>) {
        let Member::Alias { new_name, .. } = &*member else {
            unreachable!()
        };
        let new_name = new_name.clone();
        self.entry(&new_name).originals.push(member);
    }

    fn validate(self) -> Res<Methods> {
        if let Some(name) = self
            .order
            .iter()
            .find(|name| self.map[*name].originals.len() > 1)
        {
            return Err(format!("duplicated method definition {name}"));
        }
        Ok(self)
    }

    /// The definitions with each alias after the method it names (`TSort`).
    fn sorted(&self) -> Res<Vec<&MDef>> {
        let mut out: Vec<&MDef> = Vec::with_capacity(self.order.len());
        let mut state: HashMap<&str, u8> = HashMap::new();
        fn visit<'a>(
            methods: &'a Methods,
            name: &'a Name,
            state: &mut HashMap<&'a str, u8>,
            out: &mut Vec<&'a MDef>,
        ) -> Res<()> {
            match state.get(&**name) {
                Some(2) => return Ok(()),
                Some(1) => return Err(format!("recursive alias {name}")),
                _ => {}
            }
            state.insert(name, 1);
            let defn = &methods.map[name];
            if let Some(original) = defn.originals.first() {
                if let Member::Alias { old_name, .. } = &**original {
                    if methods.map.contains_key(old_name) {
                        visit(methods, old_name, state, out)?;
                    }
                }
            }
            state.insert(name, 2);
            out.push(defn);
            Ok(())
        }
        for name in &self.order {
            visit(self, name, &mut state, &mut out)?;
        }
        Ok(out)
    }
}

fn member_with_overloads(member: &Member, subst: &Subst) -> Member {
    let Member::Def {
        kind,
        name,
        visibility,
        overloading,
        overloads,
    } = member
    else {
        unreachable!()
    };
    Member::Def {
        kind: *kind,
        name: name.clone(),
        visibility: *visibility,
        overloading: *overloading,
        overloads: overloads.iter().map(|o| subst.sub(o)).collect(),
    }
}

// ------------------------------------------------------------ definitions ----

struct TypeDef {
    ty: Ty,
    defined_in: Name,
    implemented_in: Option<Name>,
}

impl TypeDef {
    fn with(&self, ty: Ty, defined_in: Name, implemented_in: Option<Name>) -> TypeDef {
        TypeDef {
            ty,
            defined_in,
            implemented_in,
        }
    }
}

struct Method {
    defs: Vec<TypeDef>,
    accessibility: Acc,
    alias_of: Option<Rc<Method>>,
    alias_member: Option<Name>,
}

impl Method {
    fn sub(&self, subst: &Subst) -> Method {
        Method {
            defs: self
                .defs
                .iter()
                .map(|d| {
                    d.with(
                        subst.sub(&d.ty),
                        d.defined_in.clone(),
                        d.implemented_in.clone(),
                    )
                })
                .collect(),
            accessibility: self.accessibility,
            alias_of: self.alias_of.as_ref().map(|m| Rc::new(m.sub(subst))),
            alias_member: self.alias_member.clone(),
        }
    }

    fn same(a: &Rc<Method>, b: &Rc<Method>) -> bool {
        Rc::ptr_eq(a, b)
            || (a.accessibility == b.accessibility
                && a.alias_member == b.alias_member
                && a.defs.len() == b.defs.len()
                && a.defs.iter().zip(&b.defs).all(|(x, y)| {
                    ty_eq(&x.ty, &y.ty)
                        && x.defined_in == y.defined_in
                        && x.implemented_in == y.implemented_in
                })
                && match (&a.alias_of, &b.alias_of) {
                    (None, None) => true,
                    (Some(x), Some(y)) => Method::same(x, y),
                    _ => false,
                })
    }
}

#[derive(Clone)]
struct Variable {
    ty: Ty,
    declared_in: Name,
}

#[derive(Default)]
struct Definition {
    methods: HashMap<Name, Rc<Method>>,
    ivars: HashMap<Name, Variable>,
    cvars: HashMap<Name, Variable>,
}

impl Definition {
    fn sub(&self, subst: &Subst) -> Definition {
        if subst.is_empty() {
            return self.copy();
        }
        let var = |v: &Variable| Variable {
            ty: subst.sub(&v.ty),
            declared_in: v.declared_in.clone(),
        };
        Definition {
            methods: self
                .methods
                .iter()
                .map(|(k, m)| (k.clone(), Rc::new(m.sub(subst))))
                .collect(),
            ivars: self
                .ivars
                .iter()
                .map(|(k, v)| (k.clone(), var(v)))
                .collect(),
            cvars: self
                .cvars
                .iter()
                .map(|(k, v)| (k.clone(), var(v)))
                .collect(),
        }
    }

    fn copy(&self) -> Definition {
        Definition {
            methods: self.methods.clone(),
            ivars: self.ivars.clone(),
            cvars: self.cvars.clone(),
        }
    }

    fn render(&self, out: &mut String) {
        let mut names: Vec<&Name> = self.methods.keys().collect();
        names.sort();
        for name in names {
            let method = &self.methods[name];
            out.push_str(name);
            out.push('=');
            out.push_str(method.accessibility.as_str());
            out.push('|');
            out.push_str(method.alias_member.as_deref().unwrap_or("-"));
            out.push('|');
            for def in &method.defs {
                canonical(&def.ty, out);
                out.push('@');
                out.push_str(&def.defined_in);
                out.push('>');
                out.push_str(def.implemented_in.as_deref().unwrap_or("-"));
                out.push(';');
            }
            out.push('\n');
        }
        for (prefix, vars) in [("IV ", &self.ivars), ("CV ", &self.cvars)] {
            let mut names: Vec<&Name> = vars.keys().collect();
            names.sort();
            for name in names {
                let var = &vars[name];
                out.push_str(prefix);
                out.push_str(name);
                out.push(':');
                canonical(&var.ty, out);
                out.push('@');
                out.push_str(&var.declared_in);
                out.push('\n');
            }
        }
    }
}

const SPECIAL_PRIVATE: [&str; 5] = [
    "initialize",
    "initialize_copy",
    "initialize_clone",
    "initialize_dup",
    "respond_to_missing?",
];

fn special_accessibility(is_instance: bool, name: &str) -> Option<Acc> {
    (is_instance && SPECIAL_PRIVATE.contains(&name)).then_some(Acc::Private)
}

struct Builder<'a> {
    env: &'a Env,
    names: HashMap<String, Name>,
    fresh: usize,
    one_instance: HashMap<Name, Rc<OneAncestors>>,
    one_singleton: HashMap<Name, Rc<OneAncestors>>,
    one_interface: HashMap<Name, Rc<OneAncestors>>,
    instance_ancestors: HashMap<Name, Rc<Ancestors>>,
    singleton_ancestors: HashMap<Name, Rc<Ancestors>>,
    interface_ancestors: HashMap<Name, Rc<Ancestors>>,
    instance_methods: HashMap<Name, Rc<Methods>>,
    singleton_methods: HashMap<Name, Rc<Methods>>,
    interface_methods: HashMap<Name, Rc<Methods>>,
    instance_cache: HashMap<Name, Rc<Definition>>,
    singleton0_cache: HashMap<Name, Rc<Definition>>,
    singleton_cache: HashMap<Name, Rc<Definition>>,
    interface_cache: HashMap<Name, Rc<Definition>>,
}

impl<'a> Builder<'a> {
    fn new(env: &'a Env) -> Builder<'a> {
        Builder {
            env,
            names: HashMap::new(),
            fresh: 0,
            one_instance: HashMap::new(),
            one_singleton: HashMap::new(),
            one_interface: HashMap::new(),
            instance_ancestors: HashMap::new(),
            singleton_ancestors: HashMap::new(),
            interface_ancestors: HashMap::new(),
            instance_methods: HashMap::new(),
            singleton_methods: HashMap::new(),
            interface_methods: HashMap::new(),
            instance_cache: HashMap::new(),
            singleton0_cache: HashMap::new(),
            singleton_cache: HashMap::new(),
            interface_cache: HashMap::new(),
        }
    }

    fn intern(&mut self, s: String) -> Name {
        if let Some(found) = self.names.get(&s) {
            return found.clone();
        }
        let name: Name = Rc::from(s.as_str());
        self.names.insert(s, name.clone());
        name
    }

    // ---- ancestors

    fn mixins(&self, entry: &ClassEntry, one: &mut OneAncestors, instance_side: bool) {
        let env = self.env;
        for decl in &entry.decls {
            let align = align_params(env, entry, decl);
            for mixin in &decl.mixins {
                let aligned = |args: &[Ty]| -> Vec<Ty> {
                    args.iter()
                        .map(|arg| align.as_ref().map_or_else(|| arg.clone(), |s| s.sub(arg)))
                        .collect()
                };
                match (&*mixin.op, instance_side) {
                    ("include", true) => {
                        if is_interface(&mixin.target) {
                            let args = env.normalize_args(
                                &env.interfaces[&mixin.target].params,
                                aligned(&mixin.args),
                            );
                            one.included_interfaces.push((mixin.target.clone(), args));
                        } else {
                            let args = env
                                .normalize_args(env.params_of(&mixin.target), aligned(&mixin.args));
                            one.included_modules
                                .push((env.normalize(&mixin.target), args));
                        }
                    }
                    ("prepend", true) => {
                        let name = env.normalize(&mixin.target);
                        let args =
                            env.normalize_args(&env.classes[&name].params, aligned(&mixin.args));
                        one.prepended_modules.push((name, args));
                    }
                    ("extend", false) => {
                        if is_interface(&mixin.target) {
                            let args = env.normalize_args(
                                &env.interfaces[&mixin.target].params,
                                mixin.args.clone(),
                            );
                            one.extended_interfaces.push((mixin.target.clone(), args));
                        } else {
                            let args = env
                                .normalize_args(env.params_of(&mixin.target), mixin.args.clone());
                            one.extended_modules
                                .push((env.normalize(&mixin.target), args));
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    fn primary_decl(entry: &ClassEntry) -> &Decl {
        entry
            .decls
            .iter()
            .find(|decl| decl.super_class.is_some())
            .unwrap_or(&entry.decls[0])
    }

    fn one_instance_ancestors(&mut self, type_name: &Name) -> Rc<OneAncestors> {
        let env = self.env;
        let name = env.normalize(type_name);
        if let Some(found) = self.one_instance.get(&name) {
            return found.clone();
        }
        let entry = &env.classes[&name];
        let mut one = OneAncestors::default();
        if entry.is_class {
            if name != env.basic_object {
                let primary = Builder::primary_decl(entry);
                let (super_name, super_args) = match &primary.super_class {
                    Some((super_name, args)) => (super_name.clone(), args.clone()),
                    None => (env.object.clone(), vec![]),
                };
                let super_name = env.normalize(&super_name);
                let super_args = env.normalize_args(&env.classes[&super_name].params, super_args);
                one.super_class = Some(Ancestor::Instance(super_name, super_args));
            }
        } else if entry.self_types.is_empty() {
            one.self_types.push((env.object.clone(), vec![]));
        } else {
            for (target, args) in &entry.self_types {
                if is_interface(target) {
                    one.self_types.push((
                        target.clone(),
                        env.normalize_args(&env.interfaces[target].params, args.clone()),
                    ));
                } else {
                    let target = env.normalize(target);
                    let args = env.normalize_args(&env.classes[&target].params, args.clone());
                    one.self_types.push((target, args));
                }
            }
        }
        self.mixins(entry, &mut one, true);
        let one = Rc::new(one);
        self.one_instance.insert(name, one.clone());
        one
    }

    fn one_singleton_ancestors(&mut self, type_name: &Name) -> Rc<OneAncestors> {
        let env = self.env;
        let name = env.normalize(type_name);
        if let Some(found) = self.one_singleton.get(&name) {
            return found.clone();
        }
        let entry = &env.classes[&name];
        let super_class = Some(if entry.is_class {
            if name != env.basic_object {
                let primary = Builder::primary_decl(entry);
                let super_name = primary
                    .super_class
                    .as_ref()
                    .map_or_else(|| env.object.clone(), |(super_name, _)| super_name.clone());
                Ancestor::Singleton(env.normalize(&super_name))
            } else {
                Ancestor::Instance(env.class.clone(), vec![])
            }
        } else {
            Ancestor::Instance(env.module.clone(), vec![])
        });
        let mut one = OneAncestors {
            super_class,
            ..OneAncestors::default()
        };
        self.mixins(entry, &mut one, false);
        let one = Rc::new(one);
        self.one_singleton.insert(name, one.clone());
        one
    }

    fn one_interface_ancestors(&mut self, type_name: &Name) -> Rc<OneAncestors> {
        let env = self.env;
        if let Some(found) = self.one_interface.get(type_name) {
            return found.clone();
        }
        let mut one = OneAncestors::default();
        for (target, args) in &env.interfaces[type_name].includes {
            one.included_interfaces.push((
                target.clone(),
                env.normalize_args(&env.interfaces[target].params, args.clone()),
            ));
        }
        let one = Rc::new(one);
        self.one_interface.insert(type_name.clone(), one.clone());
        one
    }

    fn instance_ancestors(&mut self, type_name: &Name) -> Rc<Ancestors> {
        if let Some(found) = self.instance_ancestors.get(type_name) {
            return found.clone();
        }
        let env = self.env;
        let entry = &env.classes[type_name];
        let params: Vec<Name> = entry.params.iter().map(|p| p.name.clone()).collect();
        let one = self.one_instance_ancestors(type_name);
        let mut ancestors: Vec<Ancestor> = Vec::new();
        if entry.is_class {
            if let Some(Ancestor::Instance(super_name, super_args)) = &one.super_class {
                let applied = self.instance_ancestors(super_name).apply(super_args);
                ancestors.splice(0..0, applied);
            }
        }
        for (name, _) in &one.self_types {
            if !is_interface(name) {
                self.instance_ancestors(name);
            }
        }
        for (name, args) in &one.included_modules {
            let applied = self.instance_ancestors(name).apply(args);
            ancestors.splice(0..0, applied);
        }
        ancestors.insert(
            0,
            Ancestor::Instance(type_name.clone(), env.variables(&entry.params)),
        );
        for (name, args) in &one.prepended_modules {
            let applied = self.instance_ancestors(name).apply(args);
            ancestors.splice(0..0, applied);
        }
        let result = Rc::new(Ancestors { params, ancestors });
        self.instance_ancestors
            .insert(type_name.clone(), result.clone());
        result
    }

    fn interface_ancestors(&mut self, type_name: &Name) -> Rc<Ancestors> {
        if let Some(found) = self.interface_ancestors.get(type_name) {
            return found.clone();
        }
        let env = self.env;
        let params: Vec<Name> = env.interfaces[type_name]
            .params
            .iter()
            .map(|p| p.name.clone())
            .collect();
        let one = self.one_interface_ancestors(type_name);
        let mut ancestors: Vec<Ancestor> = Vec::new();
        for (name, args) in &one.included_interfaces {
            let applied = self.interface_ancestors(name).apply(args);
            ancestors.splice(0..0, applied);
        }
        ancestors.insert(
            0,
            Ancestor::Instance(
                type_name.clone(),
                env.variables(&env.interfaces[type_name].params),
            ),
        );
        let result = Rc::new(Ancestors { params, ancestors });
        self.interface_ancestors
            .insert(type_name.clone(), result.clone());
        result
    }

    fn singleton_ancestors(&mut self, type_name: &Name) -> Rc<Ancestors> {
        if let Some(found) = self.singleton_ancestors.get(type_name) {
            return found.clone();
        }
        let one = self.one_singleton_ancestors(type_name);
        let mut ancestors: Vec<Ancestor> = Vec::new();
        match &one.super_class {
            Some(Ancestor::Instance(super_name, super_args)) => {
                let applied = self.instance_ancestors(super_name).apply(super_args);
                ancestors.splice(0..0, applied);
            }
            Some(Ancestor::Singleton(super_name)) => {
                let inherited = self.singleton_ancestors(super_name).ancestors.clone();
                ancestors.splice(0..0, inherited);
            }
            None => {}
        }
        for (name, args) in &one.extended_modules {
            let applied = self.instance_ancestors(name).apply(args);
            ancestors.splice(0..0, applied);
        }
        ancestors.insert(0, Ancestor::Singleton(type_name.clone()));
        let result = Rc::new(Ancestors {
            params: vec![],
            ancestors,
        });
        self.singleton_ancestors
            .insert(type_name.clone(), result.clone());
        result
    }

    // ---- method builder

    fn setter(&mut self, name: &Name) -> Name {
        self.intern(format!("{name}="))
    }

    fn build_instance_methods(&mut self, type_name: &Name) -> Res<Rc<Methods>> {
        if let Some(found) = self.instance_methods.get(type_name) {
            return Ok(found.clone());
        }
        let env = self.env;
        let entry = &env.classes[type_name];
        let mut methods = Methods::default();
        let mut setters: HashMap<Name, Name> = HashMap::new();
        for decl in &entry.decls {
            let align = align_params(env, entry, decl);
            let mut accessibility = Acc::Public;
            for member in &decl.members {
                match &**member {
                    Member::Visibility(acc) => accessibility = *acc,
                    Member::Def {
                        kind, visibility, ..
                    } => {
                        let member = match &align {
                            Some(subst) => Rc::new(member_with_overloads(member, subst)),
                            None => member.clone(),
                        };
                        match kind {
                            MKind::Instance => {
                                methods.method(member, visibility.unwrap_or(accessibility))
                            }
                            MKind::SingletonInstance => methods.method(member, Acc::Private),
                            MKind::Singleton => {}
                        }
                    }
                    Member::Attr {
                        instance: true,
                        visibility,
                        name,
                        ..
                    } => {
                        let setter = self.setter(name);
                        setters.insert(name.clone(), setter);
                        let member = match (&align, &**member) {
                            (
                                Some(subst),
                                Member::Attr {
                                    reader,
                                    writer,
                                    instance,
                                    name,
                                    ivar,
                                    visibility,
                                    ty,
                                },
                            ) => Rc::new(Member::Attr {
                                reader: *reader,
                                writer: *writer,
                                instance: *instance,
                                name: name.clone(),
                                ivar: match ivar {
                                    Ivar::Default => Ivar::Default,
                                    Ivar::None => Ivar::None,
                                    Ivar::Named(n) => Ivar::Named(n.clone()),
                                },
                                visibility: *visibility,
                                ty: subst.sub(ty),
                            }),
                            _ => member.clone(),
                        };
                        methods.attribute(member, visibility.unwrap_or(accessibility), &|n| {
                            setters[n].clone()
                        });
                    }
                    Member::Alias { instance: true, .. } => methods.alias(member.clone()),
                    _ => {}
                }
            }
        }
        let methods = Rc::new(methods.validate()?);
        self.instance_methods
            .insert(type_name.clone(), methods.clone());
        Ok(methods)
    }

    fn build_singleton_methods(&mut self, type_name: &Name) -> Res<Rc<Methods>> {
        if let Some(found) = self.singleton_methods.get(type_name) {
            return Ok(found.clone());
        }
        let env = self.env;
        let entry = &env.classes[type_name];
        let mut methods = Methods::default();
        let mut setters: HashMap<Name, Name> = HashMap::new();
        for decl in &entry.decls {
            for member in &decl.members {
                match &**member {
                    Member::Def {
                        kind: MKind::Singleton | MKind::SingletonInstance,
                        visibility,
                        ..
                    } => methods.method(member.clone(), visibility.unwrap_or(Acc::Public)),
                    Member::Attr {
                        instance: false,
                        visibility,
                        name,
                        ..
                    } => {
                        let setter = self.setter(name);
                        setters.insert(name.clone(), setter);
                        methods.attribute(
                            member.clone(),
                            visibility.unwrap_or(Acc::Public),
                            &|n| setters[n].clone(),
                        );
                    }
                    Member::Alias {
                        instance: false, ..
                    } => methods.alias(member.clone()),
                    _ => {}
                }
            }
        }
        let methods = Rc::new(methods.validate()?);
        self.singleton_methods
            .insert(type_name.clone(), methods.clone());
        Ok(methods)
    }

    fn build_interface_methods(&mut self, type_name: &Name) -> Res<Rc<Methods>> {
        if let Some(found) = self.interface_methods.get(type_name) {
            return Ok(found.clone());
        }
        let mut methods = Methods::default();
        for member in &self.env.interfaces[type_name].members {
            match &**member {
                Member::Def { .. } => methods.method(member.clone(), Acc::Public),
                Member::Alias { .. } => methods.alias(member.clone()),
                _ => {}
            }
        }
        let methods = Rc::new(methods.validate()?);
        self.interface_methods
            .insert(type_name.clone(), methods.clone());
        Ok(methods)
    }

    // ---- definitions

    fn attr_method_type(&mut self, name: &Name, setter: bool, attr_type: Ty) -> Ty {
        let kinds = &self.env.kinds;
        let (shape, kids) = if setter {
            (
                format!("[1, 0, false, 0, [], [], false, [:{name}], false]"),
                vec![attr_type.clone(), attr_type],
            )
        } else {
            (
                "[0, 0, false, 0, [], [], false, [], false]".to_string(),
                vec![attr_type],
            )
        };
        let shape = self.intern(shape);
        let function = node(&kinds.function, shape, kids);
        let atom = self.intern("|0".to_string());
        node(&self.env.kinds.method_type, atom, vec![function])
    }

    #[allow(clippy::too_many_arguments)]
    fn define_method(
        &mut self,
        methods: &mut HashMap<Name, Rc<Method>>,
        definition: &Definition,
        mdef: &MDef,
        subst: &Subst,
        self_type_methods: Option<&HashMap<Name, Rc<Method>>>,
        defined_in: &Name,
        implemented_in: Option<&Name>,
    ) -> Res<()> {
        let name = &mdef.name;
        let existing = methods
            .get(name)
            .or_else(|| definition.methods.get(name))
            .cloned();
        let sub = |ty: &Ty| {
            if subst.is_empty() {
                ty.clone()
            } else {
                subst.sub(ty)
            }
        };
        let mut method = match mdef.originals.first().map(|m| &**m) {
            Some(Member::Alias {
                instance,
                new_name,
                old_name,
            }) => {
                let original = methods
                    .get(old_name)
                    .or_else(|| definition.methods.get(old_name))
                    .or_else(|| self_type_methods.and_then(|m| m.get(old_name)))
                    .cloned()
                    .ok_or_else(|| format!("unknown alias {old_name}"))?;
                Method {
                    defs: original
                        .defs
                        .iter()
                        .map(|d| d.with(d.ty.clone(), defined_in.clone(), implemented_in.cloned()))
                        .collect(),
                    accessibility: special_accessibility(*instance, new_name)
                        .unwrap_or(original.accessibility),
                    alias_of: Some(original.clone()),
                    alias_member: Some(old_name.clone()),
                }
            }
            Some(Member::Def {
                kind,
                visibility,
                overloads,
                ..
            }) => {
                if methods.contains_key(name) {
                    return Err(format!("duplicated method {name}"));
                }
                let is_instance = matches!(kind, MKind::Instance | MKind::SingletonInstance);
                Method {
                    defs: overloads
                        .iter()
                        .map(|o| TypeDef {
                            ty: sub(o),
                            defined_in: defined_in.clone(),
                            implemented_in: implemented_in.cloned(),
                        })
                        .collect(),
                    accessibility: visibility
                        .or(special_accessibility(is_instance, name))
                        .unwrap_or(mdef.accessibilities[0]),
                    alias_of: None,
                    alias_member: None,
                }
            }
            Some(Member::Attr {
                instance,
                visibility,
                ty,
                ..
            }) => {
                if methods.contains_key(name) {
                    return Err(format!("duplicated method {name}"));
                }
                let attr_type = subst.sub(ty);
                let setter = name.ends_with('=');
                let attr_name: Name = if setter {
                    Rc::from(&name[..name.len() - 1])
                } else {
                    name.clone()
                };
                let method_type = self.attr_method_type(&attr_name, setter, attr_type);
                Method {
                    defs: vec![TypeDef {
                        ty: method_type,
                        defined_in: defined_in.clone(),
                        implemented_in: implemented_in.cloned(),
                    }],
                    accessibility: visibility
                        .or(special_accessibility(*instance, name))
                        .unwrap_or(mdef.accessibilities[0]),
                    alias_of: None,
                    alias_member: None,
                }
            }
            None => {
                let existing = existing.ok_or_else(|| format!("invalid overload {name}"))?;
                Method {
                    defs: existing
                        .defs
                        .iter()
                        .map(|d| {
                            d.with(d.ty.clone(), d.defined_in.clone(), implemented_in.cloned())
                        })
                        .collect(),
                    accessibility: existing.accessibility,
                    alias_of: existing.alias_of.clone(),
                    alias_member: None,
                }
            }
            Some(_) => unreachable!(),
        };
        for overloading in &mdef.overloads {
            let Member::Def { overloads, .. } = &**overloading else {
                unreachable!()
            };
            for overload in overloads.iter().rev() {
                method.defs.insert(
                    0,
                    TypeDef {
                        ty: sub(overload),
                        defined_in: defined_in.clone(),
                        implemented_in: implemented_in.cloned(),
                    },
                );
            }
        }
        methods.insert(name.clone(), Rc::new(method));
        Ok(())
    }

    fn interface_ancestors_with_sources(
        &mut self,
        interfaces: &[(Name, Vec<Ty>)],
    ) -> Vec<(Name, Vec<Ty>)> {
        let mut all = Vec::new();
        for (name, args) in interfaces {
            all.push((name.clone(), args.clone()));
            for ancestor in self.interface_ancestors(name).ancestors.iter().skip(1) {
                if let Ancestor::Instance(n, a) = ancestor {
                    all.push((n.clone(), a.clone()));
                }
            }
        }
        all
    }

    #[allow(clippy::too_many_arguments)]
    fn import_methods(
        &mut self,
        definition: &mut Definition,
        module_name: &Name,
        module_methods: &Methods,
        interfaces: &[(Name, Vec<Ty>)],
        subst: &Subst,
        self_type_methods: Option<&HashMap<Name, Rc<Method>>>,
    ) -> Res<()> {
        let mut new_methods: HashMap<Name, Rc<Method>> = HashMap::new();
        let mut seen: HashSet<Name> = HashSet::new();
        for (iface, args) in interfaces {
            let methods = self.build_interface_methods(iface)?;
            let subst_ = if args.is_empty() {
                subst.clone()
            } else {
                match self
                    .env
                    .application(&self.env.interfaces[iface].params, args)
                {
                    Some(s) => subst.plus(&s),
                    None => subst.clone(),
                }
            };
            for mdef in methods.sorted()? {
                if !seen.insert(mdef.name.clone()) {
                    return Err(format!("duplicated interface method {}", mdef.name));
                }
                self.define_method(
                    &mut new_methods,
                    definition,
                    mdef,
                    &subst_,
                    None,
                    iface,
                    Some(module_name),
                )?;
            }
        }
        let implemented_in = if is_interface(module_name) {
            None
        } else {
            Some(module_name)
        };
        for mdef in module_methods.sorted()? {
            self.define_method(
                &mut new_methods,
                definition,
                mdef,
                subst,
                self_type_methods,
                module_name,
                implemented_in,
            )?;
        }
        definition.methods.extend(new_methods);
        Ok(())
    }

    fn define_interface(
        &mut self,
        definition: &mut Definition,
        type_name: &Name,
        subst: &Subst,
    ) -> Res<()> {
        let included: Vec<(Name, Vec<Ty>)> = self
            .interface_ancestors(type_name)
            .ancestors
            .iter()
            .skip(1)
            .filter_map(|a| {
                if let Ancestor::Instance(n, args) = a {
                    Some((n.clone(), args.clone()))
                } else {
                    None
                }
            })
            .collect();
        let methods = self.build_interface_methods(type_name)?;
        self.import_methods(definition, type_name, &methods, &included, subst, None)
    }

    fn define_instance(
        &mut self,
        definition: &mut Definition,
        type_name: &Name,
        subst: &Subst,
        define_class_vars: bool,
    ) -> Res<()> {
        let env = self.env;
        let one = self.one_instance_ancestors(type_name);
        let methods = self.build_instance_methods(type_name)?;
        let mut self_type_methods: HashMap<Name, Rc<Method>> = HashMap::new();
        for (name, args) in &one.self_types {
            let defn = if is_interface(name) {
                self.build_interface(name)?
            } else {
                self.build_instance(name)?
            };
            let s = subst.plus(&env.tapp_subst(name, args));
            for (method_name, method) in &defn.methods {
                self_type_methods.insert(method_name.clone(), Rc::new(method.sub(&s)));
            }
        }
        for (name, args) in &one.included_modules {
            self.define_instance(
                definition,
                name,
                &subst.plus(&env.tapp_subst(name, args)),
                define_class_vars,
            )?;
        }
        let interfaces = self.interface_ancestors_with_sources(&one.included_interfaces);
        self.import_methods(
            definition,
            type_name,
            &methods,
            &interfaces,
            subst,
            Some(&self_type_methods),
        )?;
        for (name, args) in &one.prepended_modules {
            self.define_instance(
                definition,
                name,
                &subst.plus(&env.tapp_subst(name, args)),
                define_class_vars,
            )?;
        }
        let entry = &env.classes[type_name];
        for decl in &entry.decls {
            let subst_ = match align_params(env, entry, decl) {
                Some(align) => subst.plus(&align),
                None => subst.clone(),
            };
            for member in &decl.members {
                match &**member {
                    Member::Attr {
                        instance: true,
                        name,
                        ivar,
                        ty,
                        ..
                    } => {
                        let ivar_name = match ivar {
                            Ivar::None => None,
                            Ivar::Named(n) => Some(n.clone()),
                            Ivar::Default => Some(self.intern(format!("@{name}"))),
                        };
                        if let Some(ivar_name) = ivar_name {
                            definition.ivars.insert(
                                ivar_name,
                                Variable {
                                    ty: subst_.sub(ty),
                                    declared_in: type_name.clone(),
                                },
                            );
                        }
                    }
                    Member::InstanceVariable(name, ty) => {
                        definition.ivars.insert(
                            name.clone(),
                            Variable {
                                ty: subst_.sub(ty),
                                declared_in: type_name.clone(),
                            },
                        );
                    }
                    Member::ClassVariable(name, ty) if define_class_vars => {
                        definition.cvars.insert(
                            name.clone(),
                            Variable {
                                ty: ty.clone(),
                                declared_in: type_name.clone(),
                            },
                        );
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }

    fn build_instance(&mut self, type_name: &Name) -> Res<Rc<Definition>> {
        let env = self.env;
        let type_name = env.normalize(type_name);
        if let Some(found) = self.instance_cache.get(&type_name) {
            return Ok(found.clone());
        }
        self.instance_ancestors(&type_name);
        let entry = &env.classes[&type_name];
        let one = self.one_instance_ancestors(&type_name);
        self.build_instance_methods(&type_name)?;
        let mut definition = Definition::default();
        if entry.is_class {
            if let Some(Ancestor::Instance(super_name, super_args)) = &one.super_class {
                let defn = self.build_instance(super_name)?;
                let defn = if super_args.is_empty() {
                    defn.copy()
                } else {
                    defn.sub(&env.tapp_subst(super_name, super_args))
                };
                definition.methods.extend(defn.methods);
                definition.ivars.extend(defn.ivars);
                definition.cvars.extend(defn.cvars);
            }
        } else {
            for (name, args) in &one.self_types {
                let subst = env.tapp_subst(name, args);
                if is_interface(name) {
                    self.define_interface(&mut definition, name, &subst)?;
                } else {
                    self.define_instance(&mut definition, name, &subst, true)?;
                }
            }
        }
        self.define_instance(&mut definition, &type_name, &Subst::default(), true)?;
        let definition = Rc::new(definition);
        self.instance_cache.insert(type_name, definition.clone());
        Ok(definition)
    }

    fn build_singleton0(&mut self, type_name: &Name) -> Res<Rc<Definition>> {
        if let Some(found) = self.singleton0_cache.get(type_name) {
            return Ok(found.clone());
        }
        let env = self.env;
        self.singleton_ancestors(type_name);
        let one = self.one_singleton_ancestors(type_name);
        let methods = self.build_singleton_methods(type_name)?;
        let mut definition = Definition::default();
        if let Some(super_class) = &one.super_class {
            let defn = match super_class {
                Ancestor::Instance(name, _) => self.build_instance(name)?,
                Ancestor::Singleton(name) => self.build_singleton0(name)?,
            };
            definition
                .methods
                .extend(defn.methods.iter().map(|(k, v)| (k.clone(), v.clone())));
            definition
                .ivars
                .extend(defn.ivars.iter().map(|(k, v)| (k.clone(), v.clone())));
        }
        for (name, args) in &one.extended_modules {
            self.define_instance(&mut definition, name, &env.tapp_subst(name, args), false)?;
        }
        let interfaces = self.interface_ancestors_with_sources(&one.extended_interfaces);
        self.import_methods(
            &mut definition,
            type_name,
            &methods,
            &interfaces,
            &Subst::default(),
            None,
        )?;
        let entry = &env.classes[type_name];
        for decl in &entry.decls {
            for member in &decl.members {
                match &**member {
                    Member::Attr {
                        instance: false,
                        name,
                        ivar,
                        ty,
                        ..
                    } => {
                        let ivar_name = match ivar {
                            Ivar::None => None,
                            Ivar::Named(n) => Some(n.clone()),
                            Ivar::Default => Some(self.intern(format!("@{name}"))),
                        };
                        if let Some(ivar_name) = ivar_name {
                            definition.ivars.insert(
                                ivar_name,
                                Variable {
                                    ty: ty.clone(),
                                    declared_in: type_name.clone(),
                                },
                            );
                        }
                    }
                    Member::ClassInstanceVariable(name, ty) => {
                        definition.ivars.insert(
                            name.clone(),
                            Variable {
                                ty: ty.clone(),
                                declared_in: type_name.clone(),
                            },
                        );
                    }
                    _ => {}
                }
            }
        }
        let instance = self.build_instance(type_name)?;
        definition.cvars = instance.cvars.clone();
        let definition = Rc::new(definition);
        self.singleton0_cache
            .insert(type_name.clone(), definition.clone());
        Ok(definition)
    }

    /// `initialize`'s method type as the `new` RBS types for a class.
    fn typed_new_type(&mut self, entry_name: &Name, method_type: &Ty) -> Ty {
        let env = self.env;
        let kinds = &env.kinds;
        let entry = &env.classes[entry_name];
        let class_params: Vec<Name> = entry.params.iter().map(|p| p.name.clone()).collect();
        let (names_part, block_part) = method_type.atom.split_once('|').unwrap_or(("", "0"));
        let method_params: Vec<&str> = names_part.split(',').filter(|n| !n.is_empty()).collect();
        let param_count = method_params.len();
        let method_param_nodes: Vec<Ty> = method_type.kids[..param_count].to_vec();
        let mut body: Vec<Ty> = method_type.kids[param_count..].to_vec();
        let mut new_names: Vec<String> = method_params.iter().map(|n| n.to_string()).collect();
        let mut param_nodes: Vec<Ty> = method_param_nodes.clone();
        if method_params
            .iter()
            .any(|n| class_params.iter().any(|c| &**c == *n))
        {
            let mut renames = Subst::default();
            for (index, name) in method_params.iter().enumerate() {
                if class_params.iter().any(|c| &**c == *name) {
                    self.fresh += 1;
                    let fresh = self.intern(format!("{name}@{}", self.fresh));
                    let from = self.intern(name.to_string());
                    renames.add(&from, node(&kinds.variable, fresh.clone(), vec![]));
                    new_names[index] = fresh.to_string();
                    let (_, rest) = param_nodes[index].atom.split_once('|').unwrap_or(("", ""));
                    let atom = self.intern(format!("{fresh}|{rest}"));
                    param_nodes[index] = node(
                        &param_nodes[index].kind,
                        atom,
                        param_nodes[index].kids.clone(),
                    );
                }
            }
            body = body.iter().map(|kid| renames.sub(kid)).collect();
        }
        let mut all_names: Vec<String> = class_params.iter().map(|n| n.to_string()).collect();
        all_names.extend(new_names);
        let mut kids: Vec<Ty> = entry.param_nodes.clone();
        kids.extend(param_nodes);
        let instance = node(
            &kinds.class_instance,
            entry_name.clone(),
            env.variables(&entry.params),
        );
        let map_self = |ty: &Ty| {
            if &*ty.kind == "Self" {
                instance.clone()
            } else {
                ty.clone()
            }
        };
        let map_function = |function: &Ty, with_return: bool| -> Ty {
            let mut function_kids: Vec<Ty> = function.kids.iter().map(map_self).collect();
            if with_return {
                *function_kids.last_mut().unwrap() = instance.clone();
            }
            node(&function.kind, function.atom.clone(), function_kids)
        };
        let function = map_function(&body[0], true);
        let mut rest: Vec<Ty> = vec![function];
        if let Some(block) = body.get(1) {
            let mut block_kids: Vec<Ty> = vec![map_function(&block.kids[0], false)];
            if let Some(self_type) = block.kids.get(1) {
                block_kids.push(map_self(self_type));
            }
            rest.push(node(&block.kind, block.atom.clone(), block_kids));
        }
        kids.extend(rest);
        let atom = self.intern(format!("{}|{}", all_names.join(","), block_part));
        node(&kinds.method_type, atom, kids)
    }

    fn build_singleton(&mut self, type_name: &Name) -> Res<Rc<Definition>> {
        let env = self.env;
        let type_name = env.normalize(type_name);
        if let Some(found) = self.singleton_cache.get(&type_name) {
            return Ok(found.clone());
        }
        self.singleton_ancestors(&type_name);
        let entry = &env.classes[&type_name];
        let mut definition = self.build_singleton0(&type_name)?.copy();
        if entry.is_class {
            let new_method = definition
                .methods
                .get(&env.new_name)
                .cloned()
                .ok_or("no new")?;
            if new_method.defs.iter().all(|d| d.defined_in == env.class) {
                let alias_methods: Vec<Name> = definition
                    .methods
                    .iter()
                    .filter(|(_, method)| {
                        let mut current = Some((*method).clone());
                        while let Some(m) = current {
                            if let Some(of) = &m.alias_of {
                                if Method::same(of, &new_method) {
                                    return true;
                                }
                            }
                            current = m.alias_of.clone();
                        }
                        false
                    })
                    .map(|(name, _)| name.clone())
                    .collect();
                let instance = self.build_instance(&type_name)?;
                if let Some(initialize) = instance.methods.get(&env.initialize_name).cloned() {
                    let defs: Vec<TypeDef> = initialize
                        .defs
                        .iter()
                        .map(|d| TypeDef {
                            ty: self.typed_new_type(&type_name, &d.ty),
                            defined_in: d.defined_in.clone(),
                            implemented_in: d.implemented_in.clone(),
                        })
                        .collect();
                    let typed_new = Rc::new(Method {
                        defs,
                        accessibility: Acc::Public,
                        alias_of: None,
                        alias_member: None,
                    });
                    definition
                        .methods
                        .insert(env.new_name.clone(), typed_new.clone());
                    for alias_name in alias_methods {
                        let old = definition.methods[&alias_name].clone();
                        let updated = Method {
                            defs: typed_new
                                .defs
                                .iter()
                                .map(|d| {
                                    d.with(
                                        d.ty.clone(),
                                        d.defined_in.clone(),
                                        d.implemented_in.clone(),
                                    )
                                })
                                .collect(),
                            accessibility: old.accessibility,
                            alias_of: Some(typed_new.clone()),
                            alias_member: old.alias_member.clone(),
                        };
                        definition.methods.insert(alias_name, Rc::new(updated));
                    }
                }
            }
        }
        let definition = Rc::new(definition);
        self.singleton_cache.insert(type_name, definition.clone());
        Ok(definition)
    }

    fn build_interface(&mut self, type_name: &Name) -> Res<Rc<Definition>> {
        if let Some(found) = self.interface_cache.get(type_name) {
            return Ok(found.clone());
        }
        let env = self.env;
        let params: Vec<Name> = env.interfaces[type_name]
            .params
            .iter()
            .map(|p| p.name.clone())
            .collect();
        let subst = Subst::build(&params, &env.variables(&env.interfaces[type_name].params));
        let mut definition = Definition::default();
        self.define_interface(&mut definition, type_name, &subst)?;
        let definition = Rc::new(definition);
        self.interface_cache
            .insert(type_name.clone(), definition.clone());
        Ok(definition)
    }
}

// ----------------------------------------------------------------- loading ----

struct Interner(HashMap<String, Name>);

impl Interner {
    fn get(&mut self, s: &str) -> Name {
        if let Some(found) = self.0.get(s) {
            return found.clone();
        }
        let name: Name = Rc::from(s);
        self.0.insert(s.to_string(), name.clone());
        name
    }
}

fn visibility(s: &str) -> Option<Acc> {
    match s {
        "public" => Some(Acc::Public),
        "private" => Some(Acc::Private),
        _ => None,
    }
}

fn load(path: &str) -> (Env, Vec<Name>, Vec<Name>) {
    let mut names = Interner(HashMap::new());
    let mut types: HashMap<u64, Ty> = HashMap::new();
    let mut classes: HashMap<Name, ClassEntry> = HashMap::new();
    let mut interfaces: HashMap<Name, InterfaceEntry> = HashMap::new();
    let mut aliases: HashMap<Name, Name> = HashMap::new();
    let mut class_order: Vec<Name> = Vec::new();
    let mut interface_order: Vec<Name> = Vec::new();

    let split = |s: &str| -> Vec<String> {
        if s.is_empty() {
            vec![]
        } else {
            s.split(',').map(String::from).collect()
        }
    };
    let type_list = |s: &str, types: &HashMap<u64, Ty>| -> Vec<Ty> {
        split(s)
            .iter()
            .map(|id| types[&id.parse::<u64>().unwrap()].clone())
            .collect()
    };

    for line in BufReader::new(File::open(path).unwrap()).lines() {
        let line = line.unwrap();
        let f: Vec<&str> = line.split('\t').collect();
        let field = |i: usize| f.get(i).copied().unwrap_or("");
        let push_member =
            |classes: &mut HashMap<Name, ClassEntry>, names: &mut Interner, member: Member| {
                let index: usize = field(2).parse().unwrap();
                classes.get_mut(&*names.get(field(1))).unwrap().decls[index]
                    .members
                    .push(Rc::new(member));
            };
        match f[0] {
            "T" => {
                let kids = type_list(field(4), &types);
                let ty = Rc::new(Node {
                    kind: names.get(field(2)),
                    atom: names.get(field(3)),
                    kids,
                });
                types.insert(field(1).parse().unwrap(), ty);
            }
            "A" => {
                aliases.insert(names.get(field(1)), names.get(field(2)));
            }
            "C" | "I" => {
                let (param_field, default_field) = if f[0] == "C" {
                    (field(3), field(4))
                } else {
                    (field(2), field(3))
                };
                let params: Vec<Param> = split(param_field)
                    .iter()
                    .zip(split(default_field))
                    .map(|(name, default)| Param {
                        name: names.get(name),
                        default: if default == "-" {
                            None
                        } else {
                            Some(types[&default.parse::<u64>().unwrap()].clone())
                        },
                    })
                    .collect();
                let name = names.get(field(1));
                if f[0] == "C" {
                    class_order.push(name.clone());
                    classes.insert(
                        name,
                        ClassEntry {
                            is_class: field(2) == "class",
                            params,
                            param_nodes: vec![],
                            decls: vec![],
                            self_types: vec![],
                        },
                    );
                } else {
                    interface_order.push(name.clone());
                    interfaces.insert(
                        name,
                        InterfaceEntry {
                            params,
                            includes: vec![],
                            members: vec![],
                        },
                    );
                }
            }
            "CP" => {
                classes.get_mut(&*names.get(field(1))).unwrap().param_nodes =
                    type_list(field(2), &types);
            }
            "D" => {
                let entry = classes.get_mut(&*names.get(field(1))).unwrap();
                let super_class = if field(4) == "-" {
                    None
                } else {
                    Some((names.get(field(4)), type_list(field(5), &types)))
                };
                entry.decls.push(Decl {
                    params: split(field(3)).iter().map(|p| names.get(p)).collect(),
                    super_class,
                    mixins: vec![],
                    members: vec![],
                });
            }
            "M" => {
                let index: usize = field(2).parse().unwrap();
                let mixin = Mixin {
                    op: names.get(field(3)),
                    target: names.get(field(4)),
                    args: type_list(field(5), &types),
                };
                classes.get_mut(&*names.get(field(1))).unwrap().decls[index]
                    .mixins
                    .push(mixin);
            }
            "VIS" => push_member(
                &mut classes,
                &mut names,
                Member::Visibility(visibility(field(3)).unwrap()),
            ),
            "DEF" => {
                let kind = match field(3) {
                    "instance" => MKind::Instance,
                    "singleton" => MKind::Singleton,
                    _ => MKind::SingletonInstance,
                };
                let member = Member::Def {
                    kind,
                    name: names.get(field(4)),
                    visibility: visibility(field(5)),
                    overloading: field(6) == "1",
                    overloads: type_list(field(7), &types),
                };
                push_member(&mut classes, &mut names, member);
            }
            "ATTR" => {
                let which = field(3);
                let ivar = match field(6) {
                    "-" => Ivar::Default,
                    "~" => Ivar::None,
                    other => Ivar::Named(names.get(other)),
                };
                let member = Member::Attr {
                    reader: which != "writer",
                    writer: which != "reader",
                    instance: field(4) == "instance",
                    name: names.get(field(5)),
                    ivar,
                    visibility: visibility(field(7)),
                    ty: types[&field(8).parse::<u64>().unwrap()].clone(),
                };
                push_member(&mut classes, &mut names, member);
            }
            "ALIAS" => {
                let member = Member::Alias {
                    instance: field(3) == "instance",
                    new_name: names.get(field(4)),
                    old_name: names.get(field(5)),
                };
                push_member(&mut classes, &mut names, member);
            }
            "IVAR" | "CIVAR" | "CVAR" => {
                let (name, ty) = (
                    names.get(field(3)),
                    types[&field(4).parse::<u64>().unwrap()].clone(),
                );
                let member = match f[0] {
                    "IVAR" => Member::InstanceVariable(name, ty),
                    "CIVAR" => Member::ClassInstanceVariable(name, ty),
                    _ => Member::ClassVariable(name, ty),
                };
                push_member(&mut classes, &mut names, member);
            }
            "S" => {
                let self_type = (names.get(field(2)), type_list(field(3), &types));
                classes
                    .get_mut(&*names.get(field(1)))
                    .unwrap()
                    .self_types
                    .push(self_type);
            }
            "IM" => {
                let include = (names.get(field(2)), type_list(field(3), &types));
                interfaces
                    .get_mut(&*names.get(field(1)))
                    .unwrap()
                    .includes
                    .push(include);
            }
            "IDEF" => {
                let member = Member::Def {
                    kind: MKind::Instance,
                    name: names.get(field(2)),
                    visibility: None,
                    overloading: field(3) == "1",
                    overloads: type_list(field(4), &types),
                };
                interfaces
                    .get_mut(&*names.get(field(1)))
                    .unwrap()
                    .members
                    .push(Rc::new(member));
            }
            "IALIAS" => {
                let member = Member::Alias {
                    instance: true,
                    new_name: names.get(field(2)),
                    old_name: names.get(field(3)),
                };
                interfaces
                    .get_mut(&*names.get(field(1)))
                    .unwrap()
                    .members
                    .push(Rc::new(member));
            }
            other => panic!("unknown line {other}"),
        }
    }
    let empty = names.get("");
    let env = Env {
        classes,
        interfaces,
        aliases,
        any: Rc::new(Node {
            kind: names.get("Any"),
            atom: empty.clone(),
            kids: vec![],
        }),
        object: names.get("::Object"),
        basic_object: names.get("::BasicObject"),
        class: names.get("::Class"),
        module: names.get("::Module"),
        new_name: names.get("new"),
        initialize_name: names.get("initialize"),
        kinds: Kinds {
            variable: names.get("Variable"),
            class_instance: names.get("ClassInstance"),
            method_type: names.get("MethodType"),
            function: names.get("Function"),
            empty,
        },
    };
    (env, class_order, interface_order)
}

fn crc32(bytes: &[u8]) -> u32 {
    static TABLE: std::sync::OnceLock<[u32; 256]> = std::sync::OnceLock::new();
    let table = TABLE.get_or_init(|| {
        let mut table = [0u32; 256];
        for (i, slot) in table.iter_mut().enumerate() {
            let mut c = i as u32;
            for _ in 0..8 {
                c = if c & 1 != 0 {
                    0xEDB8_8320 ^ (c >> 1)
                } else {
                    c >> 1
                };
            }
            *slot = c;
        }
        table
    });
    let mut crc = 0xFFFF_FFFFu32;
    for &b in bytes {
        crc = table[((crc ^ b as u32) & 0xFF) as usize] ^ (crc >> 8);
    }
    crc ^ 0xFFFF_FFFF
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let passes: usize = args.get(3).map(|p| p.parse().unwrap()).unwrap_or(3);
    let dump = args.get(4).cloned();
    let (env, class_order, interface_order) = load(&args[1]);
    let _ = &env.kinds.empty;

    let mut expected: HashMap<(String, String), (u32, usize)> = HashMap::new();
    let mut failed: HashSet<String> = HashSet::new();
    for line in BufReader::new(File::open(&args[2]).unwrap()).lines() {
        let line = line.unwrap();
        let f: Vec<&str> = line.split('\t').collect();
        if f[1] == "failed" {
            failed.insert(f[2].to_string());
            continue;
        }
        expected.insert(
            (f[1].to_string(), f[2].to_string()),
            (f[3].parse().unwrap(), f[4].parse().unwrap()),
        );
    }

    let mut builder = Builder::new(&env);
    let (mut checked, mut mismatches, mut errors) = (0, 0, 0);
    let mut mismatched_kinds: HashMap<&str, usize> = HashMap::new();
    let mut examples: Vec<String> = Vec::new();
    let mut check = |kind: &'static str, name: &Name, result: Res<Rc<Definition>>| {
        if failed.contains(&**name) {
            return;
        }
        checked += 1;
        match result {
            Ok(defn) => {
                let mut text = String::new();
                defn.render(&mut text);
                if dump.as_deref() == Some(&**name) {
                    println!("### {kind} {name}\n{text}");
                }
                if expected.get(&(kind.to_string(), name.to_string()))
                    != Some(&(crc32(text.as_bytes()), text.len()))
                {
                    mismatches += 1;
                    *mismatched_kinds.entry(kind).or_default() += 1;
                    if examples.len() < 12 {
                        examples.push(format!("{kind} {name}"));
                    }
                }
            }
            Err(error) => {
                errors += 1;
                if examples.len() < 12 {
                    examples.push(format!("{kind} {name}: error {error}"));
                }
            }
        }
    };
    for name in &class_order {
        let instance = builder.build_instance(name);
        check("instance", name, instance);
        let singleton = builder.build_singleton(name);
        check("singleton", name, singleton);
    }
    for name in &interface_order {
        let interface = builder.build_interface(name);
        check("interface", name, interface);
    }
    println!(
        "checked={checked} mismatches={mismatches} errors={errors} by-kind={mismatched_kinds:?}"
    );
    for example in &examples {
        println!("  {example}");
    }
    if mismatches > 0 || errors > 0 {
        std::process::exit(1);
    }

    let mut times = Vec::new();
    for _ in 0..passes {
        let start = Instant::now();
        let mut builder = Builder::new(&env);
        let mut sink = 0usize;
        for name in &class_order {
            sink += builder
                .build_instance(name)
                .map(|d| d.methods.len())
                .unwrap_or(0);
            sink += builder
                .build_singleton(name)
                .map(|d| d.methods.len())
                .unwrap_or(0);
        }
        for name in &interface_order {
            sink += builder
                .build_interface(name)
                .map(|d| d.methods.len())
                .unwrap_or(0);
        }
        std::hint::black_box(sink);
        times.push(start.elapsed().as_secs_f64());
    }
    let best = times.iter().cloned().fold(f64::INFINITY, f64::min);
    println!(
        "rust definitions passes(s)={:?} best={:.4}",
        times
            .iter()
            .map(|t| (t * 1000.0).round() / 1000.0)
            .collect::<Vec<_>>(),
        best
    );
}
