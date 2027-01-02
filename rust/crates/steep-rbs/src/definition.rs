//! RBS's `DefinitionBuilder` over a resolved environment: ancestors, the
//! methods each declaration contributes (`MethodBuilder`), and the instance,
//! singleton and interface definitions built from them.

use std::rc::Rc;
use steep_types::collections::{HashMap, HashSet};

use steep_types::{Symbol, TypeId, Types};

use crate::ast::{
    Decl, Ivar as AstIvar, Member as AstMember, MethodKind, Namespace, Signature, TypeLocations,
    Visibility,
};

pub type Name = Rc<str>;
pub type Res<T> = Result<T, String>;

// ----------------------------------------------------------- substitution ----

/// `RBS::Substitution`: type variables, by name, to types.
#[derive(Clone, Default)]
pub struct Subst {
    mapping: Vec<(Symbol, TypeId)>,
}

impl Subst {
    fn build(variables: &[Symbol], types: &[TypeId]) -> Subst {
        assert_eq!(variables.len(), types.len(), "broken substitution");
        let mut subst = Subst::default();
        for (&variable, &ty) in variables.iter().zip(types) {
            subst.add(variable, ty);
        }
        subst
    }

    fn is_empty(&self) -> bool {
        self.mapping.is_empty()
    }

    fn add(&mut self, from: Symbol, to: TypeId) {
        match self.mapping.iter_mut().find(|(name, _)| *name == from) {
            Some(slot) => slot.1 = to,
            None => self.mapping.push((from, to)),
        }
    }

    fn get(&self, name: Symbol) -> Option<TypeId> {
        self.mapping
            .iter()
            .find(|(from, _)| *from == name)
            .map(|&(_, to)| to)
    }

    /// `Substitution#+`.
    fn plus(&self, other: &Subst, kinds: &Kinds, types: &Types) -> Subst {
        if other.is_empty() {
            return self.clone();
        }
        if self.is_empty() {
            return other.clone();
        }
        let mut result = self.clone();
        for &(var, ty) in &other.mapping {
            if self.get(var).is_some() {
                result.add(var, self.apply(ty, kinds, types));
            } else {
                result.add(var, ty);
            }
        }
        result
    }

    /// `Substitution#[]`: `ty` itself replaced where it is a mapped variable.
    fn apply(&self, ty: TypeId, kinds: &Kinds, types: &Types) -> TypeId {
        let node = types.node(ty);
        if node.kind == kinds.variable {
            if let Some(to) = self.get(node.atom) {
                return to;
            }
        }
        ty
    }

    fn without(&self, names: &[Symbol]) -> Subst {
        Subst {
            mapping: self
                .mapping
                .iter()
                .filter(|(from, _)| !names.contains(from))
                .copied()
                .collect(),
        }
    }

    fn sub(&self, ty: TypeId, kinds: &Kinds, types: &mut Types) -> TypeId {
        if self.is_empty() {
            return ty;
        }
        let (kind, atom) = (types.node(ty).kind, types.node(ty).atom);
        if kind == kinds.variable {
            return self.get(atom).unwrap_or(ty);
        }
        if kind == kinds.method_type {
            let bound = bound_names(types, ty);
            let inner = self.without(&bound);
            if inner.is_empty() {
                return ty;
            }
            return inner.sub_kids(ty, kinds, types);
        }
        self.sub_kids(ty, kinds, types)
    }

    fn sub_kids(&self, ty: TypeId, kinds: &Kinds, types: &mut Types) -> TypeId {
        let kids: Vec<TypeId> = types.node(ty).kids.to_vec();
        if kids.is_empty() {
            return ty;
        }
        let replaced: Vec<TypeId> = kids
            .iter()
            .map(|&kid| self.sub(kid, kinds, types))
            .collect();
        if replaced == kids {
            return ty;
        }
        let (kind, atom) = (types.node(ty).kind, types.node(ty).atom);
        types.intern(kind, atom, &replaced)
    }
}

/// The names a `MethodType` binds, from its atom (`names|block`).
fn bound_names(types: &Types, method_type: TypeId) -> Vec<Symbol> {
    let atom = types.text(types.node(method_type).atom);
    atom.split('|')
        .next()
        .unwrap_or("")
        .split(',')
        .filter(|name| !name.is_empty())
        .filter_map(|name| types.find_symbol(name))
        .collect()
}

pub struct Kinds {
    variable: Symbol,
    class_instance: Symbol,
    method_type: Symbol,
    self_kind: Symbol,
    any: TypeId,
}

impl Kinds {
    fn new(types: &mut Types) -> Kinds {
        let (any_kind, empty) = (types.symbol("Any"), types.symbol(""));
        Kinds {
            variable: types.symbol("Variable"),
            class_instance: types.symbol("ClassInstance"),
            method_type: types.symbol("MethodType"),
            self_kind: types.symbol("Self"),
            any: types.intern(any_kind, empty, &[]),
        }
    }
}

// --------------------------------------------------------------- entries ----

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Variance {
    Invariant,
    Covariant,
    Contravariant,
}

#[derive(Clone)]
pub struct Param {
    name: Symbol,
    default: Option<TypeId>,
    upper: Option<TypeId>,
    variance: Variance,
    unchecked: bool,
}

impl Param {
    pub fn default(&self) -> Option<TypeId> {
        self.default
    }

    pub fn name(&self) -> Symbol {
        self.name
    }

    pub fn has_default(&self) -> bool {
        self.default.is_some()
    }

    /// `upper_bound_type`.
    pub fn upper_bound(&self) -> Option<TypeId> {
        self.upper
    }

    /// `:covariant`, `:contravariant` or `:invariant`.
    pub fn variance(&self) -> &'static str {
        match self.variance {
            Variance::Invariant => "invariant",
            Variance::Covariant => "covariant",
            Variance::Contravariant => "contravariant",
        }
    }
}

/// One ancestor a class or module names directly: a class, module or
/// interface applied to its arguments, or a class's singleton.
#[derive(Clone, Debug)]
pub struct DirectAncestor {
    pub name: Name,
    pub args: Vec<TypeId>,
    pub singleton: bool,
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

enum Ivar {
    Default,
    None,
    Named(Name),
}

enum Member {
    Visibility(Acc),
    Def {
        kind: MethodKind,
        name: Name,
        visibility: Option<Acc>,
        overloading: bool,
        overloads: Vec<TypeId>,
        annotations: Rc<[Name]>,
        overload_annotations: Vec<Rc<[Name]>>,
        locations: Rc<TypeLocations>,
    },
    Attr {
        annotations: Rc<[Name]>,
        reader: bool,
        writer: bool,
        instance: bool,
        name: Name,
        ivar: Ivar,
        visibility: Option<Acc>,
        ty: TypeId,
        locations: Rc<TypeLocations>,
    },
    Alias {
        instance: bool,
        new_name: Name,
        old_name: Name,
        annotations: Rc<[Name]>,
    },
    InstanceVariable(Name, TypeId),
    ClassInstanceVariable(Name, TypeId),
    ClassVariable(Name, TypeId),
}

#[derive(Clone, Copy, PartialEq)]
enum MixinOp {
    Include,
    Prepend,
    Extend,
}

struct Mixin {
    op: MixinOp,
    target: Name,
    args: Vec<TypeId>,
}

struct DeclEntry {
    params: Vec<Symbol>,
    /// How many members the declaration writes, nested declarations aside
    /// (`decl.each_member.count`).
    member_count: usize,
    super_class: Option<(Name, Vec<TypeId>)>,
    self_types: Vec<(Name, Vec<TypeId>)>,
    mixins: Vec<Mixin>,
    members: Vec<Rc<Member>>,
}

struct ClassEntry {
    is_class: bool,
    params: Vec<Param>,
    param_nodes: Vec<TypeId>,
    decls: Vec<DeclEntry>,
    self_types: Vec<(Name, Vec<TypeId>)>,
}

struct AliasEntry {
    params: Vec<Param>,
    body: TypeId,
    annotations: Vec<String>,
}

struct InterfaceEntry {
    params: Vec<Param>,
    includes: Vec<(Name, Vec<TypeId>)>,
    members: Vec<Rc<Member>>,
    annotations: Vec<String>,
}

/// The class, module and interface entries of an environment, as RBS's
/// `Environment` keeps them, read from resolved signatures.
pub struct Entries {
    classes: HashMap<Name, ClassEntry>,
    /// Each class's and module's declarations' annotations, in order.
    class_annotations: HashMap<Name, Vec<String>>,
    /// `Environment#constant_decls`, in declaration order: each constant's
    /// type and annotations.
    pub constant_order: Vec<Name>,
    constants: HashMap<Name, (TypeId, Vec<String>)>,
    /// `Environment#global_decls`: each global's type and annotations.
    globals: HashMap<String, (TypeId, Vec<String>)>,
    /// `Environment#class_alias_decls`, in declaration order, with each
    /// alias's annotations.
    pub alias_order: Vec<Name>,
    alias_annotations: HashMap<Name, Vec<String>>,
    interfaces: HashMap<Name, InterfaceEntry>,
    aliases: HashMap<Name, Name>,
    type_aliases: HashMap<Name, AliasEntry>,
    pub class_order: Vec<Name>,
    pub interface_order: Vec<Name>,
    interface_types: HashSet<String>,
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

fn acc(visibility: Visibility) -> Option<Acc> {
    match visibility {
        Visibility::Public => Some(Acc::Public),
        Visibility::Private => Some(Acc::Private),
        Visibility::Unspecified => None,
    }
}

/// A `TypeParam` node's name and default, from its atom (`name|variance|unchecked|bounds`).
fn param_of(types: &mut Types, node: TypeId) -> Param {
    let n = types.node(node);
    let atom = types.text(n.atom).to_string();
    let last_kid = n.kids.last().copied();
    let parts: Vec<&str> = atom.split('|').collect();
    let name = parts.first().copied().unwrap_or("");
    let variance = match parts.get(1).copied() {
        Some("covariant") => Variance::Covariant,
        Some("contravariant") => Variance::Contravariant,
        _ => Variance::Invariant,
    };
    let unchecked = parts.get(2).copied() == Some("1");
    let bounds: Vec<bool> = parts
        .get(3)
        .copied()
        .unwrap_or("000")
        .chars()
        .map(|c| c == '1')
        .collect();
    let default = if bounds.get(2).copied().unwrap_or(false) {
        last_kid
    } else {
        None
    };
    let upper = if bounds.first().copied().unwrap_or(false) {
        n.kids.first().copied()
    } else {
        None
    };
    Param {
        name: types.symbol(name),
        default,
        upper,
        variance,
        unchecked,
    }
}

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

impl Entries {
    pub fn build(signatures: &[Signature], types: &mut Types) -> Entries {
        let mut names = Interner(HashMap::default());
        let kinds = Kinds::new(types);
        let mut entries = Entries {
            classes: HashMap::default(),
            class_annotations: HashMap::default(),
            constant_order: Vec::new(),
            constants: HashMap::default(),
            globals: HashMap::default(),
            alias_order: Vec::new(),
            alias_annotations: HashMap::default(),
            interfaces: HashMap::default(),
            aliases: HashMap::default(),
            type_aliases: HashMap::default(),
            class_order: Vec::new(),
            interface_order: Vec::new(),
            interface_types: crate::interface_types::typing_values(signatures, types),
            object: names.get("::Object"),
            basic_object: names.get("::BasicObject"),
            class: names.get("::Class"),
            module: names.get("::Module"),
            new_name: names.get("new"),
            initialize_name: names.get("initialize"),
            kinds,
        };
        let mut raw_aliases: HashMap<Name, Name> = HashMap::default();
        let mut primary: HashMap<Name, Vec<TypeId>> = HashMap::default();
        for signature in signatures {
            for decl in &signature.decls {
                entries.insert(
                    decl,
                    &Namespace::root(),
                    types,
                    &mut names,
                    &mut raw_aliases,
                    &mut primary,
                );
            }
        }
        for name in entries.class_order.clone() {
            let nodes = primary.remove(&name).unwrap_or_default();
            let params: Vec<Param> = nodes.iter().map(|&node| param_of(types, node)).collect();
            let entry = entries.classes.get_mut(&name).unwrap();
            entry.params = params;
            entry.param_nodes = nodes;
        }
        for name in entries.class_order.clone() {
            let entry = &entries.classes[&name];
            if entry.is_class {
                continue;
            }
            let mut self_types = Vec::new();
            for decl in &entry.decls {
                let align = entries.align_params(entry, decl, types);
                for (target, args) in &decl.self_types {
                    let args = match &align {
                        Some(subst) => args
                            .iter()
                            .map(|&arg| subst.sub(arg, &entries.kinds, types))
                            .collect(),
                        None => args.clone(),
                    };
                    self_types.push((target.clone(), args));
                }
            }
            entries.classes.get_mut(&name).unwrap().self_types = self_types;
        }
        for (alias, target) in &raw_aliases {
            let mut current = target.clone();
            let mut seen = HashSet::default();
            while let Some(next) = raw_aliases.get(&current) {
                if !seen.insert(current.clone()) {
                    break;
                }
                current = next.clone();
            }
            entries.aliases.insert(alias.clone(), current);
        }
        entries
    }

    fn member_of(member: &AstMember, types: &Types, names: &mut Interner) -> Option<Member> {
        Some(match member {
            AstMember::Public => Member::Visibility(Acc::Public),
            AstMember::Private => Member::Visibility(Acc::Private),
            AstMember::Def {
                kind,
                name,
                visibility,
                overloading,
                overloads,
                annotations,
                overload_annotations,
                locations,
            } => Member::Def {
                kind: *kind,
                name: names.get(types.text(*name)),
                visibility: acc(*visibility),
                overloading: *overloading,
                overloads: overloads.clone(),
                locations: locations.clone(),
                annotations: annotations.iter().map(|a| names.get(a)).collect(),
                overload_annotations: overload_annotations
                    .iter()
                    .map(|list| list.iter().map(|a| names.get(a)).collect())
                    .collect(),
            },
            AstMember::Attr {
                which,
                singleton,
                name,
                ivar,
                visibility,
                ty,
                annotations,
                locations,
            } => Member::Attr {
                locations: locations.clone(),
                annotations: annotations.iter().map(|a| names.get(a)).collect(),
                reader: !matches!(which, crate::ast::AttrWhich::Writer),
                writer: !matches!(which, crate::ast::AttrWhich::Reader),
                instance: !singleton,
                name: names.get(types.text(*name)),
                ivar: match ivar {
                    AstIvar::Default => Ivar::Default,
                    AstIvar::None => Ivar::None,
                    AstIvar::Named(name) => Ivar::Named(names.get(name)),
                },
                visibility: acc(*visibility),
                ty: *ty,
            },
            AstMember::Alias {
                singleton,
                new_name,
                old_name,
                annotations,
            } => Member::Alias {
                annotations: annotations.iter().map(|a| names.get(a)).collect(),
                instance: !singleton,
                new_name: names.get(types.text(*new_name)),
                old_name: names.get(types.text(*old_name)),
            },
            AstMember::InstanceVariable { name, ty } => {
                Member::InstanceVariable(names.get(types.text(*name)), *ty)
            }
            AstMember::ClassInstanceVariable { name, ty } => {
                Member::ClassInstanceVariable(names.get(types.text(*name)), *ty)
            }
            AstMember::ClassVariable { name, ty } => {
                Member::ClassVariable(names.get(types.text(*name)), *ty)
            }
            _ => return None,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn insert(
        &mut self,
        decl: &Decl,
        namespace: &Namespace,
        types: &mut Types,
        names: &mut Interner,
        raw_aliases: &mut HashMap<Name, Name>,
        primary: &mut HashMap<Name, Vec<TypeId>>,
    ) {
        match decl {
            Decl::Class {
                name,
                params,
                members,
                annotations,
                ..
            }
            | Decl::Module {
                name,
                params,
                members,
                annotations,
                ..
            } => {
                let full = name.with_prefix(namespace);
                let key = names.get(&full.render(types));
                self.class_annotations
                    .entry(key.clone())
                    .or_default()
                    .extend(annotations.iter().cloned());
                let is_class = matches!(decl, Decl::Class { .. });
                let mut entry_decl = DeclEntry {
                    params: params.iter().map(|&p| param_of(types, p).name).collect(),
                    member_count: members
                        .iter()
                        .filter(|m| !matches!(m, AstMember::Decl(_)))
                        .count(),
                    super_class: None,
                    self_types: Vec::new(),
                    mixins: Vec::new(),
                    members: Vec::new(),
                };
                match decl {
                    Decl::Class {
                        super_class: Some(s),
                        ..
                    } => {
                        entry_decl.super_class =
                            Some((names.get(&s.name.render(types)), s.args.clone()));
                    }
                    Decl::Module { self_types, .. } => {
                        entry_decl.self_types = self_types
                            .iter()
                            .map(|s| (names.get(&s.name.render(types)), s.args.clone()))
                            .collect();
                    }
                    _ => {}
                }
                for member in members {
                    match member {
                        AstMember::Include(m) | AstMember::Prepend(m) | AstMember::Extend(m) => {
                            let op = match member {
                                AstMember::Include(_) => MixinOp::Include,
                                AstMember::Prepend(_) => MixinOp::Prepend,
                                _ => MixinOp::Extend,
                            };
                            entry_decl.mixins.push(Mixin {
                                op,
                                target: names.get(&m.name.render(types)),
                                args: m.args.clone(),
                            });
                        }
                        other => {
                            if let Some(converted) = Self::member_of(other, types, names) {
                                entry_decl.members.push(Rc::new(converted));
                            }
                        }
                    }
                }
                let is_primary = match self.classes.get(&key) {
                    None => true,
                    Some(entry) => {
                        entry.is_class
                            && entry_decl.super_class.is_some()
                            && entry.decls.iter().all(|d| d.super_class.is_none())
                    }
                };
                if is_primary {
                    primary.insert(key.clone(), params.clone());
                }
                if !self.classes.contains_key(&key) {
                    self.class_order.push(key.clone());
                    self.classes.insert(
                        key.clone(),
                        ClassEntry {
                            is_class,
                            params: Vec::new(),
                            param_nodes: Vec::new(),
                            decls: Vec::new(),
                            self_types: Vec::new(),
                        },
                    );
                }
                self.classes.get_mut(&key).unwrap().decls.push(entry_decl);
                let inner = full.to_namespace();
                for member in members {
                    if let AstMember::Decl(nested) = member {
                        self.insert(nested, &inner, types, names, raw_aliases, primary);
                    }
                }
            }
            Decl::Interface {
                name,
                params,
                members,
                annotations,
            } => {
                let key = names.get(&name.with_prefix(namespace).render(types));
                let params: Vec<Param> = params.iter().map(|&p| param_of(types, p)).collect();
                let mut includes = Vec::new();
                let mut interface_members = Vec::new();
                for member in members {
                    match member {
                        AstMember::Include(m) => {
                            includes.push((names.get(&m.name.render(types)), m.args.clone()))
                        }
                        other => {
                            if let Some(converted) = Self::member_of(other, types, names) {
                                interface_members.push(Rc::new(converted));
                            }
                        }
                    }
                }
                self.interface_order.push(key.clone());
                self.interfaces.insert(
                    key,
                    InterfaceEntry {
                        params,
                        includes,
                        members: interface_members,
                        annotations: annotations.clone(),
                    },
                );
            }
            Decl::TypeAlias {
                name,
                params,
                ty,
                annotations,
            } => {
                let key = names.get(&name.with_prefix(namespace).render(types));
                let params: Vec<Param> = params.iter().map(|&p| param_of(types, p)).collect();
                self.type_aliases.insert(
                    key,
                    AliasEntry {
                        params,
                        body: *ty,
                        annotations: annotations.clone(),
                    },
                );
            }
            Decl::ClassAlias {
                new_name,
                old_name,
                annotations,
            }
            | Decl::ModuleAlias {
                new_name,
                old_name,
                annotations,
            } => {
                let alias = names.get(&new_name.with_prefix(namespace).render(types));
                if !self.alias_annotations.contains_key(&alias) {
                    self.alias_order.push(alias.clone());
                }
                self.alias_annotations
                    .insert(alias.clone(), annotations.clone());
                raw_aliases.insert(alias, names.get(&old_name.render(types)));
            }
            Decl::Constant {
                name,
                ty,
                annotations,
            } => {
                let key = names.get(&name.with_prefix(namespace).render(types));
                if !self.constants.contains_key(&key) {
                    self.constant_order.push(key.clone());
                    self.constants.insert(key, (*ty, annotations.clone()));
                }
            }
            Decl::Global {
                name,
                ty,
                annotations,
            } => {
                self.globals
                    .entry(types.text(*name).to_string())
                    .or_insert_with(|| (*ty, annotations.clone()));
            }
        }
    }

    fn has_type_name(&self, name: &str) -> bool {
        self.classes.contains_key(name)
            || self.interfaces.contains_key(name)
            || self.type_aliases.contains_key(name)
    }

    /// `TypeNameResolver#resolve(type_name, context:)`: `name` as written
    /// (`Foo::Bar`, `::Foo`, `_Each`, `alias`), resolved from inside
    /// `context`, the enclosing class and module names, outermost first.
    pub fn resolve_type_name(&self, name: &str, context: &[Name]) -> Option<Name> {
        let absolute = name.starts_with("::");
        if absolute && self.has_type_name(name) {
            return Some(Rc::from(name));
        }
        let segments: Vec<&str> = name.trim_start_matches("::").split("::").collect();
        let (last, namespace) = segments.split_last()?;
        let class_name = last.chars().next().is_some_and(|c| c.is_ascii_uppercase());
        if class_name {
            return self.resolve_namespace(&segments, absolute, context);
        }
        if namespace.is_empty() {
            for inner in context.iter().rev() {
                let candidate = format!("{inner}::{last}");
                if self.has_type_name(&candidate) {
                    return Some(Rc::from(candidate.as_str()));
                }
            }
            let root = format!("::{last}");
            return self.has_type_name(&root).then(|| Rc::from(root.as_str()));
        }
        let namespace = self.resolve_namespace(namespace, absolute, context)?;
        let candidate = format!("{namespace}::{last}");
        self.has_type_name(&candidate)
            .then(|| Rc::from(candidate.as_str()))
    }

    /// `resolve_namespace0`: a class path, aliases followed.
    fn resolve_namespace(
        &self,
        segments: &[&str],
        absolute: bool,
        context: &[Name],
    ) -> Option<Name> {
        let (head, tail) = segments.split_first()?;
        let found = |name: &str| self.has_type_name(name) || self.aliases.contains_key(name);
        let mut current: String = if absolute {
            let root = format!("::{head}");
            found(&root).then_some(root)?
        } else {
            let mut hit = None;
            for inner in context.iter().rev() {
                let candidate = format!("{inner}::{head}");
                if found(&candidate) {
                    hit = Some(candidate);
                    break;
                }
            }
            match hit {
                Some(hit) => hit,
                None => {
                    let root = format!("::{head}");
                    found(&root).then_some(root)?
                }
            }
        };
        if let Some(target) = self.aliases.get(current.as_str()) {
            current = target.to_string();
        }
        for segment in tail {
            let candidate = format!("{current}::{segment}");
            if self.has_type_name(&candidate) {
                current = candidate;
            } else {
                let target = self.aliases.get(candidate.as_str())?;
                current = target.to_string();
            }
        }
        Some(Rc::from(current.as_str()))
    }

    fn normalize(&self, name: &Name) -> Name {
        self.aliases
            .get(name)
            .cloned()
            .unwrap_or_else(|| name.clone())
    }

    fn variables(&self, params: &[Param], types: &mut Types) -> Vec<TypeId> {
        let empty = types.symbol("");
        let _ = empty;
        params
            .iter()
            .map(|p| types.intern(self.kinds.variable, p.name, &[]))
            .collect()
    }

    fn align_params(
        &self,
        entry: &ClassEntry,
        decl: &DeclEntry,
        types: &mut Types,
    ) -> Option<Subst> {
        if decl.params.len() == entry.params.len()
            && decl
                .params
                .iter()
                .zip(&entry.params)
                .all(|(a, b)| *a == b.name)
        {
            return None;
        }
        let variables = self.variables(&entry.params, types);
        Some(Subst::build(&decl.params, &variables))
    }

    fn application(&self, params: &[Param], args: &[TypeId], types: &mut Types) -> Option<Subst> {
        if params.is_empty() {
            return None;
        }
        let required: Vec<&Param> = params.iter().filter(|p| p.default.is_none()).collect();
        let optional: Vec<&Param> = params.iter().filter(|p| p.default.is_some()).collect();
        let mut param_subst = Subst::default();
        let mut app_subst = Subst::default();
        for (index, param) in required.iter().enumerate() {
            let arg = args.get(index).copied().unwrap_or(self.kinds.any);
            param_subst.add(param.name, arg);
            app_subst.add(param.name, arg);
        }
        for param in &optional {
            param_subst.add(param.name, self.kinds.any);
        }
        for (index, param) in optional.iter().enumerate() {
            match args.get(required.len() + index) {
                Some(&arg) => app_subst.add(param.name, arg),
                None => {
                    let default = param_subst.sub(param.default.unwrap(), &self.kinds, types);
                    app_subst.add(param.name, default);
                }
            }
        }
        Some(app_subst)
    }

    fn normalize_args(
        &self,
        params: &[Param],
        args: Vec<TypeId>,
        types: &mut Types,
    ) -> Vec<TypeId> {
        let Some(app) = self.application(params, &args, types) else {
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
                Some(&arg) => arg,
                None => match param.default {
                    Some(default) => app.sub(default, &self.kinds, types),
                    None => self.kinds.any,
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

    fn tapp_subst(&self, name: &Name, args: &[TypeId], types: &mut Types) -> Subst {
        let params: Vec<Param> = self.params_of(name).to_vec();
        self.application(&params, args, types).unwrap_or_default()
    }

    /// `Environment#normalize_type_name?`, with the parameters the name
    /// declares: `None` where no class, interface or type alias has that name.
    fn type_params_of(&self, name: &str) -> Option<&[Param]> {
        let absolute;
        let name = if name.starts_with("::") {
            name
        } else {
            absolute = format!("::{name}");
            absolute.as_str()
        };
        let (namespace, last) = match name.rfind("::") {
            Some(index) => (&name[..index], &name[index + 2..]),
            None => ("", name),
        };
        if !(last.starts_with('_') || last.starts_with(|c: char| c.is_ascii_lowercase())) {
            let normalized = self.aliases.get(name).map_or(name, |n| &**n);
            return self.classes.get(normalized).map(|entry| &entry.params[..]);
        }
        let parent: String = if namespace.is_empty() {
            String::new()
        } else {
            self.aliases
                .get(namespace)
                .map_or(namespace.to_string(), |n| n.to_string())
        };
        if !parent.is_empty() && !self.classes.contains_key(parent.as_str()) {
            return None;
        }
        let full = format!("{parent}::{last}");
        if last.starts_with('_') {
            self.interfaces
                .get(full.as_str())
                .map(|entry| &entry.params[..])
        } else {
            self.type_aliases
                .get(full.as_str())
                .map(|entry| &entry.params[..])
        }
    }

    /// `Environment#normalize_module_name?`: the class or module `name`
    /// absolute and through its alias, where one is declared.
    pub fn normalize_module_name(&self, name: &str) -> Option<String> {
        let absolute = if name.starts_with("::") {
            name.to_string()
        } else {
            format!("::{name}")
        };
        let normalized = self
            .aliases
            .get(absolute.as_str())
            .map_or(absolute.as_str(), |n| &**n);
        self.classes
            .contains_key(normalized)
            .then(|| normalized.to_string())
    }

    /// `Environment#normalize_type_name`: `name` with its path normalized, or
    /// `name` itself where that names nothing.
    fn normalize_type_name(&self, name: &str) -> String {
        let (namespace, last) = match name.rfind("::") {
            Some(index) => (Some(&name[..index]), &name[index + 2..]),
            None => (None, name),
        };
        if !(last.starts_with('_') || last.starts_with(|c: char| c.is_ascii_lowercase())) {
            return self
                .normalize_module_name(name)
                .unwrap_or_else(|| name.to_string());
        }
        let candidate = match namespace {
            Some("") | None => name.to_string(),
            Some(namespace) => match self.normalize_module_name(namespace) {
                Some(parent) => format!("{parent}::{last}"),
                None => return name.to_string(),
            },
        };
        let known = if last.starts_with('_') {
            self.interfaces.contains_key(candidate.as_str())
        } else {
            self.type_aliases.contains_key(candidate.as_str())
        };
        if known {
            candidate
        } else {
            name.to_string()
        }
    }

    /// `Environment#normalize_type_name?`: `name` absolute, with its path
    /// through class aliases, where it names a type.
    pub fn normalized_type_name(&self, name: &str) -> Option<String> {
        let absolute = if name.starts_with("::") {
            name.to_string()
        } else {
            format!("::{name}")
        };
        let normalized = self.normalize_type_name(&absolute);
        self.is_type_name(&normalized).then_some(normalized)
    }

    /// The type parameters `Factory#normalize_args` reads for a name: the
    /// class's (through a class alias), or the interface's or type alias's
    /// as written.
    pub fn declared_params(&self, name: &str) -> Option<&[Param]> {
        match name
            .rsplit("::")
            .next()
            .and_then(|last| last.chars().next())
        {
            Some('_') => self.interfaces.get(name).map(|entry| &entry.params[..]),
            Some(c) if c.is_ascii_lowercase() => {
                self.type_aliases.get(name).map(|entry| &entry.params[..])
            }
            _ => self
                .normalize_module_name(name)
                .and_then(|name| self.classes.get(name.as_str()))
                .map(|entry| &entry.params[..]),
        }
    }

    /// `RBS::AST::TypeParam.normalize_args`.
    pub fn normalize_args_of(
        &self,
        params: &[Param],
        args: Vec<TypeId>,
        types: &mut Types,
    ) -> Vec<TypeId> {
        self.normalize_args(params, args, types)
    }

    pub fn type_alias_names(&self) -> Vec<&Name> {
        self.type_aliases.keys().collect()
    }

    /// The parameter names a type alias declares, as written.
    pub fn type_alias_params(&self, name: &str) -> Option<Vec<Symbol>> {
        self.type_aliases
            .get(name)
            .map(|entry| entry.params.iter().map(|p| p.name).collect())
    }

    /// `DefinitionBuilder#expand_alias2`.
    pub fn expand_alias(&self, name: &str, args: &[TypeId], types: &mut Types) -> Res<TypeId> {
        let normalized = self.normalize_type_name(name);
        let entry = self
            .type_aliases
            .get(normalized.as_str())
            .ok_or_else(|| format!("Unknown alias name: {name}"))?;
        let mut namespace = normalized.rsplit_once("::").map_or("", |(ns, _)| ns);
        while !namespace.is_empty() {
            if !self.classes.contains_key(namespace) && !self.aliases.contains_key(namespace) {
                return Err(format!("NoTypeFoundError: {namespace}"));
            }
            namespace = namespace.rsplit_once("::").map_or("", |(ns, _)| ns);
        }
        if entry.params.len() != args.len() {
            return Err(format!("Invalid type application: type = {name}"));
        }
        if args.is_empty() {
            return Ok(entry.body);
        }
        let names: Vec<Symbol> = entry.params.iter().map(|p| p.name).collect();
        Ok(Subst::build(&names, args).sub(entry.body, &self.kinds, types))
    }

    pub fn contains_class(&self, name: &str) -> bool {
        self.classes.contains_key(name)
    }

    /// The names of the type parameters a class or module declares, as
    /// `module_class_entry(name).type_params` answers them: none for an
    /// alias or a name the environment does not declare.
    pub fn class_type_param_names(&self, name: &str) -> Vec<Symbol> {
        self.classes
            .get(name)
            .map(|entry| entry.params.iter().map(|param| param.name).collect())
            .unwrap_or_default()
    }

    /// Each class, in declaration order, with the superclass each of its
    /// declarations names (`None` for one naming none).
    pub fn class_supers(&self) -> Vec<(Name, Vec<Option<Name>>)> {
        self.class_order
            .iter()
            .filter(|name| self.classes[*name].is_class)
            .map(|name| {
                let supers = self.classes[name]
                    .decls
                    .iter()
                    .map(|d| d.super_class.as_ref().map(|(n, _)| n.clone()))
                    .collect();
                (name.clone(), supers)
            })
            .collect()
    }

    /// The classes and modules, in declaration order.
    pub fn class_names(&self) -> &[Name] {
        &self.class_order
    }

    pub fn is_class(&self, name: &str) -> bool {
        self.classes.get(name).is_some_and(|entry| entry.is_class)
    }

    /// `Constants.superclass_of`: the superclass a class's primary
    /// declaration names, `::Object` where it names none.
    pub fn superclass_of(&self, name: &str) -> Option<Name> {
        let entry = self.classes.get(name).filter(|entry| entry.is_class)?;
        Some(match &Builder::primary_decl(entry).super_class {
            Some((super_name, _)) => self.normalize(super_name),
            None => self.object.clone(),
        })
    }

    /// The class or module an alias names, followed to the end.
    pub fn alias_target(&self, name: &str) -> Option<&Name> {
        self.aliases.get(name)
    }

    pub fn constant(&self, name: &str) -> Option<&(TypeId, Vec<String>)> {
        self.constants.get(name)
    }

    /// `Environment#global_decls[name]`: the global's type and annotations.
    pub fn global(&self, name: &str) -> Option<&(TypeId, Vec<String>)> {
        self.globals.get(name)
    }

    /// The annotations of `Environment#constant_entry(name)`'s declarations:
    /// a class's or module's, a constant's or an alias's.
    pub fn constant_annotations(&self, name: &str) -> Option<&[String]> {
        if let Some(annotations) = self.class_annotations.get(name) {
            return Some(annotations);
        }
        if let Some((_, annotations)) = self.constants.get(name) {
            return Some(annotations);
        }
        self.alias_annotations.get(name).map(|a| &a[..])
    }

    /// The annotations `AnnotationsHelper.deprecated_type_name?` reads.
    pub fn type_annotations(&self, name: &str) -> Option<&[String]> {
        let interface = self.interfaces.get(name).map(|entry| &entry.annotations);
        let alias = self.type_aliases.get(name).map(|entry| &entry.annotations);
        self.class_annotations
            .get(name)
            .or_else(|| self.alias_annotations.get(name))
            .or(interface)
            .or(alias)
            .map(|annotations| &annotations[..])
    }

    /// The entry `name` names, through a class or module alias.
    fn class_entry(&self, name: &str) -> Option<&ClassEntry> {
        let target = self.aliases.get(name).map_or(name, |target| &**target);
        self.classes.get(target)
    }

    /// `Environment#type_name?`: a class, a module, an alias of one, an
    /// interface or a type alias.
    pub fn is_type_name(&self, name: &str) -> bool {
        self.class_entry(name).is_some()
            || self.interfaces.contains_key(name)
            || self.type_aliases.contains_key(name)
    }

    /// The type parameters of the class (through a class alias), interface
    /// or type alias `name`.
    pub fn type_params(&self, name: &str) -> Option<&[Param]> {
        if let Some(entry) = self.class_entry(name) {
            return Some(&entry.params);
        }
        if let Some(entry) = self.interfaces.get(name) {
            return Some(&entry.params);
        }
        self.type_aliases.get(name).map(|entry| &entry.params[..])
    }

    /// `env.class_decls.key?(name)`: a class or a module, not an alias.
    pub fn declares_class(&self, name: &str) -> bool {
        self.classes.contains_key(name)
    }

    /// `Environment#module_name?`: a class, a module, or an alias of one.
    pub fn is_module_name(&self, name: &str) -> bool {
        self.class_entry(name).is_some()
    }

    /// `Factory#module_self_types` of a module: each `module M : Bar`
    /// self type, as written.
    pub fn module_self_types(&self, name: &str) -> Vec<(Name, Vec<TypeId>)> {
        self.class_entry(name)
            .map(|entry| entry.self_types.clone())
            .unwrap_or_default()
    }

    /// How many of the declarations of `name` write a member.
    pub fn member_decl_count(&self, name: &str) -> usize {
        self.class_entry(name)
            .map(|entry| entry.decls.iter().filter(|d| d.member_count > 0).count())
            .unwrap_or(0)
    }

    /// `Environment#module_entry`: a module, or an alias of one.
    pub fn is_module(&self, name: &str) -> bool {
        let target = self.aliases.get(name).map_or(name, |target| &**target);
        self.classes
            .get(target)
            .is_some_and(|entry| !entry.is_class)
    }
}

// -------------------------------------------------------------- ancestors ----

#[derive(Clone)]
enum Ancestor {
    Instance(Name, Vec<TypeId>),
    Singleton(Name),
}

#[derive(Default)]
struct OneAncestors {
    super_class: Option<Ancestor>,
    self_types: Vec<(Name, Vec<TypeId>)>,
    included_modules: Vec<(Name, Vec<TypeId>)>,
    included_interfaces: Vec<(Name, Vec<TypeId>)>,
    prepended_modules: Vec<(Name, Vec<TypeId>)>,
    extended_modules: Vec<(Name, Vec<TypeId>)>,
    extended_interfaces: Vec<(Name, Vec<TypeId>)>,
}

/// `Definition::Ancestor::Instance#source`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AncestorSource {
    /// `nil`: the class or module itself.
    Itself,
    /// `:super`.
    Super,
    Include,
    Prepend,
}

struct Ancestors {
    params: Vec<Symbol>,
    ancestors: Vec<Ancestor>,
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
        let Member::Def {
            name, overloading, ..
        } = &*member
        else {
            unreachable!()
        };
        let (name, overloading) = (name.clone(), *overloading);
        let defn = self.entry(&name);
        if overloading {
            defn.overloads.push(member);
        } else {
            defn.accessibilities.push(accessibility);
            defn.originals.push(member);
        }
    }

    fn attribute(&mut self, member: Rc<Member>, accessibility: Acc, setter: Name) {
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
            let defn = self.entry(&setter);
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
            return Err(format!("DuplicatedMethodDefinitionError {name}"));
        }
        Ok(self)
    }

    /// The definitions with each alias after the method it names (`TSort`).
    fn sorted(&self) -> Res<Vec<&MDef>> {
        fn visit<'a>(
            methods: &'a Methods,
            name: &'a Name,
            state: &mut HashMap<&'a str, u8>,
            out: &mut Vec<&'a MDef>,
        ) -> Res<()> {
            match state.get(&**name) {
                Some(2) => return Ok(()),
                Some(1) => return Err(format!("RecursiveAliasDefinitionError {name}")),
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
        let mut out = Vec::with_capacity(self.order.len());
        let mut state = HashMap::default();
        for name in &self.order {
            visit(self, name, &mut state, &mut out)?;
        }
        Ok(out)
    }
}

// ------------------------------------------------------------ definitions ----

pub struct TypeDef {
    ty: TypeId,
    identity: u64,
    defined_in: Name,
    implemented_in: Option<Name>,
    member: Rc<Member>,
    /// Which of the member's overloads this is.
    overload: usize,
    member_annotations: Rc<[Name]>,
    overload_annotations: Rc<[Name]>,
}

/// What a method's type is written as: a `def` of some kind, or an attribute.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MemberKind {
    Def(MethodKind),
    Attr,
}

thread_local! {
    static FRESH_IDENTITY: std::cell::Cell<u64> = const { std::cell::Cell::new(1 << 62) };
}

/// A method type built anew, as an `RBS::MethodType` object is.
fn fresh_identity() -> u64 {
    FRESH_IDENTITY.with(|next| {
        let identity = next.get();
        next.set(identity + 1);
        identity
    })
}

/// The method type a member's overload is written as.
fn member_identity(member: &Rc<Member>, index: usize) -> u64 {
    (Rc::as_ptr(member) as *const () as u64)
        .wrapping_mul(64)
        .wrapping_add(index as u64)
}

/// Whether `MethodType#sub(subst)` returns the method type itself: the
/// substitution is empty once the method's own type parameters are left out.
fn keeps_identity(subst: &Subst, ty: TypeId, types: &Types) -> bool {
    subst.without(&bound_names(types, ty)).is_empty()
}

impl TypeDef {
    pub fn ty(&self) -> TypeId {
        self.ty
    }

    /// The buffer and the position `RBS::MethodType#location` gives this
    /// type: where the overload's type is written, or the attribute.
    pub fn type_location(&self) -> Option<(Rc<str>, (u32, u32))> {
        let locations = match &*self.member {
            Member::Def { locations, .. } | Member::Attr { locations, .. } => locations,
            _ => return None,
        };
        let start = *locations.starts.get(self.overload)?;
        Some((locations.buffer.clone()?, start))
    }

    /// Which `RBS::MethodType` object Ruby holds for this type: copies and
    /// substitutions that leave it alone share it.
    pub fn identity(&self) -> u64 {
        self.identity
    }

    pub fn defined_in(&self) -> &Name {
        &self.defined_in
    }

    pub fn implemented_in(&self) -> Option<&Name> {
        self.implemented_in.as_ref()
    }

    /// Which member this is, by identity.
    pub fn member_id(&self) -> usize {
        Rc::as_ptr(&self.member) as *const () as usize
    }

    pub fn member_kind(&self) -> MemberKind {
        match &*self.member {
            Member::Def { kind, .. } => MemberKind::Def(*kind),
            _ => MemberKind::Attr,
        }
    }

    /// The member's own name, and whether it is declared on the singleton
    /// (`def self.x`, `attr_reader self.x`).
    pub fn member_signature(&self) -> (Option<&Name>, bool) {
        match &*self.member {
            Member::Def { kind, name, .. } => (Some(name), *kind == MethodKind::Singleton),
            Member::Attr { name, instance, .. } => (Some(name), !*instance),
            _ => (None, false),
        }
    }

    /// The instance variable an `attr_*` member reads or writes: `None` for
    /// any other member, `Some(None)` for an attribute with no ivar.
    pub fn attr_ivar(&self) -> Option<Option<Name>> {
        match &*self.member {
            Member::Attr { ivar, name, .. } => Some(match ivar {
                Ivar::Default => Some(Rc::from(format!("@{name}").as_str())),
                Ivar::None => None,
                Ivar::Named(ivar) => Some(ivar.clone()),
            }),
            _ => None,
        }
    }

    /// `TypeDef#each_annotation`: the method's, then the overload's.
    pub fn annotations(&self) -> impl Iterator<Item = &Name> {
        self.member_annotations
            .iter()
            .chain(self.overload_annotations.iter())
    }
}

pub struct Method {
    defs: Vec<TypeDef>,
    /// `Definition::Method#super_method`.
    super_method: Option<Rc<Method>>,
    accessibility: Acc,
    alias_of: Option<Rc<Method>>,
    alias_member: Option<Name>,
    /// `Definition::Method#annotations`.
    annotations: Rc<[Name]>,
}

impl Method {
    pub fn defs(&self) -> &[TypeDef] {
        &self.defs
    }

    pub fn super_method(&self) -> Option<&Rc<Method>> {
        self.super_method.as_ref()
    }

    pub fn is_private(&self) -> bool {
        self.accessibility == Acc::Private
    }

    pub fn is_public(&self) -> bool {
        self.accessibility == Acc::Public
    }

    /// `Method#defined_in`: the last def's.
    pub fn defined_in(&self) -> Option<&Name> {
        self.defs.last().map(|d| d.defined_in())
    }

    fn sub(&self, subst: &Subst, kinds: &Kinds, types: &mut Types) -> Method {
        Method {
            super_method: self
                .super_method
                .as_ref()
                .map(|m| Rc::new(m.sub(subst, kinds, types))),
            defs: self
                .defs
                .iter()
                .map(|d| TypeDef {
                    identity: if keeps_identity(subst, d.ty, types) {
                        d.identity
                    } else {
                        fresh_identity()
                    },
                    ty: subst.sub(d.ty, kinds, types),
                    defined_in: d.defined_in.clone(),
                    implemented_in: d.implemented_in.clone(),
                    member: d.member.clone(),
                    overload: d.overload,
                    member_annotations: d.member_annotations.clone(),
                    overload_annotations: d.overload_annotations.clone(),
                })
                .collect(),
            accessibility: self.accessibility,
            alias_of: self
                .alias_of
                .as_ref()
                .map(|m| Rc::new(m.sub(subst, kinds, types))),
            alias_member: self.alias_member.clone(),
            annotations: self.annotations.clone(),
        }
    }

    fn same(a: &Rc<Method>, b: &Rc<Method>) -> bool {
        Rc::ptr_eq(a, b)
            || (a.accessibility == b.accessibility
                && a.alias_member == b.alias_member
                && a.defs.len() == b.defs.len()
                && a.defs.iter().zip(&b.defs).all(|(x, y)| {
                    x.ty == y.ty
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
    ty: TypeId,
    declared_in: Name,
    /// `parent_variable.type`.
    parent: Option<TypeId>,
}

/// `DefinitionBuilder#insert_variable`.
fn insert_variable(
    variables: &mut indexmap::IndexMap<Name, Variable>,
    name: Name,
    ty: TypeId,
    type_name: &Name,
) {
    let parent = variables.get(&name).map(|variable| variable.ty);
    variables.insert(
        name,
        Variable {
            ty,
            declared_in: type_name.clone(),
            parent,
        },
    );
}

#[derive(Default)]
pub struct Definition {
    methods: HashMap<Name, Rc<Method>>,
    /// In the order the builder defines them, as Ruby's hashes keep it.
    ivars: indexmap::IndexMap<Name, Variable>,
    cvars: indexmap::IndexMap<Name, Variable>,
}

impl Definition {
    /// `definition.methods[name]`.
    pub fn method(&self, name: &str) -> Option<&Method> {
        self.methods.get(name).map(|method| &**method)
    }

    /// `method`, shared, to walk its `super_method`s.
    pub fn method_rc(&self, name: &str) -> Option<Rc<Method>> {
        self.methods.get(name).cloned()
    }

    fn sub(&self, subst: &Subst, kinds: &Kinds, types: &mut Types) -> Definition {
        if subst.is_empty() {
            return self.copy();
        }
        let var = |v: &Variable, types: &mut Types| Variable {
            ty: subst.sub(v.ty, kinds, types),
            declared_in: v.declared_in.clone(),
            parent: v.parent,
        };
        Definition {
            methods: self
                .methods
                .iter()
                .map(|(k, m)| (k.clone(), Rc::new(m.sub(subst, kinds, types))))
                .collect(),
            ivars: self
                .ivars
                .iter()
                .map(|(k, v)| (k.clone(), var(v, types)))
                .collect(),
            cvars: self
                .cvars
                .iter()
                .map(|(k, v)| (k.clone(), var(v, types)))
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

    pub fn method_count(&self) -> usize {
        self.methods.len()
    }

    /// Each method, by name.
    pub fn methods(&self) -> Vec<(&Name, &Method)> {
        let mut methods: Vec<(&Name, &Method)> = self
            .methods
            .iter()
            .map(|(name, method)| (name, &**method))
            .collect();
        methods.sort_by(|a, b| a.0.cmp(b.0));
        methods
    }

    /// Each method's name and the method types it is defined with, by name.
    pub fn method_types(&self) -> Vec<(&Name, Vec<TypeId>)> {
        let mut methods: Vec<(&Name, Vec<TypeId>)> = self
            .methods
            .iter()
            .map(|(name, method)| (name, method.defs.iter().map(|def| def.ty).collect()))
            .collect();
        methods.sort_by(|a, b| a.0.cmp(b.0));
        methods
    }

    /// The instance variables written over a parent's: each one's name, type,
    /// the module that declares it and its parent's type.
    pub fn overriding_variables(&self) -> Vec<(Name, TypeId, Name, TypeId)> {
        self.ivars
            .iter()
            .filter_map(|(name, var)| {
                Some((name.clone(), var.ty, var.declared_in.clone(), var.parent?))
            })
            .collect()
    }

    /// A class variable's type, and the module that declares it.
    pub fn class_variable(&self, name: &str) -> Option<(TypeId, &Name)> {
        self.cvars.get(name).map(|v| (v.ty, &v.declared_in))
    }

    /// Instance variables, then class variables, each in the order the
    /// builder defines them, with their types.
    pub fn variable_types(&self) -> Vec<(&'static str, &Name, TypeId)> {
        let mut variables = Vec::new();
        for (tag, vars) in [("IV", &self.ivars), ("CV", &self.cvars)] {
            variables.extend(vars.iter().map(|(name, var)| (tag, name, var.ty)));
        }
        variables
    }

    /// `Canon.definition` (`rust/scripts/canon.rb`).
    pub fn render(&self, types: &Types, out: &mut String) {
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
                types.canonical(def.ty, out);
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
                types.canonical(var.ty, out);
                out.push('@');
                out.push_str(&var.declared_in);
                out.push('\n');
            }
        }
    }
}

fn negate(variance: Variance) -> Variance {
    match variance {
        Variance::Invariant => Variance::Invariant,
        Variance::Covariant => Variance::Contravariant,
        Variance::Contravariant => Variance::Covariant,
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

pub struct Builder<'a> {
    env: &'a Entries,
    types: Types,
    names: Interner,
    fresh: usize,
    one_instance: HashMap<Name, Rc<OneAncestors>>,
    one_singleton: HashMap<Name, Rc<OneAncestors>>,
    one_interface: HashMap<Name, Rc<OneAncestors>>,
    instance_ancestors: HashMap<Name, Rc<Ancestors>>,
    instance_ancestor_sets: HashMap<Name, Option<Rc<HashSet<Name>>>>,
    ancestor_sources: HashMap<Name, Rc<Vec<(Name, AncestorSource)>>>,
    singleton_ancestors: HashMap<Name, Rc<Ancestors>>,
    interface_ancestors: HashMap<Name, Rc<Ancestors>>,
    instance_methods: HashMap<Name, Rc<Methods>>,
    singleton_methods: HashMap<Name, Rc<Methods>>,
    interface_methods: HashMap<Name, Rc<Methods>>,
    instance_cache: HashMap<Name, Rc<Definition>>,
    singleton0_cache: HashMap<Name, Rc<Definition>>,
    singleton_cache: HashMap<Name, Rc<Definition>>,
    interface_cache: HashMap<Name, Rc<Definition>>,
    top_level_interface_methods: Option<Rc<HashSet<String>>>,
    core_class_methods: Option<Rc<HashSet<String>>>,
}

impl<'a> Builder<'a> {
    pub fn new(env: &'a Entries, types: Types) -> Builder<'a> {
        Builder {
            env,
            types,
            names: Interner(HashMap::default()),
            fresh: 0,
            one_instance: HashMap::default(),
            one_singleton: HashMap::default(),
            one_interface: HashMap::default(),
            instance_ancestors: HashMap::default(),
            instance_ancestor_sets: HashMap::default(),
            ancestor_sources: HashMap::default(),
            singleton_ancestors: HashMap::default(),
            interface_ancestors: HashMap::default(),
            instance_methods: HashMap::default(),
            singleton_methods: HashMap::default(),
            interface_methods: HashMap::default(),
            instance_cache: HashMap::default(),
            singleton0_cache: HashMap::default(),
            singleton_cache: HashMap::default(),
            interface_cache: HashMap::default(),
            top_level_interface_methods: None,
            core_class_methods: None,
        }
    }

    pub fn types(&self) -> &Types {
        &self.types
    }

    pub fn types_mut(&mut self) -> &mut Types {
        &mut self.types
    }

    pub fn into_types(self) -> Types {
        self.types
    }

    pub fn env(&self) -> &'a Entries {
        self.env
    }

    /// `definition.type_params_decl` of a class or module: each parameter's
    /// name and upper bound.
    pub fn class_type_param_bounds(&mut self, name: &str) -> Vec<(String, Option<TypeId>)> {
        let Some(entry) = self.env.class_entry(name) else {
            return Vec::new();
        };
        entry
            .param_nodes
            .iter()
            .map(|&node| {
                let n = self.types.node(node);
                let atom = self.types.text(n.atom).to_string();
                let kids = n.kids.clone();
                let parts: Vec<&str> = atom.split('|').collect();
                let name = parts.first().copied().unwrap_or("").to_string();
                let upper = parts
                    .get(3)
                    .is_some_and(|bounds| bounds.starts_with('1'))
                    .then(|| kids.first().copied())
                    .flatten();
                (name, upper)
            })
            .collect()
    }

    fn sub(&mut self, subst: &Subst, ty: TypeId) -> TypeId {
        subst.sub(ty, &self.env.kinds, &mut self.types)
    }

    fn plus(&self, a: &Subst, b: &Subst) -> Subst {
        a.plus(b, &self.env.kinds, &self.types)
    }

    // ---- ancestors

    fn mixins(&mut self, entry: &ClassEntry, one: &mut OneAncestors, instance_side: bool) {
        let env = self.env;
        for decl in &entry.decls {
            let align = env.align_params(entry, decl, &mut self.types);
            for mixin in &decl.mixins {
                let aligned: Vec<TypeId> = match &align {
                    Some(subst) if mixin.op != MixinOp::Extend => mixin
                        .args
                        .iter()
                        .map(|&arg| subst.sub(arg, &env.kinds, &mut self.types))
                        .collect(),
                    _ => mixin.args.clone(),
                };
                match (mixin.op, instance_side) {
                    (MixinOp::Include, true) => {
                        if is_interface(&mixin.target) {
                            let args = env.normalize_args(
                                &env.interfaces[&mixin.target].params,
                                aligned,
                                &mut self.types,
                            );
                            one.included_interfaces.push((mixin.target.clone(), args));
                        } else {
                            let args = env.normalize_args(
                                env.params_of(&mixin.target),
                                aligned,
                                &mut self.types,
                            );
                            one.included_modules
                                .push((env.normalize(&mixin.target), args));
                        }
                    }
                    (MixinOp::Prepend, true) => {
                        let name = env.normalize(&mixin.target);
                        let args = env.normalize_args(
                            &env.classes[&name].params,
                            aligned,
                            &mut self.types,
                        );
                        one.prepended_modules.push((name, args));
                    }
                    (MixinOp::Extend, false) => {
                        if is_interface(&mixin.target) {
                            let args = env.normalize_args(
                                &env.interfaces[&mixin.target].params,
                                aligned,
                                &mut self.types,
                            );
                            one.extended_interfaces.push((mixin.target.clone(), args));
                        } else {
                            let args = env.normalize_args(
                                env.params_of(&mixin.target),
                                aligned,
                                &mut self.types,
                            );
                            one.extended_modules
                                .push((env.normalize(&mixin.target), args));
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    fn primary_decl(entry: &ClassEntry) -> &DeclEntry {
        entry
            .decls
            .iter()
            .find(|decl| decl.super_class.is_some())
            .unwrap_or(&entry.decls[0])
    }

    /// The ancestors a class or module names directly, in the order
    /// `Subtyping::Check#each_ancestor` (instance) or
    /// `OneAncestors#each_ancestor` (singleton) yields them.
    pub fn direct_ancestors(&mut self, type_name: &Name, singleton: bool) -> Vec<DirectAncestor> {
        let one = if singleton {
            self.one_singleton_ancestors(type_name)
        } else {
            self.one_instance_ancestors(type_name)
        };
        let applied = |list: &Vec<(Name, Vec<TypeId>)>| -> Vec<DirectAncestor> {
            list.iter()
                .map(|(name, args)| DirectAncestor {
                    name: name.clone(),
                    args: args.clone(),
                    singleton: false,
                })
                .collect()
        };
        let mut out = Vec::new();
        match &one.super_class {
            Some(Ancestor::Instance(name, args)) => out.push(DirectAncestor {
                name: name.clone(),
                args: args.clone(),
                singleton: false,
            }),
            Some(Ancestor::Singleton(name)) => out.push(DirectAncestor {
                name: name.clone(),
                args: Vec::new(),
                singleton: true,
            }),
            None => {}
        }
        if singleton {
            out.extend(applied(&one.self_types));
        }
        out.extend(applied(&one.included_modules));
        out.extend(applied(&one.included_interfaces));
        out.extend(applied(&one.prepended_modules));
        out.extend(applied(&one.extended_modules));
        out.extend(applied(&one.extended_interfaces));
        out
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
                let super_args = env.normalize_args(
                    &env.classes[&super_name].params,
                    super_args,
                    &mut self.types,
                );
                one.super_class = Some(Ancestor::Instance(super_name, super_args));
            }
        } else if entry.self_types.is_empty() {
            one.self_types.push((env.object.clone(), vec![]));
        } else {
            for (target, args) in &entry.self_types {
                if is_interface(target) {
                    let args = env.normalize_args(
                        &env.interfaces[target].params,
                        args.clone(),
                        &mut self.types,
                    );
                    one.self_types.push((target.clone(), args));
                } else {
                    let target = env.normalize(target);
                    let args = env.normalize_args(
                        &env.classes[&target].params,
                        args.clone(),
                        &mut self.types,
                    );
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
            let args = env.normalize_args(
                &env.interfaces[target].params,
                args.clone(),
                &mut self.types,
            );
            one.included_interfaces.push((target.clone(), args));
        }
        let one = Rc::new(one);
        self.one_interface.insert(type_name.clone(), one.clone());
        one
    }

    fn apply(&mut self, ancestors: &Ancestors, args: &[TypeId]) -> Vec<Ancestor> {
        let subst = Subst::build(&ancestors.params, args);
        ancestors
            .ancestors
            .iter()
            .map(|ancestor| match ancestor {
                Ancestor::Instance(name, ancestor_args) if !ancestor_args.is_empty() => {
                    Ancestor::Instance(
                        name.clone(),
                        ancestor_args
                            .iter()
                            .map(|&arg| self.sub(&subst, arg))
                            .collect(),
                    )
                }
                other => other.clone(),
            })
            .collect()
    }

    fn instance_ancestors(&mut self, type_name: &Name) -> Rc<Ancestors> {
        if let Some(found) = self.instance_ancestors.get(type_name) {
            return found.clone();
        }
        let env = self.env;
        let entry = &env.classes[type_name];
        let params: Vec<Symbol> = entry.params.iter().map(|p| p.name).collect();
        let one = self.one_instance_ancestors(type_name);
        let mut ancestors: Vec<Ancestor> = Vec::new();
        if entry.is_class {
            if let Some(Ancestor::Instance(super_name, super_args)) = &one.super_class {
                let inherited = self.instance_ancestors(super_name);
                let applied = self.apply(&inherited, super_args);
                ancestors.splice(0..0, applied);
            }
        }
        for (name, _) in &one.self_types {
            if !is_interface(name) {
                self.instance_ancestors(name);
            }
        }
        for (name, args) in &one.included_modules {
            let included = self.instance_ancestors(name);
            let applied = self.apply(&included, args);
            ancestors.splice(0..0, applied);
        }
        let variables = env.variables(&entry.params, &mut self.types);
        ancestors.insert(0, Ancestor::Instance(type_name.clone(), variables));
        for (name, args) in &one.prepended_modules {
            let prepended = self.instance_ancestors(name);
            let applied = self.apply(&prepended, args);
            ancestors.splice(0..0, applied);
        }
        let result = Rc::new(Ancestors { params, ancestors });
        self.instance_ancestors
            .insert(type_name.clone(), result.clone());
        result
    }

    /// Each instance ancestor's name with `Ancestor::Instance#source`: what
    /// brought it in, as `instance_ancestors` fills it.
    pub fn instance_ancestor_sources(
        &mut self,
        type_name: &str,
    ) -> Option<Rc<Vec<(Name, AncestorSource)>>> {
        let name = self.env.classes.get_key_value(type_name)?.0.clone();
        if let Some(found) = self.ancestor_sources.get(&name) {
            return Some(found.clone());
        }
        let entry_is_class = self.env.classes[&name].is_class;
        let one = self.one_instance_ancestors(&name);
        let fill = |list: &[(Name, AncestorSource)], from: &Name, source: AncestorSource| {
            list.iter()
                .map(|(n, s)| {
                    if n == from && *s == AncestorSource::Itself {
                        (n.clone(), source)
                    } else {
                        (n.clone(), *s)
                    }
                })
                .collect::<Vec<_>>()
        };
        let mut ancestors: Vec<(Name, AncestorSource)> = Vec::new();
        if entry_is_class {
            if let Some(Ancestor::Instance(super_name, _)) = &one.super_class {
                if let Some(inherited) = self.instance_ancestor_sources(super_name) {
                    ancestors.splice(0..0, fill(&inherited, super_name, AncestorSource::Super));
                }
            }
        }
        for (module, _) in &one.included_modules {
            if let Some(included) = self.instance_ancestor_sources(module) {
                ancestors.splice(0..0, fill(&included, module, AncestorSource::Include));
            }
        }
        ancestors.insert(0, (name.clone(), AncestorSource::Itself));
        for (module, _) in &one.prepended_modules {
            if let Some(prepended) = self.instance_ancestor_sources(module) {
                ancestors.splice(0..0, fill(&prepended, module, AncestorSource::Prepend));
            }
        }
        let result = Rc::new(ancestors);
        self.ancestor_sources.insert(name, result.clone());
        Some(result)
    }

    /// Every ancestor of a class or module the environment declares, in the
    /// order Ruby looks a method up: each one's name, and whether it is a
    /// singleton ancestor (a class's own `def self.x`) rather than an
    /// instance one (a method a class or module body writes).
    pub fn ancestor_chain(
        &mut self,
        type_name: &str,
        singleton: bool,
    ) -> Option<Vec<(Name, bool)>> {
        let type_name = self.env.normalize(&Name::from(type_name));
        let name = self.env.classes.get_key_value(&type_name)?.0.clone();
        let ancestors = if singleton {
            self.singleton_ancestors(&name)
        } else {
            self.instance_ancestors(&name)
        };
        Some(
            ancestors
                .ancestors
                .iter()
                .map(|ancestor| match ancestor {
                    Ancestor::Instance(name, _) => (name.clone(), false),
                    Ancestor::Singleton(name) => (name.clone(), true),
                })
                .collect(),
        )
    }

    /// The arguments the instance ancestors of `type_name` give `owner`,
    /// where `owner` is one of them.
    pub fn instance_ancestor_args(&mut self, type_name: &str, owner: &str) -> Option<Vec<TypeId>> {
        let type_name = self.env.normalize(&Name::from(type_name));
        let name = self.env.classes.get_key_value(&type_name)?.0.clone();
        let ancestors = self.instance_ancestors(&name);
        ancestors
            .ancestors
            .iter()
            .find_map(|ancestor| match ancestor {
                Ancestor::Instance(name, args) if &**name == owner => Some(args.clone()),
                _ => None,
            })
    }

    /// The methods of a class object that Ruby's own signatures declare, by
    /// being beside `Class#allocate`, and not a library that reopens `Class`.
    pub fn core_class_method_names(&mut self) -> Rc<HashSet<String>> {
        if let Some(names) = &self.core_class_methods {
            return names.clone();
        }
        let mut names = HashSet::default();
        if let Ok(definition) = self.build_instance(&"::Class".into()) {
            let directories = |method: &Method| -> Vec<Option<String>> {
                let defs = method.defs().iter();
                defs.map(|def| {
                    let (path, _) = def.type_location()?;
                    Some(path.rsplit_once('/').map_or("", |(dir, _)| dir).to_string())
                })
                .collect()
            };
            let core = definition.method("allocate").map(directories);
            let core = core.as_deref().and_then(|core| core.last()?.as_ref());
            for (name, method) in definition.methods.iter() {
                let directories = directories(method);
                let of_ruby = core.is_none()
                    || directories
                        .iter()
                        .any(|dir| dir.is_none() || dir.as_ref() == core);
                if of_ruby {
                    names.insert(name.to_string());
                }
            }
        }
        let names = Rc::new(names);
        self.core_class_methods = Some(names.clone());
        names
    }

    /// The methods of every interface the environment declares at the top
    /// level (`_ToS`, not `Foo::_Bar`) and types a value by, memoized.
    pub fn top_level_interface_method_names(&mut self) -> Rc<HashSet<String>> {
        if let Some(names) = &self.top_level_interface_methods {
            return names.clone();
        }
        let env = self.env;
        let mut names = HashSet::default();
        for name in &env.interface_order {
            if name[2..].contains("::") || !env.interface_types.contains(name.as_ref()) {
                continue;
            }
            if let Ok(definition) = self.build_interface(name) {
                names.extend(definition.methods.keys().map(|key| key.to_string()));
            }
        }
        let names = Rc::new(names);
        self.top_level_interface_methods = Some(names.clone());
        names
    }

    /// The name of every instance ancestor of a class or module the
    /// environment declares, itself first.
    pub fn instance_ancestor_names(&mut self, type_name: &str) -> Option<Vec<Name>> {
        let type_name = self.env.normalize(&Name::from(type_name));
        let name = self.env.classes.get_key_value(&type_name)?.0.clone();
        let ancestors = self.instance_ancestors(&name);
        Some(
            ancestors
                .ancestors
                .iter()
                .filter_map(|ancestor| match ancestor {
                    Ancestor::Instance(name, _) => Some(name.clone()),
                    Ancestor::Singleton(_) => None,
                })
                .collect(),
        )
    }

    pub fn instance_ancestor_set(&mut self, type_name: &str) -> Option<Rc<HashSet<Name>>> {
        if let Some(found) = self.instance_ancestor_sets.get(type_name) {
            return found.clone();
        }
        let set = self
            .instance_ancestor_names(type_name)
            .map(|names| Rc::new(names.into_iter().collect()));
        self.instance_ancestor_sets
            .insert(Name::from(type_name), set.clone());
        set
    }

    fn interface_ancestors(&mut self, type_name: &Name) -> Rc<Ancestors> {
        if let Some(found) = self.interface_ancestors.get(type_name) {
            return found.clone();
        }
        let env = self.env;
        let params: Vec<Symbol> = env.interfaces[type_name]
            .params
            .iter()
            .map(|p| p.name)
            .collect();
        let one = self.one_interface_ancestors(type_name);
        let mut ancestors: Vec<Ancestor> = Vec::new();
        for (name, args) in &one.included_interfaces {
            let included = self.interface_ancestors(name);
            let applied = self.apply(&included, args);
            ancestors.splice(0..0, applied);
        }
        let variables = env.variables(&env.interfaces[type_name].params, &mut self.types);
        ancestors.insert(0, Ancestor::Instance(type_name.clone(), variables));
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
                let inherited = self.instance_ancestors(super_name);
                let applied = self.apply(&inherited, super_args);
                ancestors.splice(0..0, applied);
            }
            Some(Ancestor::Singleton(super_name)) => {
                let inherited = self.singleton_ancestors(super_name).ancestors.clone();
                ancestors.splice(0..0, inherited);
            }
            None => {}
        }
        for (name, args) in &one.extended_modules {
            let extended = self.instance_ancestors(name);
            let applied = self.apply(&extended, args);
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

    // ---- type parameter validation (`VarianceCalculator`)

    /// `VarianceCalculator#type`. `path` leads to `ty` from the type the
    /// walk started at; where a name is not found, it is left leading to
    /// that name's type.
    fn variance_of(
        &self,
        ty: TypeId,
        context: Variance,
        result: &mut Vec<(Symbol, Option<Variance>)>,
        path: &mut Vec<u32>,
    ) -> Res<()> {
        let types = &self.types;
        let node = types.node(ty);
        let kind = types.text(node.kind);
        match kind {
            "Variable" => {
                if let Some(slot) = result.iter_mut().find(|(name, _)| *name == node.atom) {
                    slot.1 = Some(match (slot.1, context) {
                        (_, Variance::Invariant) => Variance::Invariant,
                        (None, other) => other,
                        (Some(current), other) if current == other => current,
                        _ => Variance::Invariant,
                    });
                }
                Ok(())
            }
            "ClassInstance" | "Interface" | "Alias" => {
                let name = types.text(node.atom);
                let params = self
                    .env
                    .type_params_of(name)
                    .ok_or_else(|| format!("NoTypeFoundError {name}"))?
                    .to_vec();
                for (index, &arg) in node.kids.iter().enumerate() {
                    if let Some(param) = params.get(index) {
                        let inner = match param.variance {
                            Variance::Invariant => Variance::Invariant,
                            Variance::Covariant => context,
                            Variance::Contravariant => negate(context),
                        };
                        self.variance_of_kid(index, arg, inner, result, path)?;
                    }
                }
                Ok(())
            }
            "Proc" => {
                path.push(0);
                self.variance_of_function(node.kids[0], context, result, path)?;
                path.pop();
                Ok(())
            }
            _ => {
                for (index, &kid) in node.kids.iter().enumerate() {
                    self.variance_of_kid(index, kid, context, result, path)?;
                }
                Ok(())
            }
        }
    }

    fn variance_of_kid(
        &self,
        index: usize,
        ty: TypeId,
        context: Variance,
        result: &mut Vec<(Symbol, Option<Variance>)>,
        path: &mut Vec<u32>,
    ) -> Res<()> {
        path.push(index as u32);
        self.variance_of(ty, context, result, path)?;
        path.pop();
        Ok(())
    }

    fn variance_of_function(
        &self,
        function: TypeId,
        context: Variance,
        result: &mut Vec<(Symbol, Option<Variance>)>,
        path: &mut Vec<u32>,
    ) -> Res<()> {
        let kids = self.types.node(function).kids.to_vec();
        let (ret, params) = kids.split_last().expect("a function returns");
        for (index, &param) in params.iter().enumerate() {
            self.variance_of_kid(index, param, negate(context), result, path)?;
        }
        self.variance_of_kid(params.len(), *ret, context, result, path)
    }

    fn validate_params(
        types: &Types,
        params: &[Param],
        result: &[(Symbol, Option<Variance>)],
    ) -> Res<()> {
        for param in params.iter().filter(|p| !p.unchecked) {
            let variance = result
                .iter()
                .find(|(name, _)| *name == param.name)
                .map(|(_, v)| *v);
            let compatible = match variance {
                Some(None) => true,
                _ if param.variance == Variance::Invariant => true,
                Some(Some(found)) => found == param.variance,
                None => false,
            };
            if !compatible {
                return Err(format!(
                    "InvalidVarianceAnnotationError {}",
                    types.text(param.name)
                ));
            }
        }
        Ok(())
    }

    fn validate_type_params(
        &mut self,
        type_name: &Name,
        params: &[Param],
        one: &OneAncestors,
        methods: &Methods,
    ) -> Res<()> {
        let variables: Vec<Symbol> = params.iter().map(|p| p.name).collect();
        let fresh = || {
            variables
                .iter()
                .map(|&name| (name, None))
                .collect::<Vec<_>>()
        };
        let mut inherited: Vec<(Name, Vec<TypeId>)> = Vec::new();
        if let Some(Ancestor::Instance(name, args)) = &one.super_class {
            inherited.push((name.clone(), args.clone()));
        }
        for list in [
            &one.self_types,
            &one.included_modules,
            &one.included_interfaces,
            &one.prepended_modules,
            &one.extended_modules,
            &one.extended_interfaces,
        ] {
            inherited.extend(list.iter().cloned());
        }
        for (name, args) in &inherited {
            let mut result = fresh();
            let params_of = self
                .env
                .type_params_of(name)
                .ok_or_else(|| format!("NoTypeFoundError {name}"))?
                .to_vec();
            for (index, &arg) in args.iter().enumerate() {
                if let Some(param) = params_of.get(index) {
                    let inner = param.variance;
                    self.variance_of(arg, inner, &mut result, &mut Vec::new())?;
                }
            }
            Self::validate_params(&self.types, params, &result)
                .map_err(|e| format!("{e} ancestor {name} in {type_name}"))?;
        }
        let initialize = &self.env.initialize_name;
        let sorted = methods
            .sorted()
            .map_err(|e| format!("{e} in {type_name}"))?;
        for mdef in sorted {
            if &mdef.name == initialize {
                continue;
            }
            let (method_types, locations, attr) = match mdef.originals.first().map(|m| &**m) {
                Some(Member::Def {
                    overloads,
                    locations,
                    ..
                }) => (overloads.clone(), locations.clone(), false),
                Some(Member::Attr { ty, locations, .. }) => {
                    let setter = mdef.name.ends_with('=');
                    let attr_name = if setter {
                        mdef.name[..mdef.name.len() - 1].to_string()
                    } else {
                        mdef.name.to_string()
                    };
                    let method_type = self.attr_method_type(&attr_name, setter, *ty);
                    (vec![method_type], locations.clone(), true)
                }
                _ => continue,
            };
            for (index, method_type) in method_types.into_iter().enumerate() {
                let bound = bound_names(&self.types, method_type);
                let count = bound.len();
                let kids = self.types.node(method_type).kids.to_vec();
                let mut merged: Vec<Param> = params
                    .iter()
                    .filter(|p| !bound.contains(&p.name))
                    .cloned()
                    .collect();
                for &param in &kids[..count] {
                    merged.push(param_of(&mut self.types, param));
                }
                let mut result = fresh();
                let mut path = vec![count as u32];
                let walked = self
                    .variance_of_function(kids[count], Variance::Covariant, &mut result, &mut path)
                    .and_then(|()| match kids.get(count + 1) {
                        Some(&block) => {
                            path = vec![count as u32 + 1, 0];
                            let block_function = self.types.node(block).kids[0];
                            self.variance_of_function(
                                block_function,
                                Variance::Contravariant,
                                &mut result,
                                &mut path,
                            )
                        }
                        None => Ok(()),
                    });
                if let Err(error) = walked {
                    // An attribute's type is both the parameter and the
                    // return type of the method it defines.
                    let (index, at) = if attr {
                        (0, path.get(2..))
                    } else {
                        (index, Some(&path[..]))
                    };
                    let location = at.and_then(|at| locations.text(index, at));
                    return Err(match (error.strip_prefix("NoTypeFoundError "), location) {
                        (Some(name), Some(location)) => {
                            format!("RBS::NoTypeFoundError: {location}: Could not find {name}")
                        }
                        _ => error,
                    });
                }
                Self::validate_params(&self.types, &merged, &result)
                    .map_err(|e| format!("{e} method {} {index} in {type_name}", mdef.name))?;
            }
        }
        Ok(())
    }

    // ---- method builder

    fn setter(&mut self, name: &Name) -> Name {
        self.names.get(&format!("{name}="))
    }

    fn build_instance_methods(&mut self, type_name: &Name) -> Res<Rc<Methods>> {
        if let Some(found) = self.instance_methods.get(type_name) {
            return Ok(found.clone());
        }
        let env = self.env;
        let entry = &env.classes[type_name];
        let mut methods = Methods::default();
        for decl in &entry.decls {
            let align = env.align_params(entry, decl, &mut self.types);
            let mut accessibility = Acc::Public;
            for member in &decl.members {
                match &**member {
                    Member::Visibility(acc) => accessibility = *acc,
                    Member::Def {
                        kind,
                        name,
                        visibility,
                        overloading,
                        overloads,
                        annotations,
                        overload_annotations,
                        locations,
                    } => {
                        let member = match &align {
                            Some(subst) => Rc::new(Member::Def {
                                kind: *kind,
                                name: name.clone(),
                                visibility: *visibility,
                                overloading: *overloading,
                                overloads: overloads.iter().map(|&o| self.sub(subst, o)).collect(),
                                annotations: annotations.clone(),
                                overload_annotations: overload_annotations.clone(),
                                locations: locations.clone(),
                            }),
                            None => member.clone(),
                        };
                        match kind {
                            MethodKind::Instance => {
                                methods.method(member, visibility.unwrap_or(accessibility))
                            }
                            MethodKind::SingletonInstance => methods.method(member, Acc::Private),
                            MethodKind::Singleton => {}
                        }
                    }
                    Member::Attr {
                        instance: true,
                        reader,
                        writer,
                        name,
                        ivar,
                        visibility,
                        ty,
                        annotations,
                        locations,
                    } => {
                        let setter = self.setter(name);
                        let member = match &align {
                            Some(subst) => Rc::new(Member::Attr {
                                locations: locations.clone(),
                                annotations: annotations.clone(),
                                reader: *reader,
                                writer: *writer,
                                instance: true,
                                name: name.clone(),
                                ivar: match ivar {
                                    Ivar::Default => Ivar::Default,
                                    Ivar::None => Ivar::None,
                                    Ivar::Named(n) => Ivar::Named(n.clone()),
                                },
                                visibility: *visibility,
                                ty: self.sub(subst, *ty),
                            }),
                            None => member.clone(),
                        };
                        methods.attribute(member, visibility.unwrap_or(accessibility), setter);
                    }
                    Member::Alias { instance: true, .. } => methods.alias(member.clone()),
                    _ => {}
                }
            }
        }
        let methods = Rc::new(
            methods
                .validate()
                .map_err(|e| format!("{e} member {type_name} instance in {type_name}"))?,
        );
        self.instance_methods
            .insert(type_name.clone(), methods.clone());
        Ok(methods)
    }

    fn build_singleton_methods(&mut self, type_name: &Name) -> Res<Rc<Methods>> {
        if let Some(found) = self.singleton_methods.get(type_name) {
            return Ok(found.clone());
        }
        let entry = &self.env.classes[type_name];
        let mut methods = Methods::default();
        for decl in &entry.decls {
            for member in &decl.members {
                match &**member {
                    Member::Def {
                        kind: MethodKind::Singleton | MethodKind::SingletonInstance,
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
                        methods.attribute(
                            member.clone(),
                            visibility.unwrap_or(Acc::Public),
                            setter,
                        );
                    }
                    Member::Alias {
                        instance: false, ..
                    } => methods.alias(member.clone()),
                    _ => {}
                }
            }
        }
        let methods = Rc::new(
            methods
                .validate()
                .map_err(|e| format!("{e} member {type_name} singleton in {type_name}"))?,
        );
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
        let methods = Rc::new(
            methods
                .validate()
                .map_err(|e| format!("{e} member {type_name} instance in {type_name}"))?,
        );
        self.interface_methods
            .insert(type_name.clone(), methods.clone());
        Ok(methods)
    }

    // ---- definitions

    fn intern(&mut self, kind: &str, atom: &str, kids: &[TypeId]) -> TypeId {
        let (kind, atom) = (self.types.symbol(kind), self.types.symbol(atom));
        self.types.intern(kind, atom, kids)
    }

    fn attr_method_type(&mut self, name: &str, setter: bool, attr_type: TypeId) -> TypeId {
        let function = if setter {
            self.intern(
                "Function",
                &format!("1|0|0|0|||0|{name}"),
                &[attr_type, attr_type],
            )
        } else {
            self.intern("Function", "0|0|0|0|||0|", &[attr_type])
        };
        self.intern("MethodType", "|0", &[function])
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
        let original_member = mdef.originals.first().cloned();
        let mut method = match mdef.originals.first().map(|m| &**m) {
            Some(Member::Alias {
                instance,
                new_name,
                old_name,
                annotations,
            }) => {
                let original = methods
                    .get(old_name)
                    .or_else(|| definition.methods.get(old_name))
                    .or_else(|| self_type_methods.and_then(|m| m.get(old_name)))
                    .cloned()
                    .ok_or_else(|| format!("UnknownMethodAliasError {old_name} in {defined_in}"))?;
                Method {
                    super_method: existing.clone(),
                    defs: original
                        .defs
                        .iter()
                        .map(|d| TypeDef {
                            identity: d.identity,
                            ty: d.ty,
                            defined_in: defined_in.clone(),
                            implemented_in: implemented_in.cloned(),
                            member: d.member.clone(),
                            overload: d.overload,
                            member_annotations: d.member_annotations.clone(),
                            overload_annotations: d.overload_annotations.clone(),
                        })
                        .collect(),
                    accessibility: special_accessibility(*instance, new_name)
                        .unwrap_or(original.accessibility),
                    alias_of: Some(original.clone()),
                    alias_member: Some(old_name.clone()),
                    annotations: annotations.clone(),
                }
            }
            Some(Member::Def {
                kind,
                visibility,
                overloads,
                overload_annotations,
                annotations: member_annotations,
                ..
            }) => {
                let is_instance =
                    matches!(kind, MethodKind::Instance | MethodKind::SingletonInstance);
                if methods.contains_key(name) {
                    return Err(format!(
                        "DuplicatedMethodDefinitionError {name} member {defined_in} {}",
                        if is_instance { "instance" } else { "singleton" }
                    ));
                }
                let member = original_member.clone().expect("member");
                let defs = overloads
                    .iter()
                    .zip(overload_annotations)
                    .enumerate()
                    .map(|(index, (&o, annotations))| TypeDef {
                        identity: if keeps_identity(subst, o, &self.types) {
                            member_identity(&member, index)
                        } else {
                            fresh_identity()
                        },
                        ty: self.sub(subst, o),
                        defined_in: defined_in.clone(),
                        implemented_in: implemented_in.cloned(),
                        member: member.clone(),
                        overload: index,
                        member_annotations: Rc::from([]),
                        overload_annotations: annotations.clone(),
                    })
                    .collect();
                Method {
                    defs,
                    super_method: implemented_in.and(existing.clone()),
                    accessibility: visibility
                        .or(special_accessibility(is_instance, name))
                        .unwrap_or(mdef.accessibilities[0]),
                    alias_of: None,
                    alias_member: None,
                    annotations: member_annotations.clone(),
                }
            }
            Some(Member::Attr {
                instance,
                visibility,
                ty,
                annotations,
                ..
            }) => {
                if let Some(duplicated) = methods.get(name) {
                    return Err(format!(
                        "DuplicatedMethodDefinitionError {name} member {} instance",
                        duplicated.defs[0].defined_in
                    ));
                }
                let attr_type = self.sub(subst, *ty);
                let setter = name.ends_with('=');
                let attr_name = if setter {
                    &name[..name.len() - 1]
                } else {
                    &name[..]
                };
                let method_type = self.attr_method_type(attr_name, setter, attr_type);
                Method {
                    super_method: implemented_in.and(existing.clone()),
                    defs: vec![TypeDef {
                        identity: fresh_identity(),
                        ty: method_type,
                        defined_in: defined_in.clone(),
                        implemented_in: implemented_in.cloned(),
                        member: original_member.clone().expect("member"),
                        overload: 0,
                        member_annotations: Rc::from([]),
                        overload_annotations: Rc::from([]),
                    }],
                    accessibility: visibility
                        .or(special_accessibility(*instance, name))
                        .unwrap_or(mdef.accessibilities[0]),
                    alias_of: None,
                    alias_member: None,
                    annotations: annotations.clone(),
                }
            }
            None => {
                let super_method = match methods.get(name) {
                    Some(own) => own.super_method.clone(),
                    None => existing.clone(),
                };
                let existing = existing
                    .ok_or_else(|| format!("InvalidOverloadMethodError {name} in {defined_in}"))?;
                Method {
                    super_method,
                    defs: existing
                        .defs
                        .iter()
                        .map(|d| TypeDef {
                            identity: d.identity,
                            ty: d.ty,
                            defined_in: d.defined_in.clone(),
                            implemented_in: implemented_in.cloned(),
                            member: d.member.clone(),
                            overload: d.overload,
                            member_annotations: d.member_annotations.clone(),
                            overload_annotations: d.overload_annotations.clone(),
                        })
                        .collect(),
                    accessibility: existing.accessibility,
                    alias_of: existing.alias_of.clone(),
                    alias_member: None,
                    annotations: existing.annotations.clone(),
                }
            }
            Some(_) => unreachable!(),
        };
        for overloading in &mdef.overloads {
            let Member::Def {
                overloads,
                overload_annotations,
                annotations: member_annotations,
                ..
            } = &**overloading
            else {
                unreachable!()
            };
            method.annotations = method
                .annotations
                .iter()
                .chain(member_annotations.iter())
                .cloned()
                .collect();
            for (index, (&overload, annotations)) in
                overloads.iter().zip(overload_annotations).enumerate().rev()
            {
                let identity = if keeps_identity(subst, overload, &self.types) {
                    member_identity(overloading, index)
                } else {
                    fresh_identity()
                };
                let ty = self.sub(subst, overload);
                method.defs.insert(
                    0,
                    TypeDef {
                        identity,
                        ty,
                        defined_in: defined_in.clone(),
                        implemented_in: implemented_in.cloned(),
                        member: overloading.clone(),
                        overload: index,
                        member_annotations: Rc::from([]),
                        overload_annotations: annotations.clone(),
                    },
                );
            }
        }
        for def in &mut method.defs {
            def.member_annotations = method.annotations.clone();
        }
        methods.insert(name.clone(), Rc::new(method));
        Ok(())
    }

    fn interface_ancestors_with_sources(
        &mut self,
        interfaces: &[(Name, Vec<TypeId>)],
    ) -> Vec<(Name, Vec<TypeId>)> {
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

    fn import_methods(
        &mut self,
        definition: &mut Definition,
        module_name: &Name,
        module_methods: &Methods,
        interfaces: &[(Name, Vec<TypeId>)],
        subst: &Subst,
        self_type_methods: Option<&HashMap<Name, Rc<Method>>>,
    ) -> Res<()> {
        let mut new_methods: HashMap<Name, Rc<Method>> = HashMap::default();
        let mut seen: HashSet<Name> = HashSet::default();
        for (index, (iface, args)) in interfaces.iter().enumerate() {
            if interfaces[..index].contains(&interfaces[index]) {
                continue;
            }
            let methods = self.build_interface_methods(iface)?;
            let subst_ = if args.is_empty() {
                subst.clone()
            } else {
                let params: Vec<Param> = self.env.interfaces[iface].params.clone();
                match self.env.application(&params, args, &mut self.types) {
                    Some(s) => self.plus(subst, &s),
                    None => subst.clone(),
                }
            };
            for mdef in methods.sorted()? {
                if !seen.insert(mdef.name.clone()) {
                    return Err(format!(
                        "DuplicatedInterfaceMethodDefinitionError {} mixin {iface} {module_name}",
                        mdef.name
                    ));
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
        let included: Vec<(Name, Vec<TypeId>)> = self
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
        let mut self_type_methods: HashMap<Name, Rc<Method>> = HashMap::default();
        for (name, args) in &one.self_types {
            let defn = if is_interface(name) {
                self.build_interface(name)?
            } else {
                self.build_instance(name)?
            };
            let tapp = env.tapp_subst(name, args, &mut self.types);
            let s = self.plus(subst, &tapp);
            for (method_name, method) in &defn.methods {
                let substituted = method.sub(&s, &env.kinds, &mut self.types);
                self_type_methods.insert(method_name.clone(), Rc::new(substituted));
            }
        }
        for (name, args) in &one.included_modules {
            let tapp = env.tapp_subst(name, args, &mut self.types);
            let s = self.plus(subst, &tapp);
            self.define_instance(definition, name, &s, define_class_vars)?;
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
            let tapp = env.tapp_subst(name, args, &mut self.types);
            let s = self.plus(subst, &tapp);
            self.define_instance(definition, name, &s, define_class_vars)?;
        }
        let entry = &env.classes[type_name];
        for decl in &entry.decls {
            let subst_ = match env.align_params(entry, decl, &mut self.types) {
                Some(align) => self.plus(subst, &align),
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
                            Ivar::Default => Some(self.names.get(&format!("@{name}"))),
                        };
                        if let Some(ivar_name) = ivar_name {
                            let ty = self.sub(&subst_, *ty);
                            insert_variable(&mut definition.ivars, ivar_name, ty, type_name);
                        }
                    }
                    Member::InstanceVariable(name, ty) => {
                        let ty = self.sub(&subst_, *ty);
                        insert_variable(&mut definition.ivars, name.clone(), ty, type_name);
                    }
                    Member::ClassVariable(name, ty) if define_class_vars => {
                        insert_variable(&mut definition.cvars, name.clone(), *ty, type_name);
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }

    pub fn build_instance(&mut self, type_name: &Name) -> Res<Rc<Definition>> {
        let env = self.env;
        let type_name = env.normalize(type_name);
        if let Some(found) = self.instance_cache.get(&type_name) {
            return Ok(found.clone());
        }
        if !env.classes.contains_key(&type_name) {
            return Err(format!("Unknown name for build_instance: {type_name}"));
        }
        self.instance_ancestors(&type_name);
        let entry = &env.classes[&type_name];
        let one = self.one_instance_ancestors(&type_name);
        let methods = self.build_instance_methods(&type_name)?;
        self.validate_type_params(&type_name, &entry.params, &one, &methods)?;
        let mut definition = Definition::default();
        if entry.is_class {
            if let Some(Ancestor::Instance(super_name, super_args)) = &one.super_class {
                let defn = self.build_instance(super_name)?;
                let defn = if super_args.is_empty() {
                    defn.copy()
                } else {
                    let tapp = env.tapp_subst(super_name, super_args, &mut self.types);
                    defn.sub(&tapp, &env.kinds, &mut self.types)
                };
                definition.methods.extend(defn.methods);
                definition.ivars.extend(defn.ivars);
                definition.cvars.extend(defn.cvars);
            }
        } else {
            for (name, args) in &one.self_types {
                let subst = env.tapp_subst(name, args, &mut self.types);
                if is_interface(name) {
                    self.define_interface(&mut definition, name, &subst)
                } else {
                    self.define_instance(&mut definition, name, &subst, true)
                }
                .map_err(|error| raised_in(error, &type_name))?;
            }
        }
        self.define_instance(&mut definition, &type_name, &Subst::default(), true)
            .map_err(|error| raised_in(error, &type_name))?;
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
            let tapp = env.tapp_subst(name, args, &mut self.types);
            self.define_instance(&mut definition, name, &tapp, false)
                .map_err(|error| raised_in(error, type_name))?;
        }
        let interfaces = self.interface_ancestors_with_sources(&one.extended_interfaces);
        self.import_methods(
            &mut definition,
            type_name,
            &methods,
            &interfaces,
            &Subst::default(),
            None,
        )
        .map_err(|error| raised_in(error, type_name))?;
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
                            Ivar::Default => Some(self.names.get(&format!("@{name}"))),
                        };
                        if let Some(ivar_name) = ivar_name {
                            insert_variable(&mut definition.ivars, ivar_name, *ty, type_name);
                        }
                    }
                    Member::ClassInstanceVariable(name, ty) => {
                        insert_variable(&mut definition.ivars, name.clone(), *ty, type_name);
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
    fn typed_new_type(&mut self, entry_name: &Name, method_type: TypeId) -> TypeId {
        let env = self.env;
        let kinds = &env.kinds;
        let entry = &env.classes[entry_name];
        let class_params: Vec<Symbol> = entry.params.iter().map(|p| p.name).collect();
        let atom = self
            .types
            .text(self.types.node(method_type).atom)
            .to_string();
        let (names_part, block_part) = atom.split_once('|').unwrap_or(("", "0"));
        let method_params: Vec<String> = names_part
            .split(',')
            .filter(|n| !n.is_empty())
            .map(String::from)
            .collect();
        let all_kids: Vec<TypeId> = self.types.node(method_type).kids.to_vec();
        let count = method_params.len();
        let mut param_nodes: Vec<TypeId> = all_kids[..count].to_vec();
        let mut body: Vec<TypeId> = all_kids[count..].to_vec();
        let mut new_names: Vec<String> = method_params.clone();
        let clashes = method_params
            .iter()
            .any(|n| class_params.iter().any(|c| self.types.text(*c) == n));
        if clashes {
            let mut renames = Subst::default();
            for (index, name) in method_params.iter().enumerate() {
                if class_params.iter().any(|c| self.types.text(*c) == name) {
                    self.fresh += 1;
                    let fresh = format!("{name}@{}", self.fresh);
                    let from = self.types.symbol(name);
                    let fresh_variable = self.intern("Variable", &fresh, &[]);
                    renames.add(from, fresh_variable);
                    let node_atom = self
                        .types
                        .text(self.types.node(param_nodes[index]).atom)
                        .to_string();
                    let rest = node_atom
                        .split_once('|')
                        .map_or("", |(_, rest)| rest)
                        .to_string();
                    let kids = self.types.node(param_nodes[index]).kids.to_vec();
                    param_nodes[index] =
                        self.intern("TypeParam", &format!("{fresh}|{rest}"), &kids);
                    new_names[index] = fresh;
                }
            }
            body = body.iter().map(|&kid| self.sub(&renames, kid)).collect();
        }
        let mut all_names: Vec<String> = class_params
            .iter()
            .map(|n| self.types.text(*n).to_string())
            .collect();
        all_names.extend(new_names);
        let mut kids: Vec<TypeId> = entry.param_nodes.clone();
        kids.extend(param_nodes);
        let variables = env.variables(&entry.params, &mut self.types);
        let name_atom = self.types.symbol(entry_name);
        let instance = self
            .types
            .intern(kinds.class_instance, name_atom, &variables);
        let self_kind = kinds.self_kind;
        let map_function = |types: &mut Types, function: TypeId, with_return: bool| -> TypeId {
            let node = types.node(function);
            let (kind, atom) = (node.kind, node.atom);
            let mut function_kids: Vec<TypeId> = node
                .kids
                .iter()
                .map(|&kid| {
                    if types.node(kid).kind == self_kind {
                        instance
                    } else {
                        kid
                    }
                })
                .collect();
            if with_return {
                *function_kids.last_mut().unwrap() = instance;
            }
            types.intern(kind, atom, &function_kids)
        };
        let function = map_function(&mut self.types, body[0], true);
        let mut rest: Vec<TypeId> = vec![function];
        if let Some(&block) = body.get(1) {
            let block_node_kids: Vec<TypeId> = self.types.node(block).kids.to_vec();
            let (block_kind, block_atom) =
                (self.types.node(block).kind, self.types.node(block).atom);
            let mut block_kids = vec![map_function(&mut self.types, block_node_kids[0], false)];
            if let Some(&self_type) = block_node_kids.get(1) {
                block_kids.push(if self.types.node(self_type).kind == self_kind {
                    instance
                } else {
                    self_type
                });
            }
            rest.push(self.types.intern(block_kind, block_atom, &block_kids));
        }
        kids.extend(rest);
        let method_atom = self
            .types
            .symbol(&format!("{}|{}", all_names.join(","), block_part));
        self.types.intern(kinds.method_type, method_atom, &kids)
    }

    pub fn build_singleton(&mut self, type_name: &Name) -> Res<Rc<Definition>> {
        let env = self.env;
        let type_name = env.normalize(type_name);
        if let Some(found) = self.singleton_cache.get(&type_name) {
            return Ok(found.clone());
        }
        if !env.classes.contains_key(&type_name) {
            return Err(format!("Unknown name for build_singleton: {type_name}"));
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
                            identity: fresh_identity(),
                            ty: self.typed_new_type(&type_name, d.ty),
                            defined_in: d.defined_in.clone(),
                            implemented_in: d.implemented_in.clone(),
                            member: d.member.clone(),
                            overload: d.overload,
                            member_annotations: Rc::from([]),
                            overload_annotations: d.overload_annotations.clone(),
                        })
                        .collect();
                    let typed_new = Rc::new(Method {
                        defs,
                        super_method: Some(new_method.clone()),
                        accessibility: Acc::Public,
                        alias_of: None,
                        alias_member: None,
                        annotations: Rc::from([]),
                    });
                    definition
                        .methods
                        .insert(env.new_name.clone(), typed_new.clone());
                    for alias_name in alias_methods {
                        let old = definition.methods[&alias_name].clone();
                        let updated = Method {
                            super_method: old.super_method.clone(),
                            defs: typed_new
                                .defs
                                .iter()
                                .map(|d| TypeDef {
                                    identity: d.identity,
                                    ty: d.ty,
                                    defined_in: d.defined_in.clone(),
                                    implemented_in: d.implemented_in.clone(),
                                    member: d.member.clone(),
                                    overload: d.overload,
                                    member_annotations: d.member_annotations.clone(),
                                    overload_annotations: d.overload_annotations.clone(),
                                })
                                .collect(),
                            accessibility: old.accessibility,
                            alias_of: Some(typed_new.clone()),
                            alias_member: old.alias_member.clone(),
                            annotations: old.annotations.clone(),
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

    pub fn build_interface(&mut self, type_name: &Name) -> Res<Rc<Definition>> {
        if let Some(found) = self.interface_cache.get(type_name) {
            return Ok(found.clone());
        }
        let env = self.env;
        let params: Vec<Symbol> = env.interfaces[type_name]
            .params
            .iter()
            .map(|p| p.name)
            .collect();
        let variables = env.variables(&env.interfaces[type_name].params, &mut self.types);
        let subst = Subst::build(&params, &variables);
        let one = self.one_interface_ancestors(type_name);
        let methods = self.build_interface_methods(type_name)?;
        let interface_params = env.interfaces[type_name].params.clone();
        self.validate_type_params(type_name, &interface_params, &one, &methods)?;
        let mut definition = Definition::default();
        self.define_interface(&mut definition, type_name, &subst)
            .map_err(|error| raised_in(error, type_name))?;
        let definition = Rc::new(definition);
        self.interface_cache
            .insert(type_name.clone(), definition.clone());
        Ok(definition)
    }
}

/// `error` with the type being built, unless it names one: a duplicated
/// method is that type's, whichever ancestor of it defines the method.
fn raised_in(error: String, type_name: &str) -> String {
    if error.starts_with("Duplicated") && !error.contains(" in ") {
        format!("{error} in {type_name}")
    } else {
        error
    }
}

#[cfg(test)]
mod tests {
    use super::{Builder, Entries};
    use crate::{ast, env::Environment};
    use steep_types::Types;

    const CORE: &str = "class BasicObject\nend\nclass Object < BasicObject\nend\nclass Module\nend\nclass Class < Module\n  def new: () -> untyped\nend\nclass Integer\nend\nclass String\nend\n";

    fn build(source: &str) -> (Types, Entries) {
        let mut types = Types::new();
        let signatures = vec![
            ast::read(CORE, &mut types).unwrap(),
            ast::read(source, &mut types).unwrap(),
        ];
        let mut environment = Environment::new();
        for signature in &signatures {
            environment.insert(signature);
        }
        let resolved: Vec<_> = signatures
            .iter()
            .map(|s| environment.resolve(s, &mut types).unwrap())
            .collect();
        let entries = Entries::build(&resolved, &mut types);
        (types, entries)
    }

    fn rendered(source: &str, kind: &str, name: &str) -> Result<String, String> {
        let (types, entries) = build(source);
        let mut builder = Builder::new(&entries, types);
        let name = name.into();
        let definition = match kind {
            "instance" => builder.build_instance(&name)?,
            "singleton" => builder.build_singleton(&name)?,
            _ => builder.build_interface(&name)?,
        };
        let mut text = String::new();
        definition.render(builder.types(), &mut text);
        Ok(text)
    }

    #[test]
    fn a_superclass_method_is_substituted_with_the_arguments_it_is_inherited_with() {
        let text = rendered(
            "class Box[T]\n  def get: () -> T\nend\nclass IntBox < Box[Integer]\nend\n",
            "instance",
            "::IntBox",
        )
        .unwrap();

        assert!(text.contains("get=public|-|(MethodType |0 (Function 0|0|0|0|||0| (ClassInstance ::Integer)))@::Box>::Box;"), "{text}");
    }

    #[test]
    fn an_overloading_definition_comes_before_the_inherited_ones() {
        let text = rendered("class A\n  def f: () -> Integer\nend\nclass B < A\n  def f: (Integer) -> String | ...\nend\n", "instance", "::B").unwrap();

        let line = text.lines().find(|line| line.starts_with("f=")).unwrap();
        assert!(
            line.find("(ClassInstance ::String)").unwrap() < line.find("@::A>::B").unwrap(),
            "{line}"
        );
    }

    #[test]
    fn new_takes_the_parameters_of_initialize_and_returns_the_instance() {
        let text = rendered(
            "class Point\n  def initialize: (Integer x) -> void\nend\n",
            "singleton",
            "::Point",
        )
        .unwrap();

        assert!(text.contains("new=public|-|(MethodType |0 (Function 1|0|0|0|||0|x (ClassInstance ::Integer) (ClassInstance ::Point)))"), "{text}");
    }

    #[test]
    fn an_alias_reads_the_types_of_the_method_it_names() {
        let text = rendered(
            "class A\n  def f: () -> Integer\n  alias g f\nend\n",
            "instance",
            "::A",
        )
        .unwrap();

        assert!(text.contains("g=public|f|(MethodType |0 (Function 0|0|0|0|||0| (ClassInstance ::Integer)))@::A>::A;"), "{text}");
    }

    #[test]
    fn an_interface_only_mixed_in_names_no_method_called_on_a_value() {
        let (types, entries) = build(
            "interface _Mixed\n  def scope: () -> void\nend\n\
             interface _Taken\n  def read: () -> String\nend\n\
             interface _Self\n  def each: () -> void\nend\n\
             module Walks : _Self\nend\n\
             class A\n  include _Mixed\n  def take: (_Taken?) -> void\nend\n",
        );
        let mut builder = Builder::new(&entries, types);

        let names = builder.top_level_interface_method_names();

        assert!(
            names.contains("read") && names.contains("each"),
            "{names:?}"
        );
        assert!(!names.contains("scope"), "{names:?}");
    }

    #[test]
    fn a_covariant_parameter_used_as_an_argument_is_an_error() {
        let error = rendered(
            "class Box[out T]\n  def set: (T) -> void\nend\n",
            "instance",
            "::Box",
        )
        .unwrap_err();

        assert_eq!(
            error,
            "InvalidVarianceAnnotationError T method set 0 in ::Box"
        );
    }

    #[test]
    fn a_type_the_environment_does_not_have_is_an_error() {
        let error =
            rendered("class A\n  def f: () -> Missing\nend\n", "instance", "::A").unwrap_err();

        assert_eq!(
            error,
            "RBS::NoTypeFoundError: -:2:15...2:22: Could not find Missing"
        );
    }
}
