//! `Steep::AST::Types::Factory`: Steep's types read from RBS's, and the alias
//! expansions and union splits Steep asks of them.

use steep_types::collections::{HashMap, HashSet};

use steep_rbs::definition::{Builder, Param, Res};
use steep_types::{Subst, Symbol, TypeId, Types};

use crate::types::Steep;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Rbs {
    Any,
    Class,
    Instance,
    SelfType,
    Top,
    Bottom,
    Bool,
    Void,
    Nil,
    Variable,
    ClassSingleton,
    ClassInstance,
    Interface,
    Alias,
    Union,
    Intersection,
    Optional,
    Literal,
    Tuple,
    Record,
    Proc,
    Function,
    UntypedFunction,
    Block,
    MethodType,
    TypeParam,
}

const RBS_KINDS: [(&str, Rbs); 26] = [
    ("Any", Rbs::Any),
    ("Class", Rbs::Class),
    ("Instance", Rbs::Instance),
    ("Self", Rbs::SelfType),
    ("Top", Rbs::Top),
    ("Bottom", Rbs::Bottom),
    ("Bool", Rbs::Bool),
    ("Void", Rbs::Void),
    ("Nil", Rbs::Nil),
    ("Variable", Rbs::Variable),
    ("ClassSingleton", Rbs::ClassSingleton),
    ("ClassInstance", Rbs::ClassInstance),
    ("Interface", Rbs::Interface),
    ("Alias", Rbs::Alias),
    ("Union", Rbs::Union),
    ("Intersection", Rbs::Intersection),
    ("Optional", Rbs::Optional),
    ("Literal", Rbs::Literal),
    ("Tuple", Rbs::Tuple),
    ("Record", Rbs::Record),
    ("Proc", Rbs::Proc),
    ("Function", Rbs::Function),
    ("UntypedFunction", Rbs::UntypedFunction),
    ("Block", Rbs::Block),
    ("MethodType", Rbs::MethodType),
    ("TypeParam", Rbs::TypeParam),
];

pub struct Factory<'a> {
    pub builder: Builder<'a>,
    pub steep: Steep,
    rbs_kinds: HashMap<Symbol, Rbs>,
    rbs_variable: Symbol,
    rbs_alias: Symbol,
    type_cache: HashMap<TypeId, TypeId>,
    method_type_cache: HashMap<TypeId, TypeId>,
    rbs_equality: HashMap<TypeId, TypeId>,
}

fn flag(on: bool) -> char {
    if on {
        '1'
    } else {
        '0'
    }
}

impl<'a> Factory<'a> {
    pub fn new(mut builder: Builder<'a>) -> Factory<'a> {
        let rbs = builder.types_mut();
        let rbs_kinds = RBS_KINDS
            .iter()
            .map(|&(name, kind)| (rbs.symbol(name), kind))
            .collect();
        let (rbs_variable, rbs_alias) = (rbs.symbol("Variable"), rbs.symbol("Alias"));
        Factory {
            builder,
            steep: Steep::new(),
            rbs_kinds,
            rbs_variable,
            rbs_alias,
            type_cache: HashMap::default(),
            method_type_cache: HashMap::default(),
            rbs_equality: HashMap::default(),
        }
    }

    fn rbs(&self) -> &Types {
        self.builder.types()
    }

    fn rbs_kind(&self, id: TypeId) -> Rbs {
        let kind = self.rbs().node(id).kind;
        *self
            .rbs_kinds
            .get(&kind)
            .unwrap_or_else(|| panic!("not an RBS type: {}", self.rbs().text(kind)))
    }

    pub(crate) fn rbs_parts(&self, id: TypeId) -> (String, Vec<TypeId>) {
        let node = self.rbs().node(id);
        (self.rbs().text(node.atom).to_string(), node.kids.to_vec())
    }

    /// `Factory#type`. Its cache is keyed by RBS's `==`, so of two types RBS
    /// holds equal the one converted first answers for both.
    pub fn ty(&mut self, rbs: TypeId) -> TypeId {
        let key = self.rbs_equality_key(rbs);
        if let Some(&ty) = self.type_cache.get(&key) {
            return ty;
        }
        let ty = self.convert(rbs);
        self.type_cache.insert(key, ty);
        ty
    }

    /// The id every RBS type RBS's `==` holds equal to `rbs` shares: a
    /// record's fields and a function's keywords are hashes, so their order
    /// does not count.
    fn rbs_equality_key(&mut self, rbs: TypeId) -> TypeId {
        if let Some(&key) = self.rbs_equality.get(&rbs) {
            return key;
        }
        let kind = self.rbs_kind(rbs);
        let (atom, kids) = self.rbs_parts(rbs);
        let keys: Vec<TypeId> = kids.iter().map(|&kid| self.rbs_equality_key(kid)).collect();
        let (atom, keys) = match kind {
            Rbs::Record if !atom.is_empty() => {
                let mut fields: Vec<(&str, TypeId)> = atom.split(',').zip(keys).collect();
                fields.sort();
                let atom = fields.iter().map(|f| f.0).collect::<Vec<_>>().join(",");
                (atom, fields.into_iter().map(|f| f.1).collect())
            }
            Rbs::Function => sorted_keywords(&atom, keys),
            _ => (atom, keys),
        };
        let rbs_types = self.builder.types_mut();
        let atom = rbs_types.symbol(&atom);
        let node_kind = rbs_types.node(rbs).kind;
        let key = rbs_types.intern(node_kind, atom, &keys);
        self.rbs_equality.insert(rbs, key);
        self.rbs_equality.insert(key, key);
        key
    }

    fn convert(&mut self, rbs: TypeId) -> TypeId {
        let k = &self.steep.k;
        let base = match self.rbs_kind(rbs) {
            Rbs::Any => Some(k.any),
            Rbs::Class => Some(k.class),
            Rbs::Instance => Some(k.instance),
            Rbs::SelfType => Some(k.self_type),
            Rbs::Top => Some(k.top),
            Rbs::Bottom => Some(k.bot),
            Rbs::Bool => Some(k.boolean),
            Rbs::Void => Some(k.void),
            Rbs::Nil => Some(k.nil),
            _ => None,
        };
        if let Some(kind) = base {
            return self.steep.base(kind);
        }
        let (atom, kids) = self.rbs_parts(rbs);
        match self.rbs_kind(rbs) {
            Rbs::Variable => {
                let var = self.steep.k.var;
                self.steep.intern(var, &atom, &[])
            }
            Rbs::ClassSingleton => {
                let singleton = self.steep.k.singleton;
                self.steep.intern(singleton, &atom, &[])
            }
            kind @ (Rbs::ClassInstance | Rbs::Interface | Rbs::Alias) => {
                let args = self.normalize_args(&atom, kids);
                let args: Vec<TypeId> = args.into_iter().map(|arg| self.ty(arg)).collect();
                let steep_kind = match kind {
                    Rbs::ClassInstance => self.steep.k.name_instance,
                    Rbs::Interface => self.steep.k.interface,
                    _ => self.steep.k.alias,
                };
                self.steep.intern(steep_kind, &atom, &args)
            }
            Rbs::Union => {
                let members = self.tys(&kids);
                self.steep.union(&members)
            }
            Rbs::Intersection => {
                let members = self.tys(&kids);
                self.steep.intersection(&members)
            }
            Rbs::Optional => {
                let ty = self.ty(kids[0]);
                let nil = self.steep.base(self.steep.k.nil);
                self.steep.union(&[ty, nil])
            }
            Rbs::Literal => {
                let literal = self.steep.k.literal;
                self.steep.intern(literal, &atom, &[])
            }
            Rbs::Tuple => {
                let members = self.tys(&kids);
                let tuple = self.steep.k.tuple;
                self.steep.intern(tuple, "", &members)
            }
            Rbs::Record => self.record(&atom, &kids),
            Rbs::Proc => {
                let function = self.function(kids[0]);
                let mut rest = kids[1..].iter();
                let mut steep_kids = vec![function];
                let (has_block, has_self) = (atom.starts_with('1'), atom.ends_with('1'));
                if has_block {
                    let block = self.block(*rest.next().expect("proc block"));
                    steep_kids.push(block);
                }
                if has_self {
                    let self_type = self.ty(*rest.next().expect("proc self type"));
                    steep_kids.push(self_type);
                }
                let proc = self.steep.k.proc;
                self.steep.intern(proc, &atom, &steep_kids)
            }
            other => panic!("Unexpected type given: {}", kind_name(other)),
        }
    }

    fn tys(&mut self, rbs: &[TypeId]) -> Vec<TypeId> {
        rbs.iter().map(|&ty| self.ty(ty)).collect()
    }

    fn opt(&mut self, rbs: Option<TypeId>) -> Option<TypeId> {
        rbs.map(|ty| self.ty(ty))
    }

    /// `Factory#normalize_args`.
    fn normalize_args(&mut self, name: &str, args: Vec<TypeId>) -> Vec<TypeId> {
        let env = self.builder.env();
        match env.declared_params(name) {
            Some(params) if !params.is_empty() => {
                env.normalize_args_of(params, args, self.builder.types_mut())
            }
            _ => args,
        }
    }

    /// `normalize_args` of types already converted, for a name only just
    /// resolved.
    pub fn default_args(&mut self, name: &str, mut args: Vec<TypeId>) -> Vec<TypeId> {
        let Some(params) = self.builder.env().declared_params(name) else {
            return args;
        };
        let missing: Option<Vec<TypeId>> =
            params.iter().skip(args.len()).map(Param::default).collect();
        let Some(missing) = missing.filter(|missing| !missing.is_empty()) else {
            return args;
        };
        let names: Vec<Symbol> = params.iter().map(Param::name).collect();
        let names: Vec<Symbol> = names
            .into_iter()
            .map(|name| {
                let name = self.builder.types_mut().text(name).to_string();
                self.steep.types.symbol(&name)
            })
            .collect();
        let mut known = Subst::default();
        for (&name, &arg) in names.iter().zip(&args) {
            known.add(name, arg);
        }
        let given = args.len();
        for (&name, default) in names[given..].iter().zip(missing) {
            let default = self.ty(default);
            let arg = self.steep.subst(default, &known);
            known.add(name, arg);
            args.push(arg);
        }
        args
    }

    fn record(&mut self, atom: &str, kids: &[TypeId]) -> TypeId {
        let keys: Vec<&str> = if atom.is_empty() {
            Vec::new()
        } else {
            atom.split(',').collect()
        };
        assert_eq!(keys.len(), kids.len(), "record fields");
        let fields: Vec<TypeId> = keys
            .iter()
            .zip(kids)
            .map(|(key, &value)| {
                let value = self.ty(value);
                let (kind, key) = match key.strip_suffix('?') {
                    Some(key) => (self.steep.k.optional_field, key),
                    None => (self.steep.k.field, *key),
                };
                self.steep.intern(kind, key, &[value])
            })
            .collect();
        let record = self.steep.k.record;
        self.steep.intern(record, "", &fields)
    }

    /// An `Interface::Function` from an RBS function: `Factory#params` and
    /// the return type. Trailing positionals are not read, as in Ruby.
    fn function(&mut self, rbs: TypeId) -> TypeId {
        let (atom, kids) = self.rbs_parts(rbs);
        let function = self.steep.k.function;
        if self.rbs_kind(rbs) == Rbs::UntypedFunction {
            let return_type = self.ty(kids[0]);
            return self.steep.intern(function, "-", &[return_type]);
        }
        let shape: Vec<&str> = atom.split('|').collect();
        let count = |text: &str| text.parse::<usize>().expect("parameter count");
        let names = |text: &str| -> Vec<String> {
            text.split(',')
                .filter(|name| !name.is_empty())
                .map(str::to_string)
                .collect()
        };
        let (required, optional, rest, trailing) = (
            count(shape[0]),
            count(shape[1]),
            shape[2] == "1",
            count(shape[3]),
        );
        let (required_keywords, optional_keywords, rest_keywords) =
            (names(shape[4]), names(shape[5]), shape[6] == "1");

        let mut next = kids.iter().copied();
        let mut positional_kinds = String::new();
        let mut positionals = Vec::new();
        for (n, mark) in [(required, 'r'), (optional, 'o'), (usize::from(rest), '*')] {
            for _ in 0..n {
                positional_kinds.push(mark);
                let ty = self.ty(next.next().expect("positional"));
                positionals.push(ty);
            }
        }
        for _ in 0..trailing {
            next.next();
        }
        let mut keyword_kids = Vec::new();
        for (names, kind) in [
            (required_keywords, self.steep.k.key),
            (optional_keywords, self.steep.k.optional_key),
        ] {
            for name in names {
                let ty = self.ty(next.next().expect("keyword"));
                keyword_kids.push(self.steep.intern(kind, &name, &[ty]));
            }
        }
        if rest_keywords {
            keyword_kids.push(self.ty(next.next().expect("rest keywords")));
        }
        let keywords = self.steep.k.keywords;
        let keywords = self
            .steep
            .intern(keywords, &flag(rest_keywords).to_string(), &keyword_kids);
        positionals.push(keywords);
        let params = self.steep.k.params;
        let params = self.steep.intern(params, &positional_kinds, &positionals);
        let return_type = self.ty(next.next().expect("return type"));
        self.steep.intern(function, "", &[params, return_type])
    }

    fn block(&mut self, rbs: TypeId) -> TypeId {
        let (atom, kids) = self.rbs_parts(rbs);
        let required = atom.starts_with('1');
        let function = self.function(kids[0]);
        let self_type = self.opt(kids.get(1).copied());
        let mut steep_kids = vec![function];
        steep_kids.extend(self_type);
        let atom = format!("{}{}", flag(!required), flag(self_type.is_some()));
        let block = self.steep.k.block;
        self.steep.intern(block, &atom, &steep_kids)
    }

    /// `Factory#type_param`: RBS's lower bound is not read.
    fn type_param(&mut self, rbs: TypeId) -> TypeId {
        let (atom, kids) = self.rbs_parts(rbs);
        let parts: Vec<&str> = atom.split('|').collect();
        let bounds: Vec<bool> = parts[3].chars().map(|c| c == '1').collect();
        let mut written = kids.iter().copied();
        let mut bound = |present: bool| present.then(|| written.next().expect("bound"));
        let (upper, _lower, default) = (bound(bounds[0]), bound(bounds[1]), bound(bounds[2]));
        let (upper, default) = (self.opt(upper), self.opt(default));
        let atom = format!(
            "{}|{}|{}|{}{}",
            parts[0],
            parts[1],
            parts[2],
            flag(upper.is_some()),
            flag(default.is_some())
        );
        let mut steep_kids: Vec<TypeId> = upper.into_iter().collect();
        steep_kids.extend(default);
        let type_param = self.steep.k.type_param;
        self.steep.intern(type_param, &atom, &steep_kids)
    }

    /// `Factory#method_type`.
    pub fn method_type(&mut self, rbs: TypeId) -> TypeId {
        if let Some(&ty) = self.method_type_cache.get(&rbs) {
            return ty;
        }
        let (atom, kids) = self.rbs_parts(rbs);
        assert!(self.rbs_kind(rbs) == Rbs::MethodType, "not a method type");
        let (names, has_block) = atom.split_once('|').expect("method type atom");
        let param_count = names.split(',').filter(|name| !name.is_empty()).count();
        let mut steep_kids: Vec<TypeId> = kids[..param_count]
            .iter()
            .map(|&param| self.type_param(param))
            .collect();
        steep_kids.push(self.function(kids[param_count]));
        if has_block == "1" {
            steep_kids.push(self.block(kids[param_count + 1]));
        }
        let method_type = self.steep.k.method_type;
        let ty = self.steep.intern(method_type, &atom, &steep_kids);
        self.method_type_cache.insert(rbs, ty);
        ty
    }

    /// `Factory#instance_type`: the class applied to `untyped` for each of
    /// its type parameters.
    pub fn instance_type(&mut self, name: &str) -> TypeId {
        let arity = self
            .builder
            .env()
            .declared_params(name)
            .map_or(0, |params| params.len());
        let any = self.steep.base(self.steep.k.any);
        let kind = self.steep.k.name_instance;
        self.steep.intern(kind, name, &vec![any; arity])
    }

    /// `Factory#module_name?`.
    pub fn is_module_name(&self, name: &str) -> bool {
        self.builder.env().is_module(name)
    }

    /// `Factory#descends?`: `receiver`, a singleton once its aliases are
    /// expanded, is a class other than `ancestor` that has it among its
    /// instance ancestors.
    pub fn descends(&mut self, receiver: TypeId, ancestor: &str) -> bool {
        let Ok(Some(receiver)) = self.deep_expand_alias(receiver) else {
            return false;
        };
        if self.steep.kind(receiver) != self.steep.k.singleton {
            return false;
        }
        let name = self.steep.types.text(self.steep.atom(receiver)).to_string();
        name != ancestor
            && self
                .builder
                .instance_ancestor_names(&name)
                .is_some_and(|names| names.iter().any(|n| &**n == ancestor))
    }

    /// `Factory#unfold`.
    pub fn unfold(&mut self, name: &str, args: &[TypeId]) -> Res<TypeId> {
        let env = self.builder.env();
        if args.is_empty() {
            let body = env.expand_alias(name, &[], self.builder.types_mut())?;
            return Ok(self.ty(body));
        }
        let params = env
            .type_alias_params(name)
            .ok_or_else(|| format!("key not found: {name}"))?;
        let rbs = self.builder.types_mut();
        let variables: Vec<TypeId> = params
            .iter()
            .map(|&param| rbs.intern(self.rbs_variable, param, &[]))
            .collect();
        let body = env.expand_alias(name, &variables, rbs)?;
        let body = self.ty(body);
        if params.len() != args.len() {
            return Err(format!(
                "Invalid substitution: vars.size={}, types.size={}",
                params.len(),
                args.len()
            ));
        }
        let mut subst = Subst::default();
        for (&param, &arg) in params.iter().zip(args) {
            let param = self.steep.types.symbol(self.builder.types().text(param));
            subst.add(param, arg);
        }
        Ok(self.steep.subst(body, &subst))
    }

    /// `Factory#expand_alias`.
    pub fn expand_alias(&mut self, ty: TypeId) -> Res<TypeId> {
        if !self.steep.is(ty, self.steep.k.alias) {
            return Ok(ty);
        }
        let name = self.steep.types.text(self.steep.atom(ty)).to_string();
        let args = self.steep.kids(ty).to_vec();
        self.unfold(&name, &args)
    }

    /// `Factory#deep_expand_alias`: `None` where an alias unfolds into itself.
    pub fn deep_expand_alias(&mut self, ty: TypeId) -> Res<Option<TypeId>> {
        self.deep_expand(ty, &HashSet::default())
    }

    fn deep_expand(&mut self, ty: TypeId, recursive: &HashSet<Symbol>) -> Res<Option<TypeId>> {
        let kind = self.steep.kind(ty);
        let k = &self.steep.k;
        if kind == k.alias {
            let name = self.steep.atom(ty);
            if recursive.contains(&name) {
                return Ok(None);
            }
            let unfolded = self.expand_alias(ty)?;
            let mut recursive = recursive.clone();
            recursive.insert(name);
            return self.deep_expand(unfolded, &recursive);
        }
        if kind == k.union || kind == k.intersection {
            let mut members = Vec::new();
            for member in self.steep.kids(ty).to_vec() {
                match self.deep_expand(member, recursive)? {
                    Some(member) => members.push(member),
                    None => return Ok(None),
                }
            }
            return Ok(Some(if kind == self.steep.k.union {
                self.steep.union(&members)
            } else {
                self.steep.intersection(&members)
            }));
        }
        Ok(Some(ty))
    }

    /// `Factory#partition_union`: the truthy and falsy parts of `ty`.
    pub fn partition_union(&mut self, ty: TypeId) -> Res<(Option<TypeId>, Option<TypeId>)> {
        let kind = self.steep.kind(ty);
        let k = &self.steep.k;
        if kind == k.alias {
            let unfolded = self.expand_alias(ty)?;
            if self.steep.same(unfolded, ty) {
                return Ok((Some(ty), Some(ty)));
            }
            return self.partition_union(unfolded);
        }
        if kind == k.union {
            let (mut truthy, mut falsy) = (Vec::new(), Vec::new());
            for member in self.steep.kids(ty).to_vec() {
                let (t, f) = self.partition_union(member)?;
                truthy.extend(t);
                falsy.extend(f);
            }
            let truthy = (!truthy.is_empty()).then(|| self.steep.union(&truthy));
            let falsy = (!falsy.is_empty()).then(|| self.steep.union(&falsy));
            return Ok((truthy, falsy));
        }
        if kind == k.any || kind == k.boolean || kind == k.top || self.steep.is_logic(ty) {
            return Ok((Some(ty), Some(ty)));
        }
        if kind == k.bot || kind == k.void {
            return Ok((None, None));
        }
        if kind == k.nil {
            return Ok((None, Some(ty)));
        }
        if kind == k.literal && self.steep.types.text(self.steep.atom(ty)) == "b:false" {
            return Ok((None, Some(ty)));
        }
        Ok((Some(ty), None))
    }

    /// `Factory#unwrap_optional`.
    pub fn unwrap_optional(&mut self, ty: TypeId) -> Res<Option<TypeId>> {
        let kind = self.steep.kind(ty);
        let k = &self.steep.k;
        if kind == k.union {
            let nil = k.nil;
            let unwrapped: Vec<TypeId> = self
                .steep
                .kids(ty)
                .iter()
                .copied()
                .filter(|&member| !self.steep.is(member, nil))
                .collect();
            return Ok((!unwrapped.is_empty()).then(|| self.steep.union(&unwrapped)));
        }
        if kind == k.nil {
            return Ok(None);
        }
        if kind == k.alias {
            let unfolded = self.expand_alias(ty)?;
            if self.steep.same(unfolded, ty) {
                return Ok(Some(unfolded));
            }
            return self.unwrap_optional(unfolded);
        }
        Ok(Some(ty))
    }

    /// `Factory#normalize_type`: every class name in `ty` through its alias.
    pub fn normalize_type(&mut self, ty: TypeId) -> Option<TypeId> {
        let kind = self.steep.kind(ty);
        let k = self.steep.k;
        let kids = self.steep.kids(ty).to_vec();
        let mut normalized = Vec::with_capacity(kids.len());
        for kid in kids.iter().copied() {
            normalized.push(self.normalize_type(kid)?);
        }
        if kind == k.union {
            return Some(self.steep.union(&normalized));
        }
        if kind == k.intersection {
            return Some(self.steep.intersection(&normalized));
        }
        let atom = if kind == k.name_instance || kind == k.singleton {
            let name = self.steep.types.text(self.steep.atom(ty)).to_string();
            let normalized_name = self
                .builder
                .env()
                .normalize_module_name(&name)
                .unwrap_or(name);
            self.steep.types.symbol(&normalized_name)
        } else {
            self.steep.atom(ty)
        };
        if atom == self.steep.atom(ty) && normalized == kids {
            return Some(ty);
        }
        Some(self.steep.types.intern(kind, atom, &normalized))
    }

    /// `Alias[name, [params as variables]]`, read from RBS: the type an alias
    /// declaration names inside its own body.
    pub fn declared_alias(&mut self, name: &str) -> Option<TypeId> {
        let params = self.builder.env().type_alias_params(name)?;
        let rbs = self.builder.types_mut();
        let variables: Vec<TypeId> = params
            .iter()
            .map(|&param| rbs.intern(self.rbs_variable, param, &[]))
            .collect();
        let atom = rbs.symbol(name);
        let alias = rbs.intern(self.rbs_alias, atom, &variables);
        Some(self.ty(alias))
    }
}

/// An RBS function's atom and children with its required and optional
/// keywords each sorted by name, along with their parameter names.
fn sorted_keywords(atom: &str, kids: Vec<TypeId>) -> (String, Vec<TypeId>) {
    let shape: Vec<&str> = atom.split('|').collect();
    let count = |text: &str| text.parse::<usize>().expect("parameter count");
    let positionals =
        count(shape[0]) + count(shape[1]) + usize::from(shape[2] == "1") + count(shape[3]);
    let names: Vec<&str> = shape[7].split(',').collect();
    let (required, optional) = (words(shape[4]), words(shape[5]));
    let mut out_kids = kids[..positionals].to_vec();
    let mut out_names = names[..positionals].to_vec();
    let mut offset = positionals;
    let mut keyword_lists = Vec::new();
    for keywords in [required, optional] {
        let mut group: Vec<(&str, &str, TypeId)> = keywords
            .iter()
            .enumerate()
            .map(|(i, &keyword)| (keyword, names[offset + i], kids[offset + i]))
            .collect();
        offset += keywords.len();
        group.sort();
        keyword_lists.push(group.iter().map(|g| g.0).collect::<Vec<_>>().join(","));
        out_names.extend(group.iter().map(|g| g.1));
        out_kids.extend(group.iter().map(|g| g.2));
    }
    out_names.extend(&names[offset..]);
    out_kids.extend(&kids[offset..]);
    let atom = [
        shape[0],
        shape[1],
        shape[2],
        shape[3],
        &keyword_lists[0],
        &keyword_lists[1],
        shape[6],
        &out_names.join(","),
    ]
    .join("|");
    (atom, out_kids)
}

fn words(text: &str) -> Vec<&str> {
    text.split(',').filter(|word| !word.is_empty()).collect()
}

fn kind_name(kind: Rbs) -> &'static str {
    RBS_KINDS
        .iter()
        .find(|(_, k)| *k == kind)
        .map_or("?", |(name, _)| name)
}

#[cfg(test)]
mod tests {
    use super::*;
    use steep_rbs::definition::Entries;
    use steep_rbs::{ast, env::Environment};

    const CORE: &str = "class BasicObject\nend\nclass Object < BasicObject\nend\nclass Module\nend\nclass Class < Module\nend\nclass Integer\nend\nclass String\nend\nclass Array[unchecked out E]\nend\n";

    fn entries(source: &str, types: &mut Types) -> Entries {
        let signatures = [
            ast::read(CORE, types).expect("parse"),
            ast::read(source, types).expect("parse"),
        ];
        let mut environment = Environment::new();
        for signature in &signatures {
            environment.insert(signature);
        }
        let resolved: Vec<_> = signatures
            .iter()
            .map(|signature| environment.resolve(signature, types).expect("resolve"))
            .collect();
        Entries::build(&resolved, types)
    }

    fn method_types(factory: &mut Factory<'_>, class: &str) -> Vec<String> {
        let definition = factory
            .builder
            .build_instance(&class.into())
            .expect("definition");
        let mut rendered = Vec::new();
        for (name, overloads) in definition.method_types() {
            if !name.starts_with('m') {
                continue;
            }
            for overload in overloads {
                let ty = factory.method_type(overload);
                rendered.push(render(&factory.steep, ty));
            }
        }
        rendered
    }

    fn render(steep: &Steep, ty: TypeId) -> String {
        let mut out = String::new();
        steep.canonical(ty, &mut out);
        out
    }

    #[test]
    fn omitted_type_arguments_take_their_defaults() {
        let mut types = Types::new();
        let env = entries(
            "class Box[A, B = Array[A]]\nend\nclass C < BasicObject\n  def m1: () -> Box[String]\nend\n",
            &mut types,
        );
        let mut factory = Factory::new(Builder::new(&env, types));

        let rendered = method_types(&mut factory, "::C");

        assert_eq!(
            rendered,
            ["(MethodType |0 (Function  (Params  (Keywords 0)) (Name::Instance ::Box (Name::Instance ::String) (Name::Instance ::Array (Name::Instance ::String)))))"]
        );
    }

    #[test]
    fn records_rbs_holds_equal_convert_as_the_first_one() {
        let mut types = Types::new();
        let env = entries(
            "class C < BasicObject\n  def m1: () -> { a: Integer, b: String }\n  def m2: () -> { b: String, a: Integer }\nend\n",
            &mut types,
        );
        let mut factory = Factory::new(Builder::new(&env, types));

        let rendered = method_types(&mut factory, "::C");

        assert_eq!(rendered[0], rendered[1]);
    }

    #[test]
    fn optional_aliases_expand_and_partition() {
        let mut types = Types::new();
        let env = entries(
            "type t = (Integer | String)? | false\ntype loop = Array[loop] | loop\n",
            &mut types,
        );
        let mut factory = Factory::new(Builder::new(&env, types));
        let t = factory.declared_alias("::t").expect("t");
        let looping = factory.declared_alias("::loop").expect("loop");

        let expanded = factory.deep_expand_alias(t).unwrap().unwrap();
        let (truthy, falsy) = factory.partition_union(t).unwrap();
        let unwrapped = factory.unwrap_optional(t).unwrap().unwrap();

        assert_eq!(
            render(&factory.steep, expanded),
            "(Union  (Name::Instance ::Integer) (Name::Instance ::String) (Nil ) (Literal b:false))"
        );
        assert_eq!(
            render(&factory.steep, truthy.unwrap()),
            "(Union  (Name::Instance ::Integer) (Name::Instance ::String))"
        );
        assert_eq!(
            render(&factory.steep, falsy.unwrap()),
            "(Union  (Nil ) (Literal b:false))"
        );
        assert_eq!(
            render(&factory.steep, unwrapped),
            "(Union  (Name::Instance ::Integer) (Name::Instance ::String) (Literal b:false))"
        );
        assert_eq!(factory.deep_expand_alias(looping).unwrap(), None);
    }
}
