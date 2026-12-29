//! `Steep::Signature::Validator#validate_one_*` over a project's own
//! signature files. What RBS raises (`RBS::Validator`, and the definition
//! builder as far as type names go) ends the declaration's validation, as
//! `rescue_validation_errors` does; what Steep finds itself (bounds,
//! deprecations, variables against their parents, module self types,
//! parameter defaults) accumulates until then.

use std::cell::RefCell;
use std::rc::Rc;
use steep_types::collections::{HashMap, HashSet};

use steep_rbs::ast::{
    Applied, Decl, Ivar, Located, Location, Member, MethodKind, Namespace, Signature, Site, Spans,
    TypeName, TypeSpans,
};
use steep_rbs::definition::Entries;
use steep_types::{Subst, Symbol, TypeId};

use crate::builder::Builder;
use crate::subtyping::{Constraints, R};

pub use steep_rbs::loading::Problem;
use steep_rbs::loading::NOWHERE;

type Check = Result<(), Problem>;

/// A declaration, with where it and its members are written.
#[derive(Clone, Copy)]
struct At<'s> {
    decl: &'s Decl,
    spans: &'s Spans,
    site: &'s [u32],
}

impl<'s> At<'s> {
    fn site(&self) -> Option<&'s Site> {
        self.spans.sites.get(self.site)
    }

    fn member_site(&self, index: usize) -> Option<&'s Site> {
        let mut path = self.site.to_vec();
        path.push(index as u32);
        self.spans.sites.get(&path)
    }

    fn members(&self) -> &'s [Member] {
        match self.decl {
            Decl::Class { members, .. }
            | Decl::Module { members, .. }
            | Decl::Interface { members, .. } => members,
            _ => &[],
        }
    }

    fn buffer(&self) -> Option<&'s Rc<str>> {
        self.spans.buffer.as_ref()
    }
}

/// A type a site holds, and where its nodes are written.
#[derive(Clone, Copy)]
struct Spanned<'s> {
    ty: TypeId,
    buffer: Option<&'s Rc<str>>,
    spans: Option<&'s TypeSpans>,
}

/// Each class, interface, type alias, constant and global the signatures
/// declare, with every declaration of it.
#[derive(Default)]
struct Index<'s> {
    classes: HashMap<String, Vec<At<'s>>>,
    interfaces: HashMap<String, At<'s>>,
    aliases: HashMap<String, (At<'s>, Option<String>)>,
    class_aliases: HashMap<String, At<'s>>,
    constants: HashMap<String, At<'s>>,
    globals: HashMap<String, At<'s>>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Kind {
    Class,
    Interface,
    Alias,
    ClassAlias,
    Constant,
    Global,
}

/// The site paths of every declaration, kept so `At` can borrow them.
#[derive(Default)]
struct Paths(HashMap<(Vec<u32>, usize), Vec<u32>>);

impl Paths {
    fn collect(&mut self, decls: &[Decl]) {
        for (index, decl) in decls.iter().enumerate() {
            let path = vec![index as u32];
            self.nested(decl, &path);
            self.0.insert((Vec::new(), index), path);
        }
    }

    fn nested(&mut self, decl: &Decl, site: &[u32]) {
        let members = match decl {
            Decl::Class { members, .. }
            | Decl::Module { members, .. }
            | Decl::Interface { members, .. } => members,
            _ => return,
        };
        for (index, member) in members.iter().enumerate() {
            if let Member::Decl(nested) = member {
                let mut path = site.to_vec();
                path.push(index as u32);
                self.nested(nested, &path);
                self.0.insert((site.to_vec(), index), path);
            }
        }
    }

    fn get(&self, site: &[u32], index: usize) -> &[u32] {
        &self.0[&(site.to_vec(), index)]
    }
}

struct Indexer<'s, 't> {
    types: &'t steep_types::Types,
    index: Index<'s>,
    declared: Vec<(Kind, String)>,
}

impl<'s> Indexer<'s, '_> {
    /// `module` is the innermost class or module `decl` is written in.
    fn decl(
        &mut self,
        decl: &'s Decl,
        spans: &'s Spans,
        site: &'s [u32],
        paths: &'s Paths,
        module: Option<&str>,
        namespace: &Namespace,
    ) {
        let at = At { decl, spans, site };
        let name = |n: &TypeName| n.with_prefix(namespace).render(self.types);
        let inner_namespace = match decl {
            Decl::Class { name: n, .. } | Decl::Module { name: n, .. } => {
                n.with_prefix(namespace).to_namespace()
            }
            _ => namespace.clone(),
        };
        let (kind, key) = match decl {
            Decl::Class { name: n, .. } | Decl::Module { name: n, .. } => {
                let key = name(n);
                self.index.classes.entry(key.clone()).or_default().push(at);
                (Kind::Class, key)
            }
            Decl::Interface { name: n, .. } => {
                let key = name(n);
                self.index.interfaces.entry(key.clone()).or_insert(at);
                (Kind::Interface, key)
            }
            Decl::TypeAlias { name: n, .. } => {
                let key = name(n);
                let module = module.map(str::to_string);
                self.index
                    .aliases
                    .entry(key.clone())
                    .or_insert((at, module));
                (Kind::Alias, key)
            }
            Decl::ClassAlias { new_name: n, .. } | Decl::ModuleAlias { new_name: n, .. } => {
                let key = name(n);
                self.index.class_aliases.entry(key.clone()).or_insert(at);
                (Kind::ClassAlias, key)
            }
            Decl::Constant { name: n, .. } => {
                let key = name(n);
                self.index.constants.entry(key.clone()).or_insert(at);
                (Kind::Constant, key)
            }
            Decl::Global { name: n, .. } => {
                let key = self.types.text(*n).to_string();
                self.index.globals.entry(key.clone()).or_insert(at);
                (Kind::Global, key)
            }
        };
        let inner = matches!(decl, Decl::Class { .. } | Decl::Module { .. }).then(|| key.clone());
        self.declared.push((kind, key));
        for (index, member) in at.members().iter().enumerate() {
            if let Member::Decl(nested) = member {
                let path = paths.get(site, index);
                self.decl(
                    nested,
                    spans,
                    path,
                    paths,
                    inner.as_deref().or(module),
                    &inner_namespace,
                );
            }
        }
    }
}

/// The diagnostics of each signature file in `own`, as `steep check`
/// reports them: everything the files declare, validated over every
/// declaration the environment's `signatures` hold.
pub fn validate(
    signatures: &[&Signature],
    own: &[usize],
    builder: &mut Builder,
) -> Vec<Vec<Problem>> {
    let paths: Vec<Paths> = signatures
        .iter()
        .map(|signature| {
            let mut paths = Paths::default();
            paths.collect(&signature.decls);
            paths
        })
        .collect();
    let mut indexer = Indexer {
        types: builder.factory.builder.types(),
        index: Index::default(),
        declared: Vec::new(),
    };
    let mut declared_by = Vec::new();
    for (signature, paths) in signatures.iter().zip(&paths) {
        for index in 0..signature.decls.len() {
            let site = paths.get(&[], index);
            indexer.decl(
                &signature.decls[index],
                &signature.spans,
                site,
                paths,
                None,
                &Namespace::root(),
            );
        }
        declared_by.push(std::mem::take(&mut indexer.declared));
    }
    let index = indexer.index;
    let mut validator = Validator {
        b: builder,
        index,
        found: Vec::new(),
        context: Vec::new(),
        acyclic: HashSet::default(),
    };
    let mut results: HashMap<(Kind, String), Vec<Problem>> = HashMap::default();
    own.iter()
        .map(|&file| {
            let buffer = signatures[file].spans.buffer.clone();
            let mut seen = HashSet::default();
            let mut problems = Vec::new();
            for key in &declared_by[file] {
                if !seen.insert(key.clone()) {
                    continue;
                }
                let found = results
                    .entry(key.clone())
                    .or_insert_with(|| validator.run(key.0, &key.1));
                problems.extend(
                    found
                        .iter()
                        .filter(|problem| Some(&problem.buffer) == buffer.as_ref())
                        .cloned(),
                );
            }
            problems
        })
        .collect()
}

/// `self_type`, `class_type` and `instance_type` of `push_context`, as
/// Steep types.
#[derive(Clone, Copy, Default)]
struct Frame {
    self_type: Option<TypeId>,
    class_type: Option<TypeId>,
    instance_type: Option<TypeId>,
}

struct Validator<'s, 'b, 'a> {
    b: &'b mut Builder<'a>,
    index: Index<'s>,
    /// What Steep found so far in the declaration being validated.
    found: Vec<Problem>,
    context: Vec<Frame>,
    /// The classes and modules whose ancestors hold no cycle.
    acyclic: HashSet<String>,
}

fn absolute(name: &str) -> String {
    if name.starts_with("::") {
        name.to_string()
    } else {
        format!("::{name}")
    }
}

fn error(
    buffer: Option<&Rc<str>>,
    location: Location,
    code: &'static str,
    message: String,
) -> Problem {
    Problem::error(buffer, location, code, message)
}

fn unknown(buffer: Option<&Rc<str>>, location: Location, name: &str) -> Problem {
    Problem::unknown(buffer, location, name)
}

fn located_at(located: Option<&Located>, path: &[u32]) -> Location {
    located
        .and_then(|located| located.iter().find(|(at, _)| at == path))
        .map_or(NOWHERE, |(_, location)| *location)
}

fn with_detail(header: String, detail: Option<String>) -> String {
    match detail {
        Some(detail) => format!("{header}\n{detail}"),
        None => header,
    }
}

impl<'s> Validator<'s, '_, '_> {
    fn run(&mut self, kind: Kind, name: &str) -> Vec<Problem> {
        self.found.clear();
        self.context.clear();
        let depth = self.b.bounds_depth(0);
        let result = match kind {
            Kind::Class => self.class(name),
            Kind::Interface => self.interface(self.index.interfaces[name]),
            Kind::Alias => {
                let (at, module) = self.index.aliases[name].clone();
                self.alias(name, at, module.as_deref())
            }
            Kind::ClassAlias => self.class_alias(self.index.class_aliases[name]),
            Kind::Constant => self.constant(name, self.index.constants[name]),
            Kind::Global => {
                let at = self.index.globals[name];
                match at.decl {
                    Decl::Global { ty, .. } => {
                        let spanned = self.spanned(at.site(), 0, *ty, at);
                        self.validate_type(spanned)
                    }
                    _ => Ok(()),
                }
            }
        };
        self.b.truncate_bounds(0, depth);
        let mut found = std::mem::take(&mut self.found);
        if let Err(problem) = result {
            found.push(problem);
        }
        found
    }

    fn env(&self) -> &Entries {
        self.b.factory.builder.env()
    }

    fn rbs_kind(&self, ty: TypeId) -> String {
        let types = self.b.factory.builder.types();
        types.text(types.node(ty).kind).to_string()
    }

    fn rbs_atom(&self, ty: TypeId) -> String {
        let types = self.b.factory.builder.types();
        types.text(types.node(ty).atom).to_string()
    }

    fn rbs_kids(&self, ty: TypeId) -> Vec<TypeId> {
        self.b.factory.builder.types().node(ty).kids.to_vec()
    }

    fn spanned(&self, site: Option<&'s Site>, index: usize, ty: TypeId, at: At<'s>) -> Spanned<'s> {
        Spanned {
            ty,
            buffer: at.buffer(),
            spans: site.and_then(|site| site.types.get(index)),
        }
    }

    fn kid(&self, spanned: Spanned<'s>, index: usize) -> Spanned<'s> {
        Spanned {
            ty: self.rbs_kids(spanned.ty)[index],
            ..spanned
        }
    }

    fn location(&self, spanned: Spanned<'s>, path: &[u32]) -> Location {
        located_at(spanned.spans.map(|s| &s.nodes), path)
    }

    fn name_location(&self, spanned: Spanned<'s>, path: &[u32]) -> Location {
        located_at(spanned.spans.map(|s| &s.names), path)
    }

    fn to_s(&self, ty: TypeId) -> String {
        crate::type_text::to_s(&self.b.factory.steep, ty)
    }

    fn steep(&mut self, rbs: TypeId) -> TypeId {
        self.b.factory.ty(rbs)
    }

    fn symbol(&mut self, rbs_symbol: Symbol) -> Symbol {
        let text = self.b.factory.builder.types().text(rbs_symbol).to_string();
        self.b.factory.steep.types.symbol(&text)
    }

    /// `checker.check(relation, ...)` under the innermost frame, or the
    /// special types `frame` names.
    fn relation(&mut self, sub: TypeId, sup: TypeId, frame: Frame) -> Option<R> {
        let any = self.b.factory.steep.base(self.b.factory.steep.k.any);
        let constraints = Rc::new(RefCell::new(Constraints::default()));
        let result = self.b.check(
            0,
            sub,
            sup,
            constraints,
            frame.self_type.unwrap_or(any),
            frame.instance_type.unwrap_or(any),
            frame.class_type.unwrap_or(any),
        );
        result.ok().filter(R::failure)
    }

    fn frame(&self) -> Frame {
        self.context.last().copied().unwrap_or_default()
    }

    fn detail(&mut self, result: &R) -> Option<String> {
        crate::diagnostics::forwarding_detail_lines(&mut self.b.factory.steep, result)
    }

    /// `push_variable_bounds` of the parameters `params` (RBS `TypeParam`s).
    fn bounds_of(&mut self, params: &[TypeId]) -> Vec<(Symbol, Option<TypeId>)> {
        params
            .iter()
            .map(|&param| {
                let atom = self.rbs_atom(param);
                let name = atom.split('|').next().unwrap_or("").to_string();
                let upper = self.upper_of(param).map(|upper| self.steep(upper));
                (self.b.factory.steep.types.symbol(&name), upper)
            })
            .collect()
    }

    fn upper_of(&self, param: TypeId) -> Option<TypeId> {
        let atom = self.rbs_atom(param);
        let bounds = atom.rsplit('|').next().unwrap_or("000");
        (bounds.as_bytes().first() == Some(&b'1')).then(|| self.rbs_kids(param)[0])
    }

    fn default_of(&self, param: TypeId) -> Option<TypeId> {
        let atom = self.rbs_atom(param);
        let bounds = atom.rsplit('|').next().unwrap_or("000");
        let kids = self.rbs_kids(param);
        (bounds.as_bytes().get(2) == Some(&b'1')).then(|| kids[kids.len() - 1])
    }

    fn deprecation(&self, name: &str) -> Option<Option<String>> {
        let annotations = self.env().constant_annotations(name)?;
        crate::diagnostics::deprecated(annotations.iter().map(String::as_str))
    }

    /// `validate_type_name_deprecation`.
    fn deprecated_name(&mut self, name: &str, buffer: Option<&Rc<str>>, location: Location) {
        let Some(normalized) = self.env().normalized_type_name(name) else {
            return;
        };
        if let Some(message) = self.deprecation(&normalized) {
            let header = format!("Type `{normalized}` is deprecated");
            self.found.push(Problem {
                buffer: buffer.cloned().unwrap_or_else(|| Rc::from("-")),
                location,
                severity: "WARNING",
                code: "RBS::DeprecatedTypeName",
                message: match message {
                    Some(message) => format!("{header}: {message}"),
                    None => header,
                },
            });
        }
    }

    /// `DefinitionBuilder#ensure_namespace!`.
    fn namespace(&self, name: &str, at: At<'s>) -> Check {
        let mut namespace = name;
        while let Some(index) = namespace.rfind("::") {
            namespace = &namespace[..index];
            if namespace.is_empty() {
                break;
            }
            if !self.env().is_type_name(namespace) {
                let location = at.site().map_or(NOWHERE, |site| site.location);
                return Err(unknown(at.buffer(), location, namespace));
            }
        }
        Ok(())
    }

    fn param_count(&self, normalized: &str) -> (usize, usize) {
        let params = self.env().type_params(normalized).unwrap_or(&[]);
        let min = params.iter().filter(|p| !p.has_default()).count();
        (min, params.len())
    }

    /// `InvalidTypeApplicationError.check!`.
    fn arity(
        &self,
        name: &str,
        normalized: &str,
        args: usize,
        buffer: Option<&Rc<str>>,
        location: Location,
    ) -> Check {
        let (min, max) = self.param_count(normalized);
        if min <= args && args <= max {
            return Ok(());
        }
        let message = if max == 0 {
            format!("Type `{name}` is not generic but used as a generic type with {args} arguments")
        } else if args == 0 {
            format!("Type `{name}` is generic but used as a non generic type")
        } else {
            format!("Type `{name}` expects {max} arguments, but {args} arguments are given")
        };
        Err(error(
            buffer,
            location,
            "RBS::InvalidTypeApplication",
            message,
        ))
    }

    /// `Signature::Validator#validate_type`: `RBS::Validator#validate_type`,
    /// then `validate_type_0`.
    fn validate_type(&mut self, spanned: Spanned<'s>) -> Check {
        self.rbs_validate_type(spanned, &mut Vec::new())?;
        self.validate_type_0(spanned, &mut Vec::new());
        Ok(())
    }

    /// `RBS::Validator#validate_type`: each name written exists, applied to
    /// as many arguments as it takes.
    fn rbs_validate_type(&mut self, spanned: Spanned<'s>, path: &mut Vec<u32>) -> Check {
        let kind = self.rbs_kind(spanned.ty);
        if matches!(
            kind.as_str(),
            "ClassInstance" | "Interface" | "Alias" | "ClassSingleton"
        ) {
            let name = self.rbs_atom(spanned.ty);
            let location = self.location(spanned, path);
            let Some(normalized) = self.env().normalized_type_name(&name) else {
                return Err(unknown(spanned.buffer, location, &absolute(&name)));
            };
            if kind != "ClassSingleton" {
                let args = self.rbs_kids(spanned.ty).len();
                self.arity(&name, &normalized, args, spanned.buffer, location)?;
            }
        }
        for index in 0..self.rbs_kids(spanned.ty).len() {
            path.push(index as u32);
            let result = self.rbs_validate_type(self.kid(spanned, index), path);
            path.pop();
            result?;
        }
        Ok(())
    }

    /// `validate_type_0`: each application within its parameters' upper
    /// bounds, and no deprecated name.
    fn validate_type_0(&mut self, spanned: Spanned<'s>, path: &mut Vec<u32>) {
        let kind = self.rbs_kind(spanned.ty);
        let kids = self.rbs_kids(spanned.ty);
        if matches!(kind.as_str(), "ClassInstance" | "Interface" | "Alias") && !kids.is_empty() {
            let name = self.rbs_atom(spanned.ty);
            let location = self.location(spanned, path);
            let normalized = self
                .env()
                .normalized_type_name(&name)
                .unwrap_or(name.clone());
            self.application(&normalized, &kids, spanned.buffer, location);
        }
        if matches!(
            kind.as_str(),
            "ClassInstance" | "Interface" | "Alias" | "ClassSingleton"
        ) {
            let name = self.rbs_atom(spanned.ty);
            let location = self.name_location(spanned, path);
            self.deprecated_name(&name, spanned.buffer, location);
        }
        for index in 0..kids.len() {
            path.push(index as u32);
            self.validate_type_0(self.kid(spanned, index), path);
            path.pop();
        }
    }

    /// `validate_type_application_constraints` of `name` applied to the
    /// RBS types `args`.
    fn application(
        &mut self,
        name: &str,
        args: &[TypeId],
        buffer: Option<&Rc<str>>,
        location: Location,
    ) {
        let Some(params) = self.env().type_params(name).map(<[_]>::to_vec) else {
            return;
        };
        if params.is_empty() || params.len() != args.len() {
            return;
        }
        let args: Vec<TypeId> = args.iter().map(|&arg| self.steep(arg)).collect();
        let mut subst = Subst::default();
        for (param, &arg) in params.iter().zip(&args) {
            let symbol = self.symbol(param.name());
            subst.add(symbol, arg);
        }
        for (param, &arg) in params.iter().zip(&args) {
            let Some(upper) = param.upper_bound() else {
                continue;
            };
            let upper = self.steep(upper);
            let upper = self.b.factory.steep.subst(upper, &subst);
            let frame = self.frame();
            if let Some(result) = self.relation(arg, upper, frame) {
                let header = format!(
                    "Type application of `{name}` doesn't satisfy the constraints: {} <: {}",
                    self.to_s(arg),
                    self.to_s(upper)
                );
                let detail = self.detail(&result);
                self.found.push(error(
                    buffer,
                    location,
                    "RBS::UnsatisfiableTypeApplication",
                    with_detail(header, detail),
                ));
            }
        }
    }

    /// `MethodType#each_type`, each validated under the method's own
    /// parameter bounds.
    fn validate_method_type(&mut self, spanned: Spanned<'s>) -> Check {
        let kids = self.rbs_kids(spanned.ty);
        let (function, block) = self.method_type_parts(spanned.ty);
        let bounds = self.bounds_of(&kids[..function]);
        self.b.push_bounds(0, bounds);
        let result = self.method_type_each(spanned, function, block);
        self.b.pop_bounds(0);
        result
    }

    fn method_type_each(
        &mut self,
        spanned: Spanned<'s>,
        function: usize,
        block: Option<usize>,
    ) -> Check {
        let mut each = Vec::new();
        let function_spanned = self.kid(spanned, function);
        for index in 0..self.rbs_kids(function_spanned.ty).len() {
            each.push((
                self.kid(function_spanned, index),
                vec![function as u32, index as u32],
            ));
        }
        if let Some(block) = block {
            let block_spanned = self.kid(spanned, block);
            let block_function = self.kid(block_spanned, 0);
            for index in 0..self.rbs_kids(block_function.ty).len() {
                each.push((
                    self.kid(block_function, index),
                    vec![block as u32, 0, index as u32],
                ));
            }
            if self.rbs_kids(block_spanned.ty).len() > 1 {
                each.push((self.kid(block_spanned, 1), vec![block as u32, 1]));
            }
        }
        for (ty, mut path) in each {
            self.rbs_validate_type(ty, &mut path.clone())?;
            self.validate_type_0(ty, &mut path);
        }
        Ok(())
    }

    /// A method type's function and block, by child index.
    fn method_type_parts(&self, ty: TypeId) -> (usize, Option<usize>) {
        let atom = self.rbs_atom(ty);
        let (names, block) = atom.rsplit_once('|').unwrap_or((&atom, "0"));
        let params = names.split(',').filter(|name| !name.is_empty()).count();
        (params, (block == "1").then_some(params + 1))
    }

    /// `VarianceCalculator#type`, as far as it raises `NoTypeFoundError`
    /// for a name as written.
    fn variance_type(&self, spanned: Spanned<'s>, path: &mut Vec<u32>) -> Check {
        let kids = self.rbs_kids(spanned.ty).len();
        let range = match self.rbs_kind(spanned.ty).as_str() {
            "ClassInstance" | "Interface" | "Alias" => {
                let name = self.rbs_atom(spanned.ty);
                let Some(normalized) = self.env().normalized_type_name(&name) else {
                    let location = self.location(spanned, path);
                    return Err(unknown(spanned.buffer, location, &name));
                };
                let params = self.env().type_params(&normalized).map_or(0, <[_]>::len);
                0..kids.min(params)
            }
            "Proc" => {
                path.push(0);
                let result = self.variance_function(self.kid(spanned, 0), path);
                path.pop();
                return result;
            }
            _ => 0..kids,
        };
        for index in range {
            path.push(index as u32);
            let result = self.variance_type(self.kid(spanned, index), path);
            path.pop();
            result?;
        }
        Ok(())
    }

    fn variance_function(&self, function: Spanned<'s>, path: &mut Vec<u32>) -> Check {
        for index in 0..self.rbs_kids(function.ty).len() {
            path.push(index as u32);
            let result = self.variance_type(self.kid(function, index), path);
            path.pop();
            result?;
        }
        Ok(())
    }

    /// `VarianceCalculator#in_method_type`.
    fn variance_method_type(&self, spanned: Spanned<'s>) -> Check {
        let (function, block) = self.method_type_parts(spanned.ty);
        self.variance_function(self.kid(spanned, function), &mut vec![function as u32])?;
        if let Some(block) = block {
            let block_spanned = self.kid(spanned, block);
            self.variance_function(self.kid(block_spanned, 0), &mut vec![block as u32, 0])?;
        }
        Ok(())
    }

    /// The arguments an ancestor's site writes, from its `first` type on.
    fn args(&self, ancestor: &Ancestor<'s>) -> Vec<Spanned<'s>> {
        ancestor
            .applied
            .args
            .iter()
            .enumerate()
            .map(|(index, &ty)| {
                self.spanned(ancestor.site, ancestor.first + index, ty, ancestor.at)
            })
            .collect()
    }

    fn class(&mut self, name: &str) -> Check {
        let decls = self.index.classes[name].clone();
        let primary = *decls
            .iter()
            .find(|at| {
                matches!(
                    at.decl,
                    Decl::Class {
                        super_class: Some(_),
                        ..
                    }
                )
            })
            .unwrap_or(&decls[0]);

        if self.deprecation(name).is_some() {
            for at in &decls {
                let (Decl::Class { annotations, .. } | Decl::Module { annotations, .. }) = at.decl
                else {
                    continue;
                };
                if crate::diagnostics::deprecated(annotations.iter().map(String::as_str)).is_none()
                {
                    let location = at.site().and_then(|site| site.name).unwrap_or(NOWHERE);
                    self.deprecated_name(name, at.buffer(), location);
                }
            }
        }

        self.namespace(name, primary)?;
        self.recursive_ancestors(name)?;
        let (instance, extended) = ancestors(&decls, primary);
        for ancestor in instance
            .iter()
            .filter(|a| matches!(a.source, Source::Include | Source::Prepend))
        {
            self.ancestor_arity(ancestor)?;
        }
        let built = self.b.factory.builder.build_instance(&Rc::from(name)).err();
        if let Some(error) = built.as_deref().filter(|e| e.starts_with("Duplicated")) {
            return Err(self.builder_problem(error));
        }
        for ancestor in &instance {
            let applied_name = ancestor.applied.name.render(self.b.factory.builder.types());
            if let Some(normalized) = self.env().normalized_type_name(&applied_name) {
                let params = self.env().type_params(&normalized).map_or(0, <[_]>::len);
                for spanned in self.args(ancestor).into_iter().take(params) {
                    self.variance_type(spanned, &mut Vec::new())?;
                }
            }
        }
        for at in &decls {
            for (index, member) in at.members().iter().enumerate() {
                let site = at.member_site(index);
                match member {
                    Member::Def {
                        kind: MethodKind::Instance | MethodKind::SingletonInstance,
                        name,
                        overloads,
                        ..
                    } if self.b.factory.builder.types().text(*name) != "initialize" => {
                        for (i, &overload) in overloads.iter().enumerate() {
                            self.variance_method_type(self.spanned(site, i, overload, *at))?;
                        }
                    }
                    Member::Attr {
                        singleton: false,
                        ty,
                        ..
                    } => {
                        self.variance_type(self.spanned(site, 0, *ty, *at), &mut Vec::new())?;
                    }
                    _ => {}
                }
            }
        }
        if let Some(error) = built {
            return Err(self.builder_problem(&error));
        }
        self.variable_duplicates(name, &decls, false)?;

        let params = match primary.decl {
            Decl::Class { params, .. } | Decl::Module { params, .. } => params.clone(),
            _ => Vec::new(),
        };
        let param_names: Vec<String> = params
            .iter()
            .map(|&param| {
                self.rbs_atom(param)
                    .split('|')
                    .next()
                    .unwrap_or("")
                    .to_string()
            })
            .collect();
        let steep = &mut self.b.factory.steep;
        let vars: Vec<TypeId> = param_names
            .iter()
            .map(|name| steep.intern(steep.k.var, name, &[]))
            .collect();
        let any = steep.base(steep.k.any);
        let untyped: Vec<TypeId> = params.iter().map(|_| any).collect();
        let self_type = steep.intern(steep.k.name_instance, name, &vars);
        let instance_type = steep.intern(steep.k.name_instance, name, &untyped);
        let class_type = steep.intern(steep.k.singleton, name, &[]);

        self.context.push(Frame {
            self_type: Some(self_type),
            class_type: Some(class_type),
            instance_type: Some(instance_type),
        });
        let bounds = self.bounds_of(&params);
        self.b.push_bounds(0, bounds);
        self.parent_variables(name, &decls, &instance);
        self.mixin_constraints(name, &decls, &instance, self_type, false);
        for ancestor in &instance {
            if !ancestor.applied.args.is_empty() {
                self.ancestor_application(ancestor);
                for spanned in self.args(ancestor) {
                    self.validate_type(spanned)?;
                }
            }
            let ancestor_name = ancestor.applied.name.render(self.b.factory.builder.types());
            let location = ancestor.location.unwrap_or(NOWHERE);
            self.deprecated_name(&ancestor_name, ancestor.at.buffer(), location);
        }
        self.members(&decls, false)?;
        self.b.pop_bounds(0);
        self.context.pop();

        for ancestor in &extended {
            self.ancestor_arity(ancestor)?;
        }
        if let Err(error) = self.b.factory.builder.build_singleton(&Rc::from(name)) {
            return Err(self.builder_problem(&error));
        }
        self.variable_duplicates(name, &decls, true)?;
        self.context.push(Frame {
            self_type: Some(class_type),
            class_type: Some(class_type),
            instance_type: Some(instance_type),
        });
        self.class_variables(name, &decls, &instance);
        self.mixin_constraints(name, &decls, &extended, class_type, true);
        for ancestor in &extended {
            if !ancestor.applied.args.is_empty() {
                self.ancestor_application(ancestor);
                for spanned in self.args(ancestor) {
                    self.validate_type(spanned)?;
                }
            }
        }
        self.members(&decls, true)?;
        self.context.pop();

        self.type_params(primary, &params)
    }

    /// `InvalidTypeApplicationError.check2!` of an ancestor.
    fn ancestor_arity(&self, ancestor: &Ancestor<'s>) -> Check {
        let name = ancestor.applied.name.render(self.b.factory.builder.types());
        let Some(normalized) = self.env().normalized_type_name(&name) else {
            return Ok(());
        };
        let location = ancestor.location.unwrap_or(NOWHERE);
        self.arity(
            &name,
            &normalized,
            ancestor.applied.args.len(),
            ancestor.at.buffer(),
            location,
        )
    }

    /// `validate_type_application_constraints` of an ancestor.
    fn ancestor_application(&mut self, ancestor: &Ancestor<'s>) {
        let name = ancestor.applied.name.render(self.b.factory.builder.types());
        let Some(normalized) = self.env().normalized_type_name(&name) else {
            return;
        };
        let location = ancestor.location.unwrap_or(NOWHERE);
        self.application(
            &normalized,
            &ancestor.applied.args,
            ancestor.at.buffer(),
            location,
        );
    }

    /// `InstanceVariableTypeError`: each instance variable the class writes
    /// whose type is not its parent's, in either direction.
    fn parent_variables(&mut self, name: &str, decls: &[At<'s>], instance: &[Ancestor<'s>]) {
        for at in decls {
            for (index, member) in at.members().iter().enumerate() {
                let (ivar, ty) = match member {
                    Member::InstanceVariable { name, ty } => {
                        (self.b.factory.builder.types().text(*name).to_string(), *ty)
                    }
                    Member::Attr {
                        singleton: false,
                        name,
                        ivar,
                        ty,
                        ..
                    } => match ivar {
                        Ivar::Default => (
                            format!("@{}", self.b.factory.builder.types().text(*name)),
                            *ty,
                        ),
                        Ivar::Named(ivar) => (ivar.clone(), *ty),
                        Ivar::None => continue,
                    },
                    _ => continue,
                };
                let Some(parent) = self.parent_variable(name, instance, &ivar, false) else {
                    continue;
                };
                let site = at.member_site(index);
                let spanned = self.spanned(site, 0, ty, *at);
                let var_type = self.steep(ty);
                let parent_type = self.steep(parent);
                let none = Frame::default();
                let differs = self.relation(var_type, parent_type, none).is_some()
                    || self.relation(parent_type, var_type, none).is_some();
                if differs {
                    let message = format!(
                        "Instance variable cannot have different type with parents: {} <=> {}",
                        self.to_s(var_type),
                        self.to_s(parent_type)
                    );
                    let location = self.location(spanned, &[]);
                    self.found.push(error(
                        at.buffer(),
                        location,
                        "RBS::InstanceVariableTypeError",
                        message,
                    ));
                }
            }
        }
    }

    /// The variable `var` of the class's ancestors, as the definition
    /// builder makes it the parent of the class's own: the super class's,
    /// then each included module's over it.
    fn parent_variable(
        &mut self,
        name: &str,
        instance: &[Ancestor<'s>],
        var: &str,
        class: bool,
    ) -> Option<TypeId> {
        let mut parent = None;
        for ancestor in instance {
            if !matches!(ancestor.source, Source::Super | Source::Include) {
                continue;
            }
            let ancestor_name = ancestor.applied.name.render(self.b.factory.builder.types());
            let Some(normalized) = self.env().normalize_module_name(&ancestor_name) else {
                continue;
            };
            if normalized == name {
                continue;
            }
            let Ok(definition) = self
                .b
                .factory
                .builder
                .build_instance(&Rc::from(normalized.as_str()))
            else {
                continue;
            };
            let found = if class {
                definition.class_variable(var).map(|(ty, _)| ty)
            } else {
                definition.instance_variable(var).map(|(ty, _)| ty)
            };
            if found.is_some() {
                parent = found;
            }
        }
        parent
    }

    /// `ClassVariableDuplicationError`: a class variable the class writes
    /// that an ancestor declares too.
    fn class_variables(&mut self, name: &str, decls: &[At<'s>], instance: &[Ancestor<'s>]) {
        for at in decls {
            for (index, member) in at.members().iter().enumerate() {
                let Member::ClassVariable { name: var, .. } = member else {
                    continue;
                };
                let var = self.b.factory.builder.types().text(*var).to_string();
                let mut declared_in = None;
                for ancestor in instance {
                    if !matches!(ancestor.source, Source::Super | Source::Include) {
                        continue;
                    }
                    let ancestor_name =
                        ancestor.applied.name.render(self.b.factory.builder.types());
                    let Some(normalized) = self.env().normalize_module_name(&ancestor_name) else {
                        continue;
                    };
                    let Ok(definition) = self
                        .b
                        .factory
                        .builder
                        .build_instance(&Rc::from(normalized.as_str()))
                    else {
                        continue;
                    };
                    if let Some((_, owner)) = definition.class_variable(&var) {
                        declared_in = Some(owner.to_string());
                    }
                }
                let Some(other) = declared_in.filter(|other| other != name) else {
                    continue;
                };
                let location = at
                    .member_site(index)
                    .and_then(|site| site.name)
                    .unwrap_or(NOWHERE);
                self.found.push(error(
                    at.buffer(),
                    location,
                    "RBS::ClassVariableDuplicationError",
                    format!("Class variable definition `{var}` in `{name}` may be overtaken by `{other}`"),
                ));
            }
        }
    }

    /// `mixin_constraints`: the class, with its own self types, against the
    /// self types of each module it includes (or extends).
    fn mixin_constraints(
        &mut self,
        name: &str,
        decls: &[At<'s>],
        mixins: &[Ancestor<'s>],
        self_type: TypeId,
        singleton: bool,
    ) {
        let mut sub = self_type;
        if !singleton {
            let own: Vec<(String, Vec<TypeId>)> = decls
                .iter()
                .flat_map(|at| match at.decl {
                    Decl::Module { self_types, .. } => self_types.clone(),
                    _ => Vec::new(),
                })
                .map(|applied| {
                    (
                        applied.name.render(self.b.factory.builder.types()),
                        applied.args,
                    )
                })
                .collect();
            if !own.is_empty() {
                let mut types: Vec<TypeId> = own
                    .into_iter()
                    .map(|(name, args)| self.ancestor_type(&name, &args))
                    .collect();
                types.push(self_type);
                sub = self.b.factory.steep.intersection(&types);
            }
        }
        for mixin in mixins {
            if !matches!(mixin.source, Source::Include | Source::Extend) {
                continue;
            }
            let mixin_name = mixin.applied.name.render(self.b.factory.builder.types());
            let Some(module) = self.env().normalize_module_name(&mixin_name) else {
                continue;
            };
            let mut constraints = self.env().module_self_types(&module);
            let mut seen = HashSet::default();
            constraints.retain(|(name, args)| seen.insert((name.clone(), args.clone())));
            if constraints.is_empty() {
                continue;
            }
            let params = self
                .env()
                .type_params(&module)
                .map(<[_]>::to_vec)
                .unwrap_or_default();
            let args: Vec<TypeId> = mixin
                .applied
                .args
                .iter()
                .map(|&arg| self.steep(arg))
                .collect();
            let mut subst = Subst::default();
            for (param, &arg) in params.iter().zip(&args) {
                let symbol = self.symbol(param.name());
                subst.add(symbol, arg);
            }
            for (constraint, constraint_args) in constraints {
                let sup = self.ancestor_type(&constraint, &constraint_args);
                let sup = self.b.factory.steep.subst(sup, &subst);
                let steep = &mut self.b.factory.steep;
                let frame = Frame {
                    self_type: Some(steep.base(steep.k.self_type)),
                    instance_type: Some(steep.base(steep.k.instance)),
                    class_type: Some(steep.base(steep.k.class)),
                };
                if let Some(result) = self.relation(sub, sup, frame) {
                    let header = format!(
                        "Module self type constraint in type `{name}` doesn't satisfy: `{} <: {}`",
                        self.to_s(sub),
                        self.to_s(sup)
                    );
                    let detail = self.detail(&result);
                    self.found.push(error(
                        mixin.at.buffer(),
                        mixin.location.unwrap_or(NOWHERE),
                        "RBS::ModuleSelfTypeError",
                        with_detail(header, detail),
                    ));
                }
            }
        }
    }

    /// `ancestor_to_type` of an ancestor as the ancestor builder keeps it,
    /// its arguments normalized against the parameters' defaults.
    fn ancestor_type(&mut self, name: &str, args: &[TypeId]) -> TypeId {
        let kind = if name
            .rsplit("::")
            .next()
            .is_some_and(|last| last.starts_with('_'))
        {
            "Interface"
        } else {
            "ClassInstance"
        };
        let types = self.b.factory.builder.types_mut();
        let (kind, atom) = (types.symbol(kind), types.symbol(name));
        let rbs = types.intern(kind, atom, args);
        self.steep(rbs)
    }

    /// `validate_definition_type` of the instance or the singleton
    /// definition: the types of the methods and variables the class's own
    /// declarations write.
    fn members(&mut self, decls: &[At<'s>], singleton: bool) -> Check {
        for at in decls {
            for (index, member) in at.members().iter().enumerate() {
                let site = at.member_site(index);
                match member {
                    Member::Def {
                        kind, overloads, ..
                    } => {
                        let applies = match kind {
                            MethodKind::Instance => !singleton,
                            MethodKind::Singleton => singleton,
                            MethodKind::SingletonInstance => true,
                        };
                        if applies {
                            for (i, &overload) in overloads.iter().enumerate() {
                                self.validate_method_type(self.spanned(site, i, overload, *at))?;
                            }
                        }
                    }
                    Member::Attr {
                        singleton: s, ty, ..
                    } if *s == singleton => {
                        self.validate_type(self.spanned(site, 0, *ty, *at))?;
                    }
                    _ => {}
                }
            }
        }
        for at in decls {
            for (index, member) in at.members().iter().enumerate() {
                let site = at.member_site(index);
                let ty = match member {
                    Member::InstanceVariable { ty, .. } if !singleton => *ty,
                    Member::ClassInstanceVariable { ty, .. } if singleton => *ty,
                    Member::ClassVariable { ty, .. } => *ty,
                    _ => continue,
                };
                self.validate_type(self.spanned(site, 0, ty, *at))?;
            }
        }
        Ok(())
    }

    /// `validate_type_params`.
    fn type_params(&mut self, at: At<'s>, params: &[TypeId]) -> Check {
        let site = at.site();
        let optional: Vec<String> = params
            .iter()
            .filter(|&&param| self.default_of(param).is_some())
            .map(|&param| {
                self.rbs_atom(param)
                    .split('|')
                    .next()
                    .unwrap_or("")
                    .to_string()
            })
            .collect();
        for (index, &param) in params.iter().enumerate() {
            let Some(default) = self.default_of(param) else {
                continue;
            };
            let mut free = Vec::new();
            self.free_variables(default, &mut free);
            if free.iter().any(|var| optional.contains(var)) {
                let name = self
                    .rbs_atom(param)
                    .split('|')
                    .next()
                    .unwrap_or("")
                    .to_string();
                let path = [self.rbs_kids(param).len() as u32 - 1];
                let location = self.location(self.spanned(site, index, param, at), &path);
                self.found.push(error(
                    at.buffer(),
                    location,
                    "RBS::TypeParamDefaultReferenceError",
                    format!(
                        "The default type of `{name}` cannot depend on optional type parameters"
                    ),
                ));
            }
        }
        let bounds = self.bounds_of(params);
        self.b.push_bounds(0, bounds);
        let result = self.type_param_bounds(at, params);
        self.b.pop_bounds(0);
        result
    }

    fn type_param_bounds(&mut self, at: At<'s>, params: &[TypeId]) -> Check {
        let site = at.site();
        for (index, &param) in params.iter().enumerate() {
            let spanned = self.spanned(site, index, param, at);
            let kids = self.rbs_kids(param).len();
            let upper = self.upper_of(param);
            let default = self.default_of(param);
            if upper.is_some() {
                let mut path = vec![0];
                self.rbs_validate_type(self.kid(spanned, 0), &mut path.clone())?;
                self.validate_type_0(self.kid(spanned, 0), &mut path);
            }
            if default.is_some() {
                let mut path = vec![kids as u32 - 1];
                self.rbs_validate_type(self.kid(spanned, kids - 1), &mut path.clone())?;
                self.validate_type_0(self.kid(spanned, kids - 1), &mut path);
            }
            let (Some(upper), Some(default)) = (upper, default) else {
                continue;
            };
            let upper = self.steep(upper);
            let default_type = self.steep(default);
            if let Some(result) = self.relation(default_type, upper, Frame::default()) {
                let name = self
                    .rbs_atom(param)
                    .split('|')
                    .next()
                    .unwrap_or("")
                    .to_string();
                let header = format!(
                    "The default type of `{name}` doesn't satisfy upper bound constraint: {} <: {}",
                    self.to_s(default_type),
                    self.to_s(upper)
                );
                let detail = self.detail(&result);
                let location = self.location(spanned, &[kids as u32 - 1]);
                self.found.push(error(
                    at.buffer(),
                    location,
                    "RBS::UnsatisfiableGenericsDefaultType",
                    with_detail(header, detail),
                ));
            }
        }
        Ok(())
    }

    fn free_variables(&self, ty: TypeId, out: &mut Vec<String>) {
        if self.rbs_kind(ty) == "Variable" {
            out.push(self.rbs_atom(ty));
        }
        for kid in self.rbs_kids(ty) {
            self.free_variables(kid, out);
        }
    }

    fn interface(&mut self, at: At<'s>) -> Check {
        let Decl::Interface { name, params, .. } = at.decl else {
            return Ok(());
        };
        let name = name.render(self.b.factory.builder.types());
        self.namespace(&name, at)?;
        let built = self
            .b
            .factory
            .builder
            .build_interface(&Rc::from(name.as_str()))
            .err();
        if let Some(error) = built.as_deref().filter(|e| e.starts_with("Duplicated")) {
            return Err(self.builder_problem(error));
        }
        let mut included = Vec::new();
        for (index, member) in at.members().iter().enumerate() {
            if let Member::Include(applied) = member {
                let site = at.member_site(index);
                included.push(Ancestor {
                    applied,
                    at,
                    site,
                    first: 0,
                    location: site.map(|site| site.location),
                    source: Source::Include,
                });
            }
        }
        for ancestor in &included {
            let applied_name = ancestor.applied.name.render(self.b.factory.builder.types());
            if let Some(normalized) = self.env().normalized_type_name(&applied_name) {
                let count = self.env().type_params(&normalized).map_or(0, <[_]>::len);
                for spanned in self.args(ancestor).into_iter().take(count) {
                    self.variance_type(spanned, &mut Vec::new())?;
                }
            }
        }
        for (index, member) in at.members().iter().enumerate() {
            if let Member::Def { overloads, .. } = member {
                let site = at.member_site(index);
                for (i, &overload) in overloads.iter().enumerate() {
                    self.variance_method_type(self.spanned(site, i, overload, at))?;
                }
            }
        }
        if let Some(error) = built {
            return Err(self.builder_problem(&error));
        }
        self.type_params(at, params)?;

        let param_names: Vec<String> = params
            .iter()
            .map(|&param| {
                self.rbs_atom(param)
                    .split('|')
                    .next()
                    .unwrap_or("")
                    .to_string()
            })
            .collect();
        let steep = &mut self.b.factory.steep;
        let vars: Vec<TypeId> = param_names
            .iter()
            .map(|name| steep.intern(steep.k.var, name, &[]))
            .collect();
        let self_type = steep.intern(steep.k.interface, &name, &vars);
        self.context.push(Frame {
            self_type: Some(self_type),
            ..Frame::default()
        });
        let bounds = self.bounds_of(params);
        self.b.push_bounds(0, bounds);
        for (index, member) in at.members().iter().enumerate() {
            if let Member::Def { overloads, .. } = member {
                let site = at.member_site(index);
                for (i, &overload) in overloads.iter().enumerate() {
                    self.validate_method_type(self.spanned(site, i, overload, at))?;
                }
            }
        }
        for ancestor in &included {
            self.ancestor_application(ancestor);
        }
        self.b.pop_bounds(0);
        self.context.pop();
        Ok(())
    }

    fn alias(&mut self, name: &str, at: At<'s>, module: Option<&str>) -> Check {
        let Decl::TypeAlias { params, ty, .. } = at.decl else {
            return Ok(());
        };
        let mut frame = Frame::default();
        if let Some(module) = module.and_then(|module| self.env().normalize_module_name(module)) {
            let count = self.env().type_params(&module).map_or(0, <[_]>::len);
            let steep = &mut self.b.factory.steep;
            let any = steep.base(steep.k.any);
            frame.class_type = Some(steep.intern(steep.k.singleton, &module, &[]));
            frame.instance_type =
                Some(steep.intern(steep.k.name_instance, &module, &vec![any; count]));
        }
        self.context.push(frame);
        let site = at.site();
        if let Some(index) = name.rfind("::").filter(|&index| index > 0) {
            let outer = &name[..index];
            if self.env().normalized_type_name(outer).is_none() {
                let location = site.and_then(|site| site.name).unwrap_or(NOWHERE);
                return Err(unknown(at.buffer(), location, &absolute(outer)));
            }
        }
        self.type_params(at, params)?;
        self.recursive_alias(name, at)?;
        self.nonregular_alias(name, at)?;
        let body = self.spanned(site, params.len(), *ty, at);
        if !params.is_empty() {
            self.variance_type(body, &mut Vec::new())?;
        }
        let bounds = self.bounds_of(params);
        self.b.push_bounds(0, bounds);
        let result = self.validate_type(body);
        self.b.pop_bounds(0);
        result
    }

    /// `validate_one_class_alias`.
    fn class_alias(&mut self, at: At<'s>) -> Check {
        let (Decl::ClassAlias { old_name, .. } | Decl::ModuleAlias { old_name, .. }) = at.decl
        else {
            return Ok(());
        };
        let old_name = old_name.render(self.b.factory.builder.types());
        let location = at
            .site()
            .and_then(|site| site.parts.first().copied())
            .unwrap_or(NOWHERE);
        let Some(normalized) = self.env().normalize_module_name(&old_name) else {
            return Err(unknown(at.buffer(), location, &old_name));
        };
        let module_alias = matches!(at.decl, Decl::ModuleAlias { .. });
        if module_alias != self.env().is_module(&normalized) {
            let (Decl::ClassAlias { new_name, .. } | Decl::ModuleAlias { new_name, .. }) = at.decl
            else {
                return Ok(());
            };
            let kind = if module_alias { "module" } else { "class" };
            let new_name = new_name.render(self.b.factory.builder.types());
            return Err(error(
                at.buffer(),
                location,
                "RBS::InconsistentClassModuleAliasError",
                format!("A {kind} `{new_name}` cannot be an alias of `{old_name}`"),
            ));
        }
        self.deprecated_name(&old_name, at.buffer(), location);
        Ok(())
    }

    fn constant(&mut self, name: &str, at: At<'s>) -> Check {
        let Decl::Constant { ty, .. } = at.decl else {
            return Ok(());
        };
        self.namespace(name, at)?;
        let spanned = self.spanned(at.site(), 0, *ty, at);
        self.validate_type(spanned)
    }
}

#[derive(Clone, Copy)]
enum RaisedAt<'e> {
    Ancestor(&'e str),
    /// An overload of a method.
    Method(&'e str, Option<usize>),
    /// The method, an instance's or a singleton's, in one of the ancestors.
    Member(&'e str, MethodKind),
    /// The mixin of an interface, in a type or an interface it includes.
    Mixin(&'e str, &'e str),
}

/// What the definition builder raises, as the error it carries, and the
/// type whose declarations raise it.
struct Raised<'e> {
    kind: &'e str,
    subject: &'e str,
    source: Option<RaisedAt<'e>>,
    type_name: &'e str,
}

/// `<Kind>Error <subject> [ancestor <name> | method <name> <overload> |
/// member <type> <instance | singleton> | mixin <interface> <type>] in <type>`.
fn raised(error: &str) -> Option<Raised<'_>> {
    let (head, type_name) = error.rsplit_once(" in ")?;
    let mut words = head.split(' ');
    let kind = words.next()?.strip_suffix("Error")?;
    let subject = words.next()?;
    let source = match words.next() {
        Some("ancestor") => Some(RaisedAt::Ancestor(words.next()?)),
        Some("method") => Some(RaisedAt::Method(words.next()?, words.next()?.parse().ok())),
        Some("member") => Some(RaisedAt::Member(
            words.next()?,
            match words.next()? {
                "singleton" => MethodKind::Singleton,
                _ => MethodKind::Instance,
            },
        )),
        Some("mixin") => Some(RaisedAt::Mixin(words.next()?, words.next()?)),
        _ => None,
    };
    Some(Raised {
        kind,
        subject,
        source,
        type_name,
    })
}

impl<'s> Validator<'s, '_, '_> {
    /// The declarations of the class, module or interface `name`.
    fn declarations(&self, name: &str) -> Vec<At<'s>> {
        if let Some(decls) = self.index.classes.get(name) {
            return decls.clone();
        }
        self.index
            .interfaces
            .get(name)
            .copied()
            .into_iter()
            .collect()
    }

    /// The members of `decls` with the sites they are written at.
    fn each_member(&self, decls: &[At<'s>]) -> Vec<(&'s Member, At<'s>, Option<&'s Site>)> {
        decls
            .iter()
            .flat_map(|at| {
                at.members()
                    .iter()
                    .enumerate()
                    .map(move |(index, member)| (member, *at, at.member_site(index)))
            })
            .collect()
    }

    /// Where `owner`, or an interface it mixes in, mixes in `interface`.
    fn mixin_of(&self, interface: &str, owner: &str) -> Option<(At<'s>, Option<&'s Site>)> {
        let mixins: Vec<_> = self
            .each_member(&self.declarations(owner))
            .into_iter()
            .filter_map(|(member, at, site)| {
                let (Member::Include(applied) | Member::Extend(applied)) = member else {
                    return None;
                };
                let written = applied.name.render(self.b.factory.builder.types());
                self.index
                    .interfaces
                    .contains_key(written.as_str())
                    .then_some((written, at, site))
            })
            .collect();
        mixins
            .iter()
            .rev()
            .find(|(name, _, _)| name == interface)
            .map(|(_, at, site)| (*at, *site))
            .or_else(|| {
                mixins
                    .iter()
                    .find_map(|(name, _, _)| self.mixin_of(interface, name))
            })
    }

    fn text(&self, symbol: Symbol) -> String {
        self.b.factory.builder.types().text(symbol).to_string()
    }

    /// The methods a member defines.
    fn defines(&self, member: &Member) -> Vec<String> {
        match member {
            Member::Def { name, .. } => vec![self.text(*name)],
            Member::Attr { which, name, .. } => {
                let name = self.text(*name);
                match which {
                    steep_rbs::ast::AttrWhich::Reader => vec![name],
                    steep_rbs::ast::AttrWhich::Writer => vec![format!("{name}=")],
                    steep_rbs::ast::AttrWhich::Accessor => vec![name.clone(), format!("{name}=")],
                }
            }
            _ => Vec::new(),
        }
    }

    /// The diagnostic of an error the definition builder raised, or one
    /// written nowhere, which ends the validation without a report.
    fn builder_problem(&mut self, message: &str) -> Problem {
        let silent = Problem::error(None, NOWHERE, "", String::new());
        let Some(raised) = raised(message) else {
            return silent;
        };
        let (owner, defined_kind) = match raised.source {
            Some(RaisedAt::Member(owner, kind)) => (owner, Some(kind)),
            _ => (raised.type_name, None),
        };
        let decls = self.declarations(owner);
        let members = self.each_member(&decls);
        let (subject, type_name) = (raised.subject, raised.type_name);
        let duplicated = || {
            format!("Non-overloading method definition of `{subject}` in `{type_name}` cannot be duplicated")
        };
        match raised.kind {
            "DuplicatedInterfaceMethodDefinition" => {
                let Some(RaisedAt::Mixin(interface, owner)) = raised.source else {
                    return silent;
                };
                self.mixin_of(interface, owner).map_or(silent, |(at, site)| {
                    error_at(at, site, "RBS::DuplicatedMethodDefinition", duplicated())
                })
            }
            "DuplicatedMethodDefinition" => members
                .iter()
                .find(|(member, _, _)| {
                    let defined = match member {
                        Member::Def {
                            kind, overloading, ..
                        } => {
                            !overloading
                                && (*kind == MethodKind::SingletonInstance
                                    || Some(*kind) == defined_kind)
                        }
                        Member::Attr { singleton, .. } => {
                            *singleton == (defined_kind == Some(MethodKind::Singleton))
                        }
                        _ => false,
                    };
                    defined && self.defines(member).iter().any(|m| m == subject)
                })
                .map_or(silent, |(_, at, site)| {
                    error_at(*at, *site, "RBS::DuplicatedMethodDefinition", duplicated())
                }),
            "InvalidOverloadMethod" => members
                .iter()
                .find(|(member, _, _)| {
                    matches!(member, Member::Def { overloading: true, .. })
                        && self.defines(member).iter().any(|m| m == subject)
                })
                .map_or(silent, |(_, at, site)| {
                    error_at(
                        *at,
                        *site,
                        "RBS::InvalidMethodOverload",
                        format!("Cannot find a non-overloading definition of `{subject}` in `{type_name}`"),
                    )
                }),
            "UnknownMethodAlias" => members
                .iter()
                .find(|(member, _, _)| {
                    matches!(member, Member::Alias { old_name, .. } if self.text(*old_name) == subject)
                })
                .map_or(silent, |(_, at, site)| {
                    error_at(
                        *at,
                        *site,
                        "RBS::UnknownMethodAlias",
                        format!("Cannot find the original method `{subject}` in `{type_name}`"),
                    )
                }),
            "RecursiveAliasDefinition" => {
                let aliases: Vec<(String, String, At<'s>, Option<&'s Site>)> = members
                    .iter()
                    .filter_map(|(member, at, site)| match member {
                        Member::Alias { new_name, old_name, .. } => {
                            Some((self.text(*new_name), self.text(*old_name), *at, *site))
                        }
                        _ => None,
                    })
                    .collect();
                let Some(first) = aliases.iter().find(|a| a.0 == subject) else {
                    return silent;
                };
                let mut names = vec![subject.to_string()];
                let mut current = first.1.clone();
                while current != subject && names.len() <= aliases.len() {
                    names.push(current.clone());
                    match aliases.iter().find(|a| a.0 == current) {
                        Some(next) => current = next.1.clone(),
                        None => break,
                    }
                }
                error_at(
                    first.2,
                    first.3,
                    "RBS::RecursiveAlias",
                    format!(
                        "Circular method alias is detected in `{type_name}`: {}",
                        names.join(" -> ")
                    ),
                )
            }
            "InvalidVarianceAnnotation" => {
                let location = match raised.source {
                    Some(RaisedAt::Ancestor(ancestor)) => {
                        let primary = decls
                            .iter()
                            .find(|at| matches!(at.decl, Decl::Class { super_class: Some(_), .. }))
                            .or(decls.first())
                            .copied();
                        let Some(primary) = primary else {
                            return silent;
                        };
                        let (instance, extended) = ancestors(&decls, primary);
                        instance
                            .iter()
                            .chain(&extended)
                            .find(|a| {
                                let written = a.applied.name.render(self.b.factory.builder.types());
                                self.env().normalized_type_name(&written).as_deref() == Some(ancestor)
                            })
                            .map(|a| (a.at, a.location.unwrap_or(NOWHERE)))
                    }
                    Some(RaisedAt::Method(method, Some(overload))) => members
                        .iter()
                        .find(|(member, _, _)| self.defines(member).iter().any(|m| m == method))
                        .map(|(member, at, site)| match member {
                            Member::Def { .. } => (
                                *at,
                                located_at(
                                    site.and_then(|s| s.types.get(overload)).map(|t| &t.nodes),
                                    &[],
                                ),
                            ),
                            _ => (*at, site.map_or(NOWHERE, |s| s.location)),
                        }),
                    _ => None,
                };
                let Some((at, location)) = location else {
                    return silent;
                };
                let variance = self
                    .env()
                    .type_params(type_name)
                    .and_then(|params| {
                        params
                            .iter()
                            .find(|p| self.b.factory.builder.types().text(p.name()) == subject)
                    })
                    .map_or("invariant", |p| p.variance());
                error(
                    at.buffer(),
                    location,
                    "RBS::InvalidVarianceAnnotation",
                    format!("The variance of type parameter `{subject}` is {variance}, but used in incompatible position here"),
                )
            }
            _ => silent,
        }
    }

    /// `RecursiveAncestorError` of `instance_ancestors(name)`: a class or
    /// module among its own ancestors.
    fn recursive_ancestors(&mut self, name: &str) -> Check {
        let mut building = Vec::new();
        self.ancestor_walk(name, &mut building)
    }

    fn ancestor_walk(&mut self, name: &str, building: &mut Vec<String>) -> Check {
        if self.acyclic.contains(name) {
            return Ok(());
        }
        let Some(decls) = self.index.classes.get(name).cloned() else {
            return Ok(());
        };
        let primary = *decls
            .iter()
            .find(|at| {
                matches!(
                    at.decl,
                    Decl::Class {
                        super_class: Some(_),
                        ..
                    }
                )
            })
            .unwrap_or(&decls[0]);
        if building.iter().any(|n| n == name) {
            let mut names: Vec<String> = building.iter().map(|n| self.written(n)).collect();
            names.push(self.written(name));
            let location = primary.site().map_or(NOWHERE, |site| site.location);
            return Err(error(
                primary.buffer(),
                location,
                "RBS::RecursiveAncestor",
                format!(
                    "Circular inheritance/mix-in is detected: {}",
                    names.join(" <: ")
                ),
            ));
        }
        building.push(name.to_string());
        let mut next = Vec::new();
        if let Decl::Class { super_class, .. } = primary.decl {
            if name != "::BasicObject" {
                next.push(super_class.as_ref().map_or("::Object".to_string(), |s| {
                    s.name.render(self.b.factory.builder.types())
                }));
            }
        }
        for at in &decls {
            for member in at.members() {
                if let Member::Include(applied) | Member::Prepend(applied) = member {
                    next.push(applied.name.render(self.b.factory.builder.types()));
                }
            }
        }
        for ancestor in next {
            if let Some(normalized) = self.env().normalize_module_name(&ancestor) {
                self.ancestor_walk(&normalized, building)?;
            }
        }
        building.pop();
        self.acyclic.insert(name.to_string());
        Ok(())
    }

    /// An ancestor as `RecursiveAncestor` prints it: generic ones applied
    /// to their parameters.
    fn written(&self, name: &str) -> String {
        let params = self.env().type_params(name).unwrap_or(&[]);
        if params.is_empty() {
            return name.to_string();
        }
        let names: Vec<&str> = params
            .iter()
            .map(|p| self.b.factory.builder.types().text(p.name()))
            .collect();
        format!("{name}[{}]", names.join(", "))
    }

    /// `InstanceVariableDuplicationError` and
    /// `ClassInstanceVariableDuplicationError`: a variable the class's
    /// declarations write twice, reported at the second.
    fn variable_duplicates(&mut self, name: &str, decls: &[At<'s>], singleton: bool) -> Check {
        let mut seen = HashSet::default();
        for (member, at, site) in self.each_member(decls) {
            let var = match member {
                Member::InstanceVariable { name, .. } if !singleton => *name,
                Member::ClassInstanceVariable { name, .. } if singleton => *name,
                _ => continue,
            };
            let var = self.text(var);
            if !seen.insert(var.clone()) {
                let (code, what) = if singleton {
                    (
                        "RBS::ClassInstanceVariableDuplicationError",
                        "class instance variable",
                    )
                } else {
                    ("RBS::InstanceVariableDuplicationError", "instance variable")
                };
                return Err(error_at(
                    at,
                    site,
                    code,
                    format!("Duplicated {what} name `{var}` in `{name}`"),
                ));
            }
        }
        Ok(())
    }

    /// The aliases `ty` names where `TypeAliasDependency#direct_dependency`
    /// looks: at the top, and through unions, intersections and optionals.
    fn direct_aliases(&self, ty: TypeId, out: &mut Vec<String>) {
        match self.rbs_kind(ty).as_str() {
            "Union" | "Intersection" | "Optional" => {
                for kid in self.rbs_kids(ty) {
                    self.direct_aliases(kid, out);
                }
            }
            "Alias" => {
                let name = self.rbs_atom(ty);
                out.push(self.env().normalized_type_name(&name).unwrap_or(name));
            }
            _ => {}
        }
    }

    fn alias_body(&self, name: &str) -> Option<TypeId> {
        match self.index.aliases.get(name)?.0.decl {
            Decl::TypeAlias { ty, .. } => Some(*ty),
            _ => None,
        }
    }

    /// `RecursiveTypeAliasError`: an alias its own direct dependencies
    /// reach.
    fn recursive_alias(&self, name: &str, at: At<'s>) -> Check {
        let mut stack = Vec::new();
        if let Some(body) = self.alias_body(name) {
            self.direct_aliases(body, &mut stack);
        }
        let mut seen = HashSet::default();
        while let Some(next) = stack.pop() {
            if next == name {
                return Err(error(
                    at.buffer(),
                    at.site().map_or(NOWHERE, |site| site.location),
                    "RBS::RecursiveTypeAlias",
                    format!("Type aliases cannot be *directly recursive*: {name}"),
                ));
            }
            if seen.insert(next.clone()) {
                if let Some(body) = self.alias_body(&next) {
                    self.direct_aliases(body, &mut stack);
                }
            }
        }
        Ok(())
    }

    /// Each alias type anywhere in `ty` (`each_alias_type`).
    fn alias_types(&self, ty: TypeId, out: &mut Vec<TypeId>) {
        if self.rbs_kind(ty) == "Alias" {
            out.push(ty);
        }
        for kid in self.rbs_kids(ty) {
            self.alias_types(kid, out);
        }
    }

    /// The aliases `name`'s body mentions anywhere.
    fn alias_children(&self, name: &str) -> Vec<String> {
        let mut found = Vec::new();
        if let Some(body) = self.alias_body(name) {
            self.alias_types(body, &mut found);
        }
        found
            .into_iter()
            .filter_map(|ty| self.env().normalized_type_name(&self.rbs_atom(ty)))
            .collect()
    }

    fn reaches(&self, from: &str, to: &str) -> bool {
        let mut stack = self.alias_children(from);
        let mut seen = HashSet::default();
        while let Some(next) = stack.pop() {
            if next == to {
                return true;
            }
            if seen.insert(next.clone()) {
                stack.extend(self.alias_children(&next));
            }
        }
        false
    }

    /// `TypeAliasRegularity`: a generic alias whose recursion applies it,
    /// or an alias it recurses through, to other arguments.
    fn nonregular_alias(&mut self, name: &str, at: At<'s>) -> Check {
        let Decl::TypeAlias { params, .. } = at.decl else {
            return Ok(());
        };
        if params.is_empty() || !self.reaches(name, name) {
            return Ok(());
        }
        let mut cycle: HashSet<String> = HashSet::default();
        cycle.insert(name.to_string());
        for other in self.alias_children(name) {
            if self.reaches(&other, name) {
                cycle.insert(other);
            }
        }
        let vars: Vec<TypeId> = params
            .iter()
            .map(|&param| {
                let param_name = self
                    .rbs_atom(param)
                    .split('|')
                    .next()
                    .unwrap_or("")
                    .to_string();
                let types = self.b.factory.builder.types_mut();
                let (kind, atom) = (types.symbol("Variable"), types.symbol(&param_name));
                types.intern(kind, atom, &[])
            })
            .collect();
        let types = self.b.factory.builder.types_mut();
        let (kind, atom) = (types.symbol("Alias"), types.symbol(name));
        let start = types.intern(kind, atom, &vars);
        let mut seen: HashMap<String, TypeId> = HashMap::default();
        if let Some(nonregular) = self.regularity(start, &cycle, &mut seen) {
            let written = self.rbs_atom(nonregular);
            let steep = self.steep(nonregular);
            let message = format!(
                "Type alias {written} is defined *non-regular*: {}",
                self.to_s(steep)
            );
            return Err(error(
                at.buffer(),
                at.site().map_or(NOWHERE, |site| site.location),
                "RBS::NonregularTypeAlias",
                message,
            ));
        }
        Ok(())
    }

    /// `validate_alias_type`: the first alias type of the cycle applied to
    /// arguments other than the ones it was first seen with.
    fn regularity(
        &mut self,
        alias: TypeId,
        cycle: &HashSet<String>,
        seen: &mut HashMap<String, TypeId>,
    ) -> Option<TypeId> {
        let name = self.env().normalized_type_name(&self.rbs_atom(alias))?;
        if !cycle.contains(&name) {
            return None;
        }
        if let Some(&first) = seen.get(&name) {
            let (a, b) = (self.rbs_kids(first), self.rbs_kids(alias));
            let compatible = a.len() == b.len()
                && a.iter().zip(&b).all(|(&x, &y)| {
                    self.rbs_kind(x) == "Any" || self.rbs_kind(y) == "Any" || x == y
                });
            return (!compatible).then_some(alias);
        }
        seen.insert(name.clone(), alias);
        let args = self.rbs_kids(alias);
        let env = self.b.factory.builder.env();
        let expanded = env
            .expand_alias(&name, &args, self.b.factory.builder.types_mut())
            .ok()?;
        let mut found = Vec::new();
        self.alias_types(expanded, &mut found);
        for next in found {
            if let Some(nonregular) = self.regularity(next, cycle, seen) {
                return Some(nonregular);
            }
        }
        None
    }
}

fn error_at(at: At<'_>, site: Option<&Site>, code: &'static str, message: String) -> Problem {
    error(
        at.buffer(),
        site.map_or(NOWHERE, |site| site.location),
        code,
        message,
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    Super,
    SelfType,
    Include,
    Prepend,
    Extend,
}

/// An ancestor a class's declarations write, with the site that writes it,
/// where its arguments' types start among the site's types, and the
/// location the ancestor builder reports it at.
struct Ancestor<'s> {
    applied: &'s Applied,
    at: At<'s>,
    site: Option<&'s Site>,
    first: usize,
    location: Option<Location>,
    source: Source,
}

/// A class's instance ancestors (`OneAncestors#each_ancestor` order) and
/// the modules it extends.
fn ancestors<'s>(decls: &[At<'s>], primary: At<'s>) -> (Vec<Ancestor<'s>>, Vec<Ancestor<'s>>) {
    let mut instance = Vec::new();
    let mut extended = Vec::new();
    if let Decl::Class {
        params,
        super_class: Some(super_class),
        ..
    } = primary.decl
    {
        let site = primary.site();
        instance.push(Ancestor {
            applied: super_class,
            at: primary,
            site,
            first: params.len(),
            location: site.and_then(|site| site.parts.first().copied()),
            source: Source::Super,
        });
    }
    for at in decls {
        if let Decl::Module {
            params, self_types, ..
        } = at.decl
        {
            let site = at.site();
            let mut first = params.len();
            for (index, self_type) in self_types.iter().enumerate() {
                instance.push(Ancestor {
                    applied: self_type,
                    at: *at,
                    site,
                    first,
                    location: site.and_then(|site| site.parts.get(index).copied()),
                    source: Source::SelfType,
                });
                first += self_type.args.len();
            }
        }
    }
    let mut prepended = Vec::new();
    for at in decls {
        for (index, member) in at.members().iter().enumerate() {
            let site = at.member_site(index);
            let ancestor = |applied, source| Ancestor {
                applied,
                at: *at,
                site,
                first: 0,
                location: site.map(|site| site.location),
                source,
            };
            match member {
                Member::Include(applied) => instance.push(ancestor(applied, Source::Include)),
                Member::Prepend(applied) => prepended.push(ancestor(applied, Source::Prepend)),
                Member::Extend(applied) => extended.push(ancestor(applied, Source::Extend)),
                _ => {}
            }
        }
    }
    instance.extend(prepended);
    (instance, extended)
}

#[cfg(test)]
mod tests {
    use super::validate;
    use crate::builder::Builder as InterfaceBuilder;
    use crate::factory::Factory;
    use steep_rbs::ast;
    use steep_rbs::definition::{Builder, Entries};
    use steep_rbs::env::Environment;
    use steep_types::Types;

    const CORE: &str = "
        class BasicObject
          def initialize: () -> void
        end
        class Object < BasicObject
        end
        class Module
        end
        class Class < Module
          def new: () -> untyped
        end
        class Numeric
        end
        class Integer < Numeric
        end
        class String
        end
        class Array[unchecked out Elem]
        end
        module Comparable
        end
    ";

    /// Each problem of `source`, as `line:column-line:column code message`.
    fn problems(source: &str) -> Vec<String> {
        let mut types = Types::new();
        let signatures = [
            ast::read_buffer(CORE, Some("core.rbs"), &mut types).unwrap(),
            ast::read_buffer(source, Some("sig.rbs"), &mut types).unwrap(),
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
        let resolved: Vec<_> = resolved.iter().collect();
        let mut builder = InterfaceBuilder::new(Factory::new(Builder::new(&entries, types)), false);
        validate(&resolved, &[1], &mut builder)
            .remove(0)
            .into_iter()
            .map(|p| {
                format!(
                    "{}:{}-{}:{} {} {} {}",
                    p.location.start.0,
                    p.location.start.1,
                    p.location.end.0,
                    p.location.end.1,
                    p.severity,
                    p.code,
                    p.message
                )
            })
            .collect()
    }

    #[test]
    fn a_method_reports_the_name_as_written_and_only_its_first_error() {
        assert_eq!(
            problems("class A\n  def a: (Nope) -> Gone\nend\n"),
            ["2:10-2:14 ERROR RBS::UnknownTypeName Cannot find type `Nope`"]
        );
    }

    #[test]
    fn a_variable_reports_the_name_made_absolute() {
        assert_eq!(
            problems("class A\n  @a: Nope\nend\n"),
            ["2:6-2:10 ERROR RBS::UnknownTypeName Cannot find type `::Nope`"]
        );
    }

    #[test]
    fn a_singleton_type_reports_where_the_whole_type_is_written() {
        assert_eq!(
            problems("class A\n  def self.a: () -> singleton(Nope)\nend\n"),
            ["2:20-2:35 ERROR RBS::UnknownTypeName Cannot find type `::Nope`"]
        );
    }

    #[test]
    fn a_generic_class_without_arguments_is_an_invalid_application() {
        assert_eq!(
            problems("class A\n  def a: () -> Array\nend\n"),
            ["2:15-2:20 ERROR RBS::InvalidTypeApplication Type `::Array` is generic but used as a non generic type"]
        );
    }

    #[test]
    fn an_extended_module_applied_to_arguments_reports_the_member() {
        assert_eq!(
            problems("class A\n  extend Comparable[Integer]\nend\n"),
            ["2:2-2:28 ERROR RBS::InvalidTypeApplication Type `::Comparable` is not generic but used as a generic type with 1 arguments"]
        );
    }

    #[test]
    fn a_constant_in_an_unknown_namespace_reports_the_declaration() {
        assert_eq!(
            problems("Nope::C: Integer\n"),
            ["1:0-1:16 ERROR RBS::UnknownTypeName Cannot find type `::Nope`"]
        );
    }

    #[test]
    fn a_super_class_argument_reports_the_name_as_written() {
        assert_eq!(
            problems("class A < Array[Nope]\nend\n"),
            ["1:16-1:20 ERROR RBS::UnknownTypeName Cannot find type `Nope`"]
        );
    }

    #[test]
    fn an_error_in_another_file_is_not_reported() {
        assert!(problems("class Integer\n  def a: () -> Integer\nend\n").is_empty());
    }

    #[test]
    fn an_application_outside_the_upper_bound_is_unsatisfiable() {
        assert_eq!(
            problems("class B[T < Numeric]\nend\nclass A\n  def a: () -> B[String]\nend\n"),
            ["4:15-4:24 ERROR RBS::UnsatisfiableTypeApplication Type application of `::B` doesn't satisfy the constraints: ::String <: ::Numeric\n  ::String <: ::Numeric\n    ::Object <: ::Numeric"]
        );
    }

    #[test]
    fn a_deprecated_name_is_a_warning_at_the_name() {
        assert_eq!(
            problems(
                "%a{deprecated: use B}\nclass Old\nend\nclass A\n  def a: () -> Array[Old]\nend\n"
            ),
            ["5:21-5:24 WARNING RBS::DeprecatedTypeName Type `::Old` is deprecated: use B"]
        );
    }

    #[test]
    fn an_instance_variable_must_keep_its_parents_type() {
        assert_eq!(
            problems("class P\n  @v: Integer\nend\nclass C < P\n  @v: String\nend\n"),
            ["5:6-5:12 ERROR RBS::InstanceVariableTypeError Instance variable cannot have different type with parents: ::String <=> ::Integer"]
        );
    }

    #[test]
    fn a_default_may_not_name_an_optional_parameter() {
        assert_eq!(
            problems("class D[A = Integer, B = A]\nend\n"),
            ["1:25-1:26 ERROR RBS::TypeParamDefaultReferenceError The default type of `B` cannot depend on optional type parameters"]
        );
    }
}
