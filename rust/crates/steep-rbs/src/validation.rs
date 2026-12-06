//! `Steep::Signature::Validator#validate_one_*`, as far as `RBS::Validator`
//! and the definition builder check that every type name a declaration
//! writes names a type, applied to as many arguments as it takes. The first
//! of those errors ends the declaration's validation, as the `RBS::BaseError`
//! it is in RBS ends `rescue_validation_errors`.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use steep_types::{TypeId, Types};

use crate::ast::{Decl, Located, Location, Member, MethodKind, Signature, Site, Spans, TypeName};
use crate::definition::Entries;

/// One diagnostic of a signature file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Problem {
    pub buffer: Rc<str>,
    pub location: Location,
    pub code: &'static str,
    pub message: String,
}

type Check = Result<(), Problem>;

const UNKNOWN_TYPE_NAME: &str = "RBS::UnknownTypeName";
const INVALID_TYPE_APPLICATION: &str = "RBS::InvalidTypeApplication";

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
}

/// A type held by a site, and where its nodes are written.
#[derive(Clone, Copy)]
struct Spanned<'s> {
    ty: TypeId,
    buffer: Option<&'s Rc<str>>,
    located: Option<&'s Located>,
}

/// Each class, interface, type alias, constant and global the signatures
/// declare, with every declaration of it.
#[derive(Default)]
struct Index<'s> {
    classes: HashMap<String, Vec<At<'s>>>,
    interfaces: HashMap<String, At<'s>>,
    aliases: HashMap<String, At<'s>>,
    class_aliases: HashMap<String, At<'s>>,
    constants: HashMap<String, At<'s>>,
    globals: HashMap<String, At<'s>>,
}

/// What one file declares, in order, by kind and name.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Kind {
    Class,
    Interface,
    Alias,
    ClassAlias,
    Constant,
    Global,
}

struct Indexer<'s, 't> {
    types: &'t Types,
    index: Index<'s>,
    declared: Vec<(Kind, String)>,
}

impl<'s> Indexer<'s, '_> {
    fn decl(&mut self, decl: &'s Decl, spans: &'s Spans, site: &'s [u32], paths: &'s Paths) {
        let at = At { decl, spans, site };
        let name = |n: &TypeName| n.render(self.types);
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
                self.index.aliases.entry(key.clone()).or_insert(at);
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
        self.declared.push((kind, key));
        for (index, member) in at.members().iter().enumerate() {
            if let Member::Decl(nested) = member {
                let path = paths.get(site, index);
                self.decl(nested, spans, path, paths);
            }
        }
    }
}

/// The site paths of every nested declaration, kept so `At` can borrow them.
#[derive(Default)]
struct Paths(HashMap<(Vec<u32>, usize), Vec<u32>>);

impl Paths {
    fn collect(&mut self, decls: &[Decl], site: Vec<u32>) {
        for (index, decl) in decls.iter().enumerate() {
            let mut path = site.clone();
            path.push(index as u32);
            self.nested(decl, &path);
            self.0.insert((site.clone(), index), path);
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

/// The diagnostics of each signature file in `own`, as `steep check`
/// reports them: everything the files declare, validated over every
/// declaration the environment's `signatures` hold.
pub fn validate(
    signatures: &[&Signature],
    own: &[usize],
    entries: &Entries,
    types: &Types,
) -> Vec<Vec<Problem>> {
    let paths: Vec<Paths> = signatures
        .iter()
        .map(|signature| {
            let mut paths = Paths::default();
            paths.collect(&signature.decls, Vec::new());
            paths
        })
        .collect();
    let mut indexer = Indexer {
        types,
        index: Index::default(),
        declared: Vec::new(),
    };
    let mut declared_by = Vec::new();
    for (signature, paths) in signatures.iter().zip(&paths) {
        indexer.declared.clear();
        for index in 0..signature.decls.len() {
            let site = paths.get(&[], index);
            indexer.decl(&signature.decls[index], &signature.spans, site, paths);
        }
        declared_by.push(std::mem::take(&mut indexer.declared));
    }
    let validator = Validator {
        entries,
        types,
        index: indexer.index,
    };
    let mut results: HashMap<(Kind, String), Option<Problem>> = HashMap::new();
    own.iter()
        .map(|&file| {
            let buffer = signatures[file].spans.buffer.clone();
            let mut seen = HashSet::new();
            let mut problems = Vec::new();
            for key in &declared_by[file] {
                if !seen.insert(key.clone()) {
                    continue;
                }
                let problem = results
                    .entry(key.clone())
                    .or_insert_with(|| validator.validate(key.0, &key.1).err());
                if let Some(problem) = problem {
                    if Some(&problem.buffer) == buffer.as_ref() {
                        problems.push(problem.clone());
                    }
                }
            }
            problems
        })
        .collect()
}

struct Validator<'s, 'e> {
    entries: &'e Entries,
    types: &'e Types,
    index: Index<'s>,
}

fn absolute(name: &str) -> String {
    if name.starts_with("::") {
        name.to_string()
    } else {
        format!("::{name}")
    }
}

fn problem(
    buffer: Option<&Rc<str>>,
    location: Location,
    code: &'static str,
    message: String,
) -> Problem {
    Problem {
        buffer: buffer.cloned().unwrap_or_else(|| Rc::from("-")),
        location,
        code,
        message,
    }
}

fn unknown(buffer: Option<&Rc<str>>, location: Location, name: &str) -> Problem {
    problem(
        buffer,
        location,
        UNKNOWN_TYPE_NAME,
        format!("Cannot find type `{name}`"),
    )
}

fn located_at(located: Option<&Located>, path: &[u32]) -> Option<Location> {
    located?
        .iter()
        .find(|(at, _)| at == path)
        .map(|(_, location)| *location)
}

impl<'s> Validator<'s, '_> {
    fn validate(&self, kind: Kind, name: &str) -> Check {
        match kind {
            Kind::Class => self.class(name),
            Kind::Interface => self.interface(self.index.interfaces[name]),
            Kind::Alias => self.alias(name, self.index.aliases[name]),
            Kind::ClassAlias => self.class_alias(self.index.class_aliases[name]),
            Kind::Constant => self.constant(name, self.index.constants[name]),
            Kind::Global => {
                let at = self.index.globals[name];
                let Decl::Global { ty, .. } = at.decl else {
                    return Ok(());
                };
                self.validate_type(self.spanned(at.site(), 0, *ty, at.spans), &mut Vec::new())
            }
        }
    }

    fn spanned(
        &self,
        site: Option<&'s Site>,
        index: usize,
        ty: TypeId,
        spans: &'s Spans,
    ) -> Spanned<'s> {
        Spanned {
            ty,
            buffer: spans.buffer.as_ref(),
            located: site.and_then(|site| site.types.get(index)),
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
            if !self.entries.is_type_name(namespace) {
                let location = at.site().map(|site| site.location).unwrap_or(Location {
                    start: (0, 0),
                    end: (0, 0),
                });
                return Err(unknown(at.spans.buffer.as_ref(), location, namespace));
            }
        }
        Ok(())
    }

    fn params_of(&self, name: &str) -> (usize, usize) {
        let params = self.entries.type_params(name).unwrap_or(&[]);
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
        let (min, max) = self.params_of(normalized);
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
        Err(problem(buffer, location, INVALID_TYPE_APPLICATION, message))
    }

    fn kind(&self, ty: TypeId) -> &str {
        self.types.text(self.types.node(ty).kind)
    }

    fn atom(&self, ty: TypeId) -> &str {
        self.types.text(self.types.node(ty).atom)
    }

    fn location(&self, spanned: Spanned<'s>, path: &[u32]) -> Location {
        located_at(spanned.located, path).unwrap_or(Location {
            start: (0, 0),
            end: (0, 0),
        })
    }

    fn kid(&self, spanned: Spanned<'s>, index: usize) -> Spanned<'s> {
        Spanned {
            ty: self.types.node(spanned.ty).kids[index],
            ..spanned
        }
    }

    /// `RBS::Validator#validate_type`: each name written exists, applied to
    /// as many arguments as it takes.
    fn validate_type(&self, spanned: Spanned<'s>, path: &mut Vec<u32>) -> Check {
        let kind = self.kind(spanned.ty);
        if matches!(
            kind,
            "ClassInstance" | "Interface" | "Alias" | "ClassSingleton"
        ) {
            let name = self.atom(spanned.ty);
            let location = self.location(spanned, path);
            let Some(normalized) = self.entries.normalized_type_name(name) else {
                return Err(unknown(spanned.buffer, location, &absolute(name)));
            };
            if kind != "ClassSingleton" {
                let args = self.types.node(spanned.ty).kids.len();
                self.arity(name, &normalized, args, spanned.buffer, location)?;
            }
        }
        for index in 0..self.types.node(spanned.ty).kids.len() {
            path.push(index as u32);
            let result = self.validate_type(self.kid(spanned, index), path);
            path.pop();
            result?;
        }
        Ok(())
    }

    /// `MethodType#each_type`, each validated.
    fn validate_method_type(&self, spanned: Spanned<'s>) -> Check {
        let (function, block) = self.method_type_parts(spanned.ty);
        let mut path = vec![function as u32];
        let function = self.kid(spanned, function);
        for index in 0..self.types.node(function.ty).kids.len() {
            path.push(index as u32);
            self.validate_type(self.kid(function, index), &mut path)?;
            path.pop();
        }
        if let Some(block) = block {
            let block_spanned = self.kid(spanned, block);
            let mut path = vec![block as u32, 0];
            let block_function = self.kid(block_spanned, 0);
            for index in 0..self.types.node(block_function.ty).kids.len() {
                path.push(index as u32);
                self.validate_type(self.kid(block_function, index), &mut path)?;
                path.pop();
            }
            if self.types.node(block_spanned.ty).kids.len() > 1 {
                self.validate_type(self.kid(block_spanned, 1), &mut vec![block as u32, 1])?;
            }
        }
        Ok(())
    }

    /// A method type's function and block, by child index.
    fn method_type_parts(&self, ty: TypeId) -> (usize, Option<usize>) {
        let atom = self.atom(ty);
        let (names, block) = atom.rsplit_once('|').unwrap_or((atom, "0"));
        let params = names.split(',').filter(|name| !name.is_empty()).count();
        (params, (block == "1").then_some(params + 1))
    }

    /// `VarianceCalculator#type`, as far as it raises `NoTypeFoundError`
    /// for a name as written.
    fn variance_type(&self, spanned: Spanned<'s>, path: &mut Vec<u32>) -> Check {
        let kids = self.types.node(spanned.ty).kids.len();
        match self.kind(spanned.ty) {
            "ClassInstance" | "Interface" | "Alias" => {
                let name = self.atom(spanned.ty);
                let Some(normalized) = self.entries.normalized_type_name(name) else {
                    let location = self.location(spanned, path);
                    return Err(unknown(spanned.buffer, location, name));
                };
                let params = self.entries.type_params(&normalized).map_or(0, |p| p.len());
                for index in 0..kids.min(params) {
                    path.push(index as u32);
                    let result = self.variance_type(self.kid(spanned, index), path);
                    path.pop();
                    result?;
                }
                Ok(())
            }
            "Proc" => {
                path.push(0);
                let result = self.variance_function(self.kid(spanned, 0), path);
                path.pop();
                result
            }
            _ => {
                for index in 0..kids {
                    path.push(index as u32);
                    let result = self.variance_type(self.kid(spanned, index), path);
                    path.pop();
                    result?;
                }
                Ok(())
            }
        }
    }

    fn variance_function(&self, function: Spanned<'s>, path: &mut Vec<u32>) -> Check {
        for index in 0..self.types.node(function.ty).kids.len() {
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

    /// The arguments of a site, from its `first` type on, as `Spanned`s
    /// rooted at each argument.
    fn args(
        &self,
        at: At<'s>,
        site: Option<&'s Site>,
        first: usize,
        args: &[TypeId],
    ) -> Vec<Spanned<'s>> {
        args.iter()
            .enumerate()
            .map(|(index, &ty)| self.spanned(site, first + index, ty, at.spans))
            .collect()
    }

    fn class(&self, name: &str) -> Check {
        let decls = &self.index.classes[name];
        let primary = decls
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
        self.namespace(name, *primary)?;

        // `Applied` ancestors, each with the site that writes it, where its
        // arguments' types start, and the location `check2!` reports.
        let mut instance_ancestors = Vec::new();
        let mut extended = Vec::new();
        if let Decl::Class {
            params,
            super_class: Some(super_class),
            ..
        } = primary.decl
        {
            let site = primary.site();
            let location = site.and_then(|site| site.parts.first().copied());
            instance_ancestors.push((super_class, *primary, site, params.len(), location));
        }
        for at in decls {
            if let Decl::Module {
                params, self_types, ..
            } = at.decl
            {
                let site = at.site();
                let mut first = params.len();
                for (index, self_type) in self_types.iter().enumerate() {
                    let location = site.and_then(|site| site.parts.get(index).copied());
                    instance_ancestors.push((self_type, *at, site, first, location));
                    first += self_type.args.len();
                }
            }
        }
        for at in decls {
            for (index, member) in at.members().iter().enumerate() {
                let site = at.member_site(index);
                let location = site.map(|site| site.location);
                match member {
                    Member::Include(applied) | Member::Prepend(applied) => {
                        instance_ancestors.push((applied, *at, site, 0, location));
                    }
                    Member::Extend(applied) => extended.push((applied, *at, site, 0, location)),
                    _ => {}
                }
            }
        }

        for (applied, at, _, _, location) in &instance_ancestors {
            self.ancestor_arity(applied, at, *location)?;
        }
        for (applied, at, site, first, _) in &instance_ancestors {
            if let Some(normalized) = self
                .entries
                .normalized_type_name(&applied.name.render(self.types))
            {
                let params = self.entries.type_params(&normalized).map_or(0, |p| p.len());
                for spanned in self
                    .args(*at, *site, *first, &applied.args)
                    .into_iter()
                    .take(params)
                {
                    self.variance_type(spanned, &mut Vec::new())?;
                }
            }
        }
        for at in decls {
            for (index, member) in at.members().iter().enumerate() {
                let site = at.member_site(index);
                match member {
                    Member::Def {
                        kind: MethodKind::Instance | MethodKind::SingletonInstance,
                        name,
                        overloads,
                        ..
                    } if self.types.text(*name) != "initialize" => {
                        for (i, &overload) in overloads.iter().enumerate() {
                            self.variance_method_type(self.spanned(site, i, overload, at.spans))?;
                        }
                    }
                    Member::Attr {
                        singleton: false,
                        ty,
                        ..
                    } => {
                        self.variance_type(self.spanned(site, 0, *ty, at.spans), &mut Vec::new())?;
                    }
                    _ => {}
                }
            }
        }

        for (applied, at, site, first, _) in &instance_ancestors {
            for spanned in self.args(*at, *site, *first, &applied.args) {
                self.validate_type(spanned, &mut Vec::new())?;
            }
        }
        self.members(decls, false)?;

        for (applied, at, _, _, location) in &extended {
            self.ancestor_arity(applied, at, *location)?;
        }
        for (applied, at, site, first, _) in &extended {
            for spanned in self.args(*at, *site, *first, &applied.args) {
                self.validate_type(spanned, &mut Vec::new())?;
            }
        }
        self.members(decls, true)?;

        if let Decl::Class { params, .. } | Decl::Module { params, .. } = primary.decl {
            self.type_params(*primary, params)?;
        }
        Ok(())
    }

    /// `InvalidTypeApplicationError.check2!` of an ancestor.
    fn ancestor_arity(
        &self,
        applied: &crate::ast::Applied,
        at: &At<'s>,
        location: Option<Location>,
    ) -> Check {
        let name = applied.name.render(self.types);
        let Some(normalized) = self.entries.normalized_type_name(&name) else {
            return Ok(());
        };
        let location = location.unwrap_or(Location {
            start: (0, 0),
            end: (0, 0),
        });
        self.arity(
            &name,
            &normalized,
            applied.args.len(),
            at.spans.buffer.as_ref(),
            location,
        )
    }

    /// `validate_definition_type` of the instance or the singleton
    /// definition: the types of the methods and variables the class's own
    /// declarations write.
    fn members(&self, decls: &[At<'s>], singleton: bool) -> Check {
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
                                self.validate_method_type(
                                    self.spanned(site, i, overload, at.spans),
                                )?;
                            }
                        }
                    }
                    Member::Attr {
                        singleton: s, ty, ..
                    } if *s == singleton => {
                        self.validate_type(self.spanned(site, 0, *ty, at.spans), &mut Vec::new())?;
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
                self.validate_type(self.spanned(site, 0, ty, at.spans), &mut Vec::new())?;
            }
        }
        Ok(())
    }

    /// `validate_type_params`: each parameter's upper bound and default.
    fn type_params(&self, at: At<'s>, params: &[TypeId]) -> Check {
        let site = at.site();
        for (index, &param) in params.iter().enumerate() {
            let spanned = self.spanned(site, index, param, at.spans);
            let bounds = self
                .atom(param)
                .rsplit('|')
                .next()
                .unwrap_or("000")
                .as_bytes()
                .to_vec();
            let kids = self.types.node(param).kids.len();
            if bounds.first() == Some(&b'1') {
                self.validate_type(self.kid(spanned, 0), &mut vec![0])?;
            }
            if bounds.get(2) == Some(&b'1') && kids > 0 {
                self.validate_type(self.kid(spanned, kids - 1), &mut vec![kids as u32 - 1])?;
            }
        }
        Ok(())
    }

    fn interface(&self, at: At<'s>) -> Check {
        let Decl::Interface { name, params, .. } = at.decl else {
            return Ok(());
        };
        self.namespace(&name.render(self.types), at)?;
        for (index, member) in at.members().iter().enumerate() {
            let site = at.member_site(index);
            if let Member::Include(applied) = member {
                if let Some(normalized) = self
                    .entries
                    .normalized_type_name(&applied.name.render(self.types))
                {
                    let count = self.entries.type_params(&normalized).map_or(0, |p| p.len());
                    for spanned in self
                        .args(at, site, 0, &applied.args)
                        .into_iter()
                        .take(count)
                    {
                        self.variance_type(spanned, &mut Vec::new())?;
                    }
                }
            }
        }
        for (index, member) in at.members().iter().enumerate() {
            if let Member::Def { overloads, .. } = member {
                let site = at.member_site(index);
                for (i, &overload) in overloads.iter().enumerate() {
                    self.variance_method_type(self.spanned(site, i, overload, at.spans))?;
                }
            }
        }
        self.type_params(at, params)?;
        for (index, member) in at.members().iter().enumerate() {
            if let Member::Def { overloads, .. } = member {
                let site = at.member_site(index);
                for (i, &overload) in overloads.iter().enumerate() {
                    self.validate_method_type(self.spanned(site, i, overload, at.spans))?;
                }
            }
        }
        Ok(())
    }

    fn alias(&self, name: &str, at: At<'s>) -> Check {
        let Decl::TypeAlias { params, ty, .. } = at.decl else {
            return Ok(());
        };
        let site = at.site();
        if let Some(index) = name.rfind("::").filter(|&index| index > 0) {
            let outer = &name[..index];
            if self.entries.normalized_type_name(outer).is_none() {
                let location = site.and_then(|site| site.name).unwrap_or(Location {
                    start: (0, 0),
                    end: (0, 0),
                });
                return Err(unknown(
                    at.spans.buffer.as_ref(),
                    location,
                    &absolute(outer),
                ));
            }
        }
        self.type_params(at, params)?;
        let body = self.spanned(site, params.len(), *ty, at.spans);
        if !params.is_empty() {
            self.variance_type(body, &mut Vec::new())?;
        }
        self.validate_type(body, &mut Vec::new())
    }

    /// `RBS::Validator#validate_class_alias`, as far as the old name.
    fn class_alias(&self, at: At<'s>) -> Check {
        let (Decl::ClassAlias { old_name, .. } | Decl::ModuleAlias { old_name, .. }) = at.decl
        else {
            return Ok(());
        };
        let old_name = old_name.render(self.types);
        if self.entries.normalize_module_name(&old_name).is_some() {
            return Ok(());
        }
        let location = at
            .site()
            .and_then(|site| site.parts.first().copied())
            .unwrap_or(Location {
                start: (0, 0),
                end: (0, 0),
            });
        Err(unknown(at.spans.buffer.as_ref(), location, &old_name))
    }

    fn constant(&self, name: &str, at: At<'s>) -> Check {
        let Decl::Constant { ty, .. } = at.decl else {
            return Ok(());
        };
        self.namespace(name, at)?;
        self.validate_type(self.spanned(at.site(), 0, *ty, at.spans), &mut Vec::new())
    }
}

#[cfg(test)]
mod tests {
    use super::validate;
    use crate::ast;
    use crate::definition::Entries;
    use crate::env::Environment;
    use steep_types::Types;

    const CORE: &str = "
        class BasicObject
        end
        class Object < BasicObject
        end
        class Module
        end
        class Class < Module
        end
        class Integer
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
        validate(&resolved, &[1], &entries, &types)
            .remove(0)
            .into_iter()
            .map(|p| {
                format!(
                    "{}:{}-{}:{} {} {}",
                    p.location.start.0,
                    p.location.start.1,
                    p.location.end.0,
                    p.location.end.1,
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
            ["2:10-2:14 RBS::UnknownTypeName Cannot find type `Nope`"]
        );
    }

    #[test]
    fn a_variable_reports_the_name_made_absolute() {
        assert_eq!(
            problems("class A\n  @a: Nope\nend\n"),
            ["2:6-2:10 RBS::UnknownTypeName Cannot find type `::Nope`"]
        );
    }

    #[test]
    fn a_singleton_type_reports_where_the_whole_type_is_written() {
        assert_eq!(
            problems("class A\n  def self.a: () -> singleton(Nope)\nend\n"),
            ["2:20-2:35 RBS::UnknownTypeName Cannot find type `::Nope`"]
        );
    }

    #[test]
    fn a_generic_class_without_arguments_is_an_invalid_application() {
        assert_eq!(
            problems("class A\n  def a: () -> Array\nend\n"),
            ["2:15-2:20 RBS::InvalidTypeApplication Type `::Array` is generic but used as a non generic type"]
        );
    }

    #[test]
    fn an_extended_module_applied_to_arguments_reports_the_member() {
        assert_eq!(
            problems("class A\n  extend Comparable[Integer]\nend\n"),
            ["2:2-2:28 RBS::InvalidTypeApplication Type `::Comparable` is not generic but used as a generic type with 1 arguments"]
        );
    }

    #[test]
    fn a_constant_in_an_unknown_namespace_reports_the_declaration() {
        assert_eq!(
            problems("Nope::C: Integer\n"),
            ["1:0-1:16 RBS::UnknownTypeName Cannot find type `::Nope`"]
        );
    }

    #[test]
    fn a_super_class_argument_reports_the_name_as_written() {
        assert_eq!(
            problems("class A < Array[Nope]\nend\n"),
            ["1:16-1:20 RBS::UnknownTypeName Cannot find type `Nope`"]
        );
    }

    #[test]
    fn an_error_in_another_file_is_not_reported() {
        assert!(problems("class Integer\n  def a: () -> Integer\nend\n").is_empty());
    }
}
