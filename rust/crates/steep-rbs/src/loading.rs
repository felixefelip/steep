//! What keeps `SignatureService#update` from loading a project's
//! signatures: a syntax error (`SyntaxErrorStatus`), a declaration
//! `Environment#insert_rbs_decl` rejects or classes whose declarations
//! disagree on their parameters (`update_env`), and the errors building each
//! class's and interface's own ancestors raises (`AncestorErrorStatus`).
//! A target in either status checks none of its sources.

use std::rc::Rc;
use steep_types::collections::{HashMap, HashSet};

use steep_types::{TypeId, Types};

use crate::ast::{Applied, Decl, Location, Member, Namespace, Signature, Site, Spans};
use crate::definition::Entries;

/// One diagnostic of a signature file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Problem {
    pub buffer: Rc<str>,
    pub location: Location,
    pub severity: &'static str,
    pub code: &'static str,
    pub message: String,
}

pub const NOWHERE: Location = Location {
    start: (0, 0),
    end: (0, 0),
};

impl Problem {
    pub fn error(
        buffer: Option<&Rc<str>>,
        location: Location,
        code: &'static str,
        message: String,
    ) -> Problem {
        Problem {
            buffer: buffer.cloned().unwrap_or_else(|| Rc::from("-")),
            location,
            severity: "ERROR",
            code,
            message,
        }
    }

    pub fn unknown(buffer: Option<&Rc<str>>, location: Location, name: &str) -> Problem {
        Problem::error(
            buffer,
            location,
            "RBS::UnknownTypeName",
            format!("Cannot find type `{name}`"),
        )
    }
}

fn site<'s>(spans: &'s Spans, path: &[u32]) -> Option<&'s Site> {
    spans.sites.get(path)
}

fn site_location(spans: &Spans, path: &[u32]) -> Location {
    site(spans, path).map_or(NOWHERE, |site| site.location)
}

/// `Diagnostic::Signature::SyntaxError` of `source`, the file `name` holds,
/// if it does not parse.
pub fn syntax_error(source: &str, name: &str) -> Option<(Location, String)> {
    let error = crate::fragment::signature_error(source)?;
    let position = |offset: usize| {
        let before = &source[..offset.min(source.len())];
        let line = before.matches('\n').count() as u32 + 1;
        let column = before.rsplit('\n').next().unwrap_or("").chars().count() as u32;
        (line, column)
    };
    let location = Location {
        start: position(error.begin),
        end: position(error.end),
    };
    let text = source.get(error.begin..error.end).unwrap_or("");
    let message = format!(
        "{name}:{}:{}...{}:{}: Syntax error: {}, token=`{text}` ({})",
        location.start.0,
        location.start.1,
        location.end.0,
        location.end.1,
        error.message,
        error.token
    );
    Some((location, message))
}

/// `Diagnostic::Signature::UnexpectedError` of a file that is not UTF-8, on
/// the whole of it, each invalid byte a character.
pub fn invalid_encoding(source: &[u8], buffer: &Rc<str>) -> Problem {
    let line = source.iter().filter(|&&byte| byte == b'\n').count() as u32 + 1;
    let last = source.rsplit(|&byte| byte == b'\n').next().unwrap_or(&[]);
    let column: usize = last
        .utf8_chunks()
        .map(|chunk| chunk.valid().chars().count() + chunk.invalid().len())
        .sum();
    Problem::error(
        Some(buffer),
        Location {
            start: (1, 0),
            end: (line, column as u32),
        },
        "RBS::UnexpectedError",
        "Unexpected error: invalid byte sequence in UTF-8".to_string(),
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Entry {
    Class,
    Module,
    Constant,
    Alias,
}

/// `Environment#add_source` of each signature in order, then
/// `validate_type_params`: what they raise for the `project` files, the
/// library ones loaded before them taken as they are.
pub fn environment_errors(signatures: &[(&Signature, bool)], types: &mut Types) -> Vec<Problem> {
    let mut env = Inserted::default();
    let mut problems = Vec::new();
    for (signature, project) in signatures {
        for (index, decl) in signature.decls.iter().enumerate() {
            let path = vec![index as u32];
            if let Err(problem) =
                env.insert(decl, &signature.spans, &path, &Namespace::root(), types)
            {
                if *project {
                    problems.push(problem);
                }
                break;
            }
        }
    }
    if let Some(problem) = env.generic_mismatch(types) {
        problems.push(problem);
    }
    problems
}

/// A declaration, the spans of its file, and its site.
type Written<'s> = (&'s Decl, &'s Spans, Vec<u32>);

/// The declarations `insert_rbs_decl` has seen, by name.
#[derive(Default)]
struct Inserted<'s> {
    constants: HashMap<String, Entry>,
    interfaces: HashSet<String>,
    aliases: HashSet<String>,
    globals: HashSet<String>,
    /// Each class's and module's declarations, in order, for
    /// `validate_type_params`.
    classes: Vec<(String, Vec<Written<'s>>)>,
    class_index: HashMap<String, usize>,
}

fn duplicated(spans: &Spans, path: &[u32], name: &str) -> Problem {
    Problem::error(
        spans.buffer.as_ref(),
        site_location(spans, path),
        "RBS::DuplicatedDeclaration",
        format!("Declaration of `{name}` is duplicated"),
    )
}

impl<'s> Inserted<'s> {
    fn insert(
        &mut self,
        decl: &'s Decl,
        spans: &'s Spans,
        path: &[u32],
        namespace: &Namespace,
        types: &Types,
    ) -> Result<(), Problem> {
        match decl {
            Decl::Class { name, members, .. } | Decl::Module { name, members, .. } => {
                let full = name.with_prefix(namespace);
                let key = full.render(types);
                let kind = if matches!(decl, Decl::Class { .. }) {
                    Entry::Class
                } else {
                    Entry::Module
                };
                match self.constants.get(&key) {
                    Some(&existing) if existing != kind => {
                        return Err(duplicated(spans, path, &key))
                    }
                    Some(_) => {}
                    None => {
                        self.constants.insert(key.clone(), kind);
                    }
                }
                let at = *self.class_index.entry(key.clone()).or_insert_with(|| {
                    self.classes.push((key.clone(), Vec::new()));
                    self.classes.len() - 1
                });
                self.classes[at].1.push((decl, spans, path.to_vec()));
                let inner = full.to_namespace();
                for (index, member) in members.iter().enumerate() {
                    if let Member::Decl(nested) = member {
                        let mut nested_path = path.to_vec();
                        nested_path.push(index as u32);
                        self.insert(nested, spans, &nested_path, &inner, types)?;
                    }
                }
            }
            Decl::Interface { name, .. } => {
                let key = name.with_prefix(namespace).render(types);
                if !self.interfaces.insert(key.clone()) {
                    return Err(duplicated(spans, path, &key));
                }
            }
            Decl::TypeAlias { name, .. } => {
                let key = name.with_prefix(namespace).render(types);
                if !self.aliases.insert(key.clone()) {
                    return Err(duplicated(spans, path, &key));
                }
            }
            Decl::Constant { name, .. } => {
                let key = name.with_prefix(namespace).render(types);
                if self.constants.contains_key(&key) {
                    return Err(duplicated(spans, path, &key));
                }
                self.constants.insert(key, Entry::Constant);
            }
            Decl::Global { name, .. } => {
                let key = types.text(*name).to_string();
                if !self.globals.insert(key.clone()) {
                    return Err(duplicated(spans, path, &key));
                }
            }
            Decl::ClassAlias { new_name, .. } | Decl::ModuleAlias { new_name, .. } => {
                let key = new_name.with_prefix(namespace).render(types);
                if self.constants.contains_key(&key) {
                    return Err(duplicated(spans, path, &key));
                }
                self.constants.insert(key, Entry::Alias);
            }
        }
        Ok(())
    }

    /// `Environment#validate_type_params`: the first declaration of a class
    /// whose parameters differ from its first declaration's but by name.
    fn generic_mismatch(&self, types: &mut Types) -> Option<Problem> {
        for (name, decls) in &self.classes {
            let params = |decl: &Decl| match decl {
                Decl::Class { params, .. } | Decl::Module { params, .. } => params.clone(),
                _ => Vec::new(),
            };
            let Some(((first, _, _), rest)) = decls.split_first() else {
                continue;
            };
            let first_params = params(first);
            let first_names: Vec<String> =
                first_params.iter().map(|&p| param_name(types, p)).collect();
            for (decl, spans, path) in rest {
                let other = params(decl);
                let same = other.len() == first_params.len() && {
                    let names: Vec<String> = other.iter().map(|&p| param_name(types, p)).collect();
                    let renames: HashMap<String, String> =
                        names.into_iter().zip(first_names.iter().cloned()).collect();
                    other
                        .iter()
                        .zip(&first_params)
                        .all(|(&o, &f)| renamed(types, o, &renames) == f)
                };
                if !same {
                    return Some(Problem::error(
                        spans.buffer.as_ref(),
                        site_location(spans, path),
                        "RBS::GenericParameterMismatch",
                        format!("Different generic parameters are specified across definitions of `{name}`"),
                    ));
                }
            }
        }
        None
    }
}

fn param_name(types: &Types, param: TypeId) -> String {
    let atom = types.text(types.node(param).atom);
    atom.split('|').next().unwrap_or("").to_string()
}

/// `AST::TypeParam.rename`: `ty` with each variable `renames` names, and a
/// parameter's own name, renamed.
fn renamed(types: &mut Types, ty: TypeId, renames: &HashMap<String, String>) -> TypeId {
    let node = types.node(ty);
    let (kind, atom, kids) = (node.kind, node.atom, node.kids.to_vec());
    let kind_text = types.text(kind).to_string();
    let atom_text = types.text(atom).to_string();
    let atom_text = match kind_text.as_str() {
        "Variable" => renames.get(&atom_text).cloned().unwrap_or(atom_text),
        "TypeParam" => {
            let (name, rest) = atom_text.split_once('|').unwrap_or((&atom_text, ""));
            let name = renames.get(name).map_or(name, String::as_str);
            format!("{name}|{rest}")
        }
        _ => atom_text,
    };
    let kids: Vec<TypeId> = kids
        .into_iter()
        .map(|kid| renamed(types, kid, renames))
        .collect();
    let atom = types.symbol(&atom_text);
    types.intern(kind, atom, &kids)
}

/// A class or interface declaration of the resolved signatures, with where
/// it is written.
struct Declared<'s> {
    decl: &'s Decl,
    spans: &'s Spans,
    path: Vec<u32>,
}

fn collect_one<'s>(
    decl: &'s Decl,
    spans: &'s Spans,
    path: Vec<u32>,
    namespace: &Namespace,
    types: &Types,
    out: &mut Vec<(String, Declared<'s>)>,
) {
    let (name, members) = match decl {
        Decl::Class { name, members, .. } | Decl::Module { name, members, .. } => {
            (name, members.as_slice())
        }
        Decl::Interface { name, .. } => (name, &[][..]),
        _ => return,
    };
    let full = name.with_prefix(namespace);
    out.push((
        full.render(types),
        Declared {
            decl,
            spans,
            path: path.clone(),
        },
    ));
    let inner = full.to_namespace();
    for (i, member) in members.iter().enumerate() {
        if let Member::Decl(d) = member {
            let mut nested_path = path.clone();
            nested_path.push(i as u32);
            collect_one(d, spans, nested_path, &inner, types, out);
        }
    }
}

/// `one_instance_ancestors`, `one_singleton_ancestors` and
/// `one_interface_ancestors` of every class and interface of the resolved
/// `signatures`: the first error each raises, without repeats.
pub fn ancestor_errors(
    signatures: &[&Signature],
    entries: &Entries,
    types: &Types,
) -> Vec<Problem> {
    let mut declared: Vec<(String, Declared)> = Vec::new();
    for signature in signatures {
        for (index, decl) in signature.decls.iter().enumerate() {
            collect_one(
                decl,
                &signature.spans,
                vec![index as u32],
                &Namespace::root(),
                types,
                &mut declared,
            );
        }
    }
    let mut classes: Vec<(String, Vec<&Declared>)> = Vec::new();
    let mut at: HashMap<String, usize> = HashMap::default();
    let mut interfaces = Vec::new();
    for (name, d) in &declared {
        if matches!(d.decl, Decl::Interface { .. }) {
            interfaces.push(d);
            continue;
        }
        let index = *at.entry(name.clone()).or_insert_with(|| {
            classes.push((name.clone(), Vec::new()));
            classes.len() - 1
        });
        classes[index].1.push(d);
    }
    let checker = Ancestors { entries, types };
    let mut problems: Vec<Problem> = Vec::new();
    let mut push = |problem: Option<Problem>| {
        if let Some(problem) = problem {
            if !problems.contains(&problem) {
                problems.push(problem);
            }
        }
    };
    for (name, decls) in &classes {
        push(checker.instance(name, decls).err());
        push(checker.singleton(name, decls).err());
    }
    for d in interfaces {
        push(checker.interface(d).err());
    }
    problems
}

struct Ancestors<'e> {
    entries: &'e Entries,
    types: &'e Types,
}

impl Ancestors<'_> {
    fn primary<'d>(&self, decls: &[&'d Declared<'d>]) -> &'d Declared<'d> {
        decls
            .iter()
            .find(|d| {
                matches!(
                    d.decl,
                    Decl::Class {
                        super_class: Some(_),
                        ..
                    }
                )
            })
            .copied()
            .unwrap_or(decls[0])
    }

    /// `validate_super_class!`.
    fn super_classes(&self, name: &str, decls: &[&Declared]) -> Result<(), Problem> {
        let supers: Vec<&Applied> = decls
            .iter()
            .filter_map(|d| match d.decl {
                Decl::Class {
                    super_class: Some(s),
                    ..
                } => Some(s),
                _ => None,
            })
            .collect();
        let mut distinct: Vec<(String, Vec<TypeId>)> = Vec::new();
        for s in supers {
            let key = (s.name.render(self.types), s.args.clone());
            if !distinct.contains(&key) {
                distinct.push(key);
            }
        }
        if distinct.len() > 1 {
            let primary = self.primary(decls);
            return Err(Problem::error(
                primary.spans.buffer.as_ref(),
                site_location(primary.spans, &primary.path),
                "RBS::SuperclassMismatch",
                format!("Different superclasses are specified for `{name}`"),
            ));
        }
        Ok(())
    }

    /// The super class's checks both ancestor builders make, and with
    /// `arity` the instance one's `check2!`.
    fn super_class(&self, name: &str, decls: &[&Declared], arity: bool) -> Result<(), Problem> {
        if !matches!(decls[0].decl, Decl::Class { .. }) {
            return Ok(());
        }
        self.super_classes(name, decls)?;
        if name == "::BasicObject" {
            return Ok(());
        }
        let primary = self.primary(decls);
        let Decl::Class { super_class, .. } = primary.decl else {
            return Ok(());
        };
        let super_name = super_class
            .as_ref()
            .map_or("::Object".to_string(), |s| s.name.render(self.types));
        let buffer = primary.spans.buffer.as_ref();
        if self.entries.normalize_module_name(&super_name).is_none() {
            return Err(Problem::unknown(
                buffer,
                site_location(primary.spans, &primary.path),
                &super_name,
            ));
        }
        let Some(super_class) = super_class else {
            return Ok(());
        };
        let location = site(primary.spans, &primary.path)
            .and_then(|site| site.parts.first().copied())
            .unwrap_or(NOWHERE);
        let normalized = self
            .entries
            .normalize_module_name(&super_name)
            .unwrap_or_default();
        if self.entries.is_module(&normalized) {
            return Err(Problem::error(
                buffer,
                location,
                "RBS::InheritModuleError",
                format!("Cannot inherit from a module `{super_name}`"),
            ));
        }
        if arity {
            check_arity(
                self.entries,
                &super_name,
                &normalized,
                super_class.args.len(),
                buffer,
                location,
            )?;
        }
        Ok(())
    }

    fn instance(&self, name: &str, decls: &[&Declared]) -> Result<(), Problem> {
        self.super_class(name, decls, true)?;
        for d in decls {
            let Decl::Module { self_types, .. } = d.decl else {
                continue;
            };
            for (index, self_type) in self_types.iter().enumerate() {
                let type_name = self_type.name.render(self.types);
                let location = site(d.spans, &d.path)
                    .and_then(|site| site.parts.get(index).copied())
                    .unwrap_or(NOWHERE);
                let buffer = d.spans.buffer.as_ref();
                let Some(normalized) = self.entries.normalized_type_name(&type_name) else {
                    return Err(Problem::unknown(buffer, location, &type_name));
                };
                check_arity(
                    self.entries,
                    &type_name,
                    &normalized,
                    self_type.args.len(),
                    buffer,
                    location,
                )?;
            }
        }
        self.mixins(name, decls, &["include", "prepend"])
    }

    fn singleton(&self, name: &str, decls: &[&Declared]) -> Result<(), Problem> {
        self.super_class(name, decls, false)?;
        self.mixins(name, decls, &["extend"])
    }

    fn interface(&self, d: &Declared) -> Result<(), Problem> {
        let Decl::Interface { members, .. } = d.decl else {
            return Ok(());
        };
        for (index, member) in members.iter().enumerate() {
            if let Member::Include(applied) = member {
                let mixin = applied.name.render(self.types);
                if self.entries.normalized_type_name(&mixin).is_none() {
                    let mut path = d.path.clone();
                    path.push(index as u32);
                    return Err(Problem::unknown(
                        d.spans.buffer.as_ref(),
                        site_location(d.spans, &path),
                        &mixin,
                    ));
                }
            }
        }
        Ok(())
    }

    /// `mixin_ancestors0`: `MixinClassError` and `NoMixinFoundError` of the
    /// mixins `kinds` names, each declaration's in order.
    fn mixins(&self, name: &str, decls: &[&Declared], kinds: &[&str]) -> Result<(), Problem> {
        for d in decls {
            let members = match d.decl {
                Decl::Class { members, .. } | Decl::Module { members, .. } => members,
                _ => continue,
            };
            for (index, member) in members.iter().enumerate() {
                let (kind, applied) = match member {
                    Member::Include(a) => ("include", a),
                    Member::Prepend(a) => ("prepend", a),
                    Member::Extend(a) => ("extend", a),
                    _ => continue,
                };
                if !kinds.contains(&kind) {
                    continue;
                }
                let mixin = applied.name.render(self.types);
                let mut path = d.path.clone();
                path.push(index as u32);
                let buffer = d.spans.buffer.as_ref();
                let location = site_location(d.spans, &path);
                let interface = mixin
                    .rsplit("::")
                    .next()
                    .is_some_and(|last| last.starts_with('_'));
                if interface {
                    if kind == "prepend" {
                        continue;
                    }
                    if self.entries.normalized_type_name(&mixin).is_none() {
                        return Err(Problem::unknown(buffer, location, &mixin));
                    }
                    continue;
                }
                if let Some(normalized) = self.entries.normalize_module_name(&mixin) {
                    if !self.entries.is_module(&normalized) {
                        return Err(Problem::error(
                            buffer,
                            location,
                            "RBS::MixinClassError",
                            format!(
                                "Cannot {kind} a class `{mixin}` in the definition of `{name}`"
                            ),
                        ));
                    }
                } else {
                    return Err(Problem::unknown(buffer, location, &mixin));
                }
            }
        }
        Ok(())
    }
}

/// `InvalidTypeApplicationError.check!`.
pub fn check_arity(
    entries: &Entries,
    name: &str,
    normalized: &str,
    args: usize,
    buffer: Option<&Rc<str>>,
    location: Location,
) -> Result<(), Problem> {
    let params = entries.type_params(normalized).unwrap_or(&[]);
    let min = params.iter().filter(|p| !p.has_default()).count();
    let max = params.len();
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
    Err(Problem::error(
        buffer,
        location,
        "RBS::InvalidTypeApplication",
        message,
    ))
}
