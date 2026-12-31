//! Signatures read out of `ruby-rbs`'s tree into values that outlive the
//! parser: declarations, members, and types interned in a `steep_types::Types`
//! store with the kinds and atoms `rust/scripts/canon.rb` renders.

use ruby_rbs::node::{
    parse, AliasKind, AttrIvarName, AttributeKind, AttributeVisibility, BlockTypeNode,
    MethodDefinitionKind, MethodDefinitionVisibility, Node, NodeList, TypeNameNode,
    TypeParamVariance,
};
use std::rc::Rc;
use steep_types::collections::HashMap;

use steep_types::{Symbol, TypeId, Types};

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Namespace {
    pub absolute: bool,
    pub path: Vec<Symbol>,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct TypeName {
    pub namespace: Namespace,
    pub name: Symbol,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NameKind {
    Class,
    Interface,
    Alias,
}

impl Namespace {
    pub fn root() -> Namespace {
        Namespace {
            absolute: true,
            path: Vec::new(),
        }
    }

    /// `Namespace#+`.
    pub fn plus(&self, other: &Namespace) -> Namespace {
        if other.absolute {
            return other.clone();
        }
        let mut path = self.path.clone();
        path.extend(other.path.iter().copied());
        Namespace {
            absolute: self.absolute,
            path,
        }
    }

    pub fn absolute(&self) -> Namespace {
        Namespace {
            absolute: true,
            path: self.path.clone(),
        }
    }

    pub fn to_type_name(&self) -> Option<TypeName> {
        let (name, parent) = self.path.split_last()?;
        Some(TypeName {
            namespace: Namespace {
                absolute: self.absolute,
                path: parent.to_vec(),
            },
            name: *name,
        })
    }

    pub fn render(&self, types: &Types) -> String {
        let mut out = String::new();
        if self.absolute {
            out.push_str("::");
        }
        for segment in &self.path {
            out.push_str(types.text(*segment));
            out.push_str("::");
        }
        out
    }
}

impl TypeName {
    pub fn parse(text: &str, types: &mut Types) -> TypeName {
        let (absolute, rest) = match text.strip_prefix("::") {
            Some(rest) => (true, rest),
            None => (false, text),
        };
        let mut segments: Vec<Symbol> = rest
            .split("::")
            .map(|segment| types.symbol(segment))
            .collect();
        let name = segments.pop().expect("a type name has a last segment");
        TypeName {
            namespace: Namespace {
                absolute,
                path: segments,
            },
            name,
        }
    }

    pub fn render(&self, types: &Types) -> String {
        format!("{}{}", self.namespace.render(types), types.text(self.name))
    }

    pub fn kind(&self, types: &Types) -> NameKind {
        let name = types.text(self.name);
        match name.chars().next() {
            Some('_') => NameKind::Interface,
            Some(c) if c.is_ascii_lowercase() => NameKind::Alias,
            _ => NameKind::Class,
        }
    }

    pub fn is_absolute(&self) -> bool {
        self.namespace.absolute
    }

    /// `TypeName#with_prefix`.
    pub fn with_prefix(&self, namespace: &Namespace) -> TypeName {
        TypeName {
            namespace: namespace.plus(&self.namespace),
            name: self.name,
        }
    }

    pub fn to_namespace(&self) -> Namespace {
        let mut path = self.namespace.path.clone();
        path.push(self.name);
        Namespace {
            absolute: self.namespace.absolute,
            path,
        }
    }

    pub fn absolute(&self) -> TypeName {
        TypeName {
            namespace: self.namespace.absolute(),
            name: self.name,
        }
    }

    /// `TypeName#+`.
    pub fn plus(&self, other: &TypeName) -> TypeName {
        if other.is_absolute() {
            return other.clone();
        }
        TypeName {
            namespace: self.to_namespace().plus(&other.namespace),
            name: other.name,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Applied {
    pub name: TypeName,
    pub args: Vec<TypeId>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Visibility {
    Unspecified,
    Public,
    Private,
}

impl Visibility {
    pub fn as_str(self) -> &'static str {
        match self {
            Visibility::Unspecified => "-",
            Visibility::Public => "public",
            Visibility::Private => "private",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MethodKind {
    Instance,
    Singleton,
    SingletonInstance,
}

impl MethodKind {
    pub fn as_str(self) -> &'static str {
        match self {
            MethodKind::Instance => "instance",
            MethodKind::Singleton => "singleton",
            MethodKind::SingletonInstance => "singleton_instance",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AttrWhich {
    Reader,
    Writer,
    Accessor,
}

impl AttrWhich {
    pub fn as_str(self) -> &'static str {
        match self {
            AttrWhich::Reader => "attr_reader",
            AttrWhich::Writer => "attr_writer",
            AttrWhich::Accessor => "attr_accessor",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ivar {
    Default,
    None,
    Named(String),
}

#[derive(Clone, Debug)]
pub enum Member {
    Decl(Decl),
    Def {
        kind: MethodKind,
        name: Symbol,
        visibility: Visibility,
        overloading: bool,
        overloads: Vec<TypeId>,
        annotations: Vec<String>,
        overload_annotations: Vec<Vec<String>>,
        locations: Rc<TypeLocations>,
    },
    Attr {
        which: AttrWhich,
        singleton: bool,
        name: Symbol,
        ivar: Ivar,
        visibility: Visibility,
        ty: TypeId,
        annotations: Vec<String>,
        locations: Rc<TypeLocations>,
    },
    Alias {
        singleton: bool,
        new_name: Symbol,
        old_name: Symbol,
        annotations: Vec<String>,
    },
    Include(Applied),
    Extend(Applied),
    Prepend(Applied),
    InstanceVariable {
        name: Symbol,
        ty: TypeId,
    },
    ClassInstanceVariable {
        name: Symbol,
        ty: TypeId,
    },
    ClassVariable {
        name: Symbol,
        ty: TypeId,
    },
    Public,
    Private,
}

#[derive(Clone, Debug)]
pub enum Decl {
    Class {
        name: TypeName,
        params: Vec<TypeId>,
        super_class: Option<Applied>,
        members: Vec<Member>,
        annotations: Vec<String>,
    },
    Module {
        name: TypeName,
        params: Vec<TypeId>,
        self_types: Vec<Applied>,
        members: Vec<Member>,
        annotations: Vec<String>,
    },
    Interface {
        name: TypeName,
        params: Vec<TypeId>,
        members: Vec<Member>,
        annotations: Vec<String>,
    },
    TypeAlias {
        name: TypeName,
        params: Vec<TypeId>,
        ty: TypeId,
        annotations: Vec<String>,
    },
    Constant {
        name: TypeName,
        ty: TypeId,
        annotations: Vec<String>,
    },
    Global {
        name: Symbol,
        ty: TypeId,
        annotations: Vec<String>,
    },
    ClassAlias {
        new_name: TypeName,
        old_name: TypeName,
        annotations: Vec<String>,
    },
    ModuleAlias {
        new_name: TypeName,
        old_name: TypeName,
        annotations: Vec<String>,
    },
}

#[derive(Clone, Debug)]
pub enum UseClause {
    Single {
        name: TypeName,
        new_name: Option<Symbol>,
    },
    Wildcard {
        namespace: Namespace,
    },
}

/// `RBS::Location`: lines from 1, columns in characters from 0.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Location {
    pub start: (u32, u32),
    pub end: (u32, u32),
}

/// Each reference a type holds, by the child indices that lead to it.
pub type Located = Vec<(Vec<u32>, Location)>;

/// Where a member's class, interface and alias types are written. Each is
/// found by the child indices that lead to it from its overload's method
/// type, or from the attribute's type.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct TypeLocations {
    pub buffer: Option<Rc<str>>,
    pub types: Vec<Located>,
    /// Where each overload's method type starts, or the attribute: the
    /// `location` of the `RBS::MethodType` each defines.
    pub starts: Vec<(u32, u32)>,
}

impl TypeLocations {
    /// `Location#to_s` of the type at `path` in type `index`.
    pub fn text(&self, index: usize, path: &[u32]) -> Option<String> {
        let (_, location) = self.types.get(index)?.iter().find(|(at, _)| at == path)?;
        Some(format!(
            "{}:{}:{}...{}:{}",
            self.buffer.as_deref().unwrap_or("-"),
            location.start.0,
            location.start.1,
            location.end.0,
            location.end.1
        ))
    }
}

/// Where a declaration or member is written, and every node of each type
/// it holds, as `RBS::Location`s keep them.
#[derive(Clone, Debug)]
pub struct Site {
    pub location: Location,
    pub name: Option<Location>,
    /// A class's super class, a module's self types, an alias's old name.
    pub parts: Vec<Location>,
    /// Each type held, in the order the declaration lists them: a class's
    /// parameters then its super class's arguments, a module's parameters
    /// then its self types' arguments, an interface's or type alias's
    /// parameters then the alias's body, each overload of a method, a
    /// mixin's arguments.
    pub types: Vec<TypeSpans>,
}

/// Where each node of a type is written, and where the name of each of its
/// class, interface, alias and singleton nodes is.
#[derive(Clone, Debug, Default)]
pub struct TypeSpans {
    pub nodes: Located,
    pub names: Located,
}

/// Each declaration's and member's `Site`, by the indices that lead to it
/// from the signature's declarations through each declaration's members.
#[derive(Clone, Debug, Default)]
pub struct Spans {
    pub buffer: Option<Rc<str>>,
    pub sites: HashMap<Vec<u32>, Site>,
}

#[derive(Clone, Debug, Default)]
pub struct Signature {
    pub resolve_type_names: Option<bool>,
    pub uses: Vec<Vec<UseClause>>,
    pub decls: Vec<Decl>,
    pub spans: Rc<Spans>,
}

pub fn read(source: &str, types: &mut Types) -> Result<Signature, String> {
    read_buffer(source, None, types)
}

/// `read` of the file `buffer` names, which the locations it keeps name.
pub fn read_buffer(
    source: &str,
    buffer: Option<&str>,
    types: &mut Types,
) -> Result<Signature, String> {
    let parsed = parse(source)?;
    let mut reader = Reader::new(source, types);
    reader.buffer = buffer.map(Rc::from);
    let mut signature = Signature {
        resolve_type_names: crate::resolve_type_names(source),
        ..Signature::default()
    };
    for directive in parsed.directives().iter() {
        signature.uses.push(reader.directive(&directive)?);
    }
    for (index, declaration) in parsed.declarations().iter().enumerate() {
        reader.site.push(index as u32);
        signature.decls.push(reader.declaration(&declaration)?);
        reader.site.pop();
    }
    signature.spans = Rc::new(Spans {
        buffer: reader.buffer.clone(),
        sites: std::mem::take(&mut reader.sites),
    });
    Ok(signature)
}

/// One type node, as `read` reads the types of a signature.
pub fn read_type(node: &Node<'_>, source: &str, types: &mut Types) -> Result<TypeId, String> {
    Reader::new(source, types).ty(node)
}

fn flag(value: bool) -> char {
    if value {
        '1'
    } else {
        '0'
    }
}

/// What each `%a{…}` in `list` says.
fn annotations(list: &NodeList<'_>) -> Vec<String> {
    list.iter()
        .filter_map(|node| match node {
            Node::Annotation(annotation) => Some(annotation.string().as_str().to_string()),
            _ => None,
        })
        .collect()
}

fn escape(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '(' => out.push_str("\\("),
            ')' => out.push_str("\\)"),
            ' ' => out.push_str("\\s"),
            ',' => out.push_str("\\c"),
            '?' => out.push_str("\\q"),
            other => out.push(other),
        }
    }
    out
}

fn integer(representation: &str) -> Result<String, String> {
    let digits: String = representation.chars().filter(|c| *c != '_').collect();
    let (negative, digits) = match digits.strip_prefix('-') {
        Some(rest) => (true, rest.to_string()),
        None => (
            false,
            digits.strip_prefix('+').unwrap_or(&digits).to_string(),
        ),
    };
    let lower = digits.to_ascii_lowercase();
    let value = if let Some(hex) = lower.strip_prefix("0x") {
        i128::from_str_radix(hex, 16)
    } else if let Some(bin) = lower.strip_prefix("0b") {
        i128::from_str_radix(bin, 2)
    } else if let Some(oct) = lower.strip_prefix("0o") {
        i128::from_str_radix(oct, 8)
    } else if lower.len() > 1 && lower.starts_with('0') {
        i128::from_str_radix(&lower[1..], 8)
    } else {
        lower.parse::<i128>()
    }
    .map_err(|_| format!("bad integer literal {representation}"))?;
    Ok(if negative {
        (-value).to_string()
    } else {
        value.to_string()
    })
}

fn attr_visibility(visibility: AttributeVisibility) -> Visibility {
    match visibility {
        AttributeVisibility::Public => Visibility::Public,
        AttributeVisibility::Private => Visibility::Private,
        _ => Visibility::Unspecified,
    }
}

struct Reader<'s, 't> {
    source: &'s str,
    types: &'t mut Types,
    // The type parameters in scope, innermost last. The vendored parser reads a
    // bare name that a later parameter of the same list declares as a class;
    // RBS 4.2 reads it as that variable.
    scope: Vec<Vec<String>>,
    buffer: Option<Rc<str>>,
    /// Where each line starts, by byte offset.
    line_starts: Vec<usize>,
    /// The child indices from the type being located down to the one read.
    path: Vec<u32>,
    located: Option<Located>,
    /// Every type node read while a `spanned` read is under way.
    spanned: Option<TypeSpans>,
    /// The indices from the signature's declarations to the one being read.
    site: Vec<u32>,
    sites: HashMap<Vec<u32>, Site>,
}

impl<'s, 't> Reader<'s, 't> {
    fn new(source: &'s str, types: &'t mut Types) -> Reader<'s, 't> {
        let line_starts = std::iter::once(0)
            .chain(source.match_indices('\n').map(|(at, _)| at + 1))
            .collect();
        Reader {
            source,
            types,
            scope: Vec::new(),
            buffer: None,
            line_starts,
            path: Vec::new(),
            located: None,
            spanned: None,
            site: Vec::new(),
            sites: HashMap::default(),
        }
    }
}

impl Reader<'_, '_> {
    fn position(&self, offset: usize) -> (u32, u32) {
        let line = self.line_starts.partition_point(|&start| start <= offset) - 1;
        let start = self.line_starts[line];
        let column = self
            .source
            .get(start..offset)
            .map_or(0, |text| text.chars().count());
        (line as u32 + 1, column as u32)
    }

    fn location(&self, range: ruby_rbs::node::RBSLocationRange) -> Location {
        Location {
            start: self.position(range.start() as usize),
            end: self.position(range.end() as usize),
        }
    }

    fn locate(&mut self, range: ruby_rbs::node::RBSLocationRange) {
        let location = self.location(range);
        if let Some(located) = &mut self.located {
            located.push((self.path.clone(), location));
        }
    }

    /// The type read at child `index` of the one being read.
    fn kid(&mut self, index: usize, node: &Node<'_>) -> Result<TypeId, String> {
        self.path.push(index as u32);
        let result = self.ty(node);
        self.path.pop();
        result
    }

    /// What `read` reads, with where each type node it reads is written,
    /// by the child indices that lead to it.
    fn spanned<T>(
        &mut self,
        read: impl FnOnce(&mut Self) -> Result<T, String>,
    ) -> Result<(T, TypeSpans), String> {
        let outer = self.spanned.replace(TypeSpans::default());
        let path = std::mem::take(&mut self.path);
        let result = read(self);
        self.path = path;
        let spanned = std::mem::replace(&mut self.spanned, outer).unwrap_or_default();
        Ok((result?, spanned))
    }

    fn spanned_list(
        &mut self,
        list: &NodeList<'_>,
    ) -> Result<(Vec<TypeId>, Vec<TypeSpans>), String> {
        let mut ids = Vec::new();
        let mut spans = Vec::new();
        for node in list.iter() {
            let (id, spanned) = self.spanned(|reader| reader.ty(&node))?;
            ids.push(id);
            spans.push(spanned);
        }
        Ok((ids, spans))
    }

    fn spanned_applied(
        &mut self,
        name: &TypeNameNode<'_>,
        args: &NodeList<'_>,
        types: &mut Vec<TypeSpans>,
    ) -> Result<Applied, String> {
        let (args, spans) = self.spanned_list(args)?;
        types.extend(spans);
        Ok(Applied {
            name: self.type_name(name),
            args,
        })
    }

    fn site(
        &mut self,
        location: ruby_rbs::node::RBSLocationRange,
        name: Option<ruby_rbs::node::RBSLocationRange>,
        parts: Vec<Location>,
        types: Vec<TypeSpans>,
    ) {
        let site = Site {
            location: self.location(location),
            name: name.map(|name| self.location(name)),
            parts,
            types,
        };
        self.sites.insert(self.site.clone(), site);
    }

    /// A member's type, with where its references are written.
    fn located(&mut self, node: &Node<'_>) -> Result<(TypeId, Located), String> {
        self.located = Some(Vec::new());
        let result = self.ty(node);
        let located = self.located.take().unwrap_or_default();
        Ok((result?, located))
    }

    fn type_locations(&self, types: Vec<Located>, starts: Vec<(u32, u32)>) -> Rc<TypeLocations> {
        Rc::new(TypeLocations {
            buffer: self.buffer.clone(),
            types,
            starts,
        })
    }

    fn type_name(&mut self, name: &TypeNameNode<'_>) -> TypeName {
        let namespace = name.namespace();
        let path = namespace
            .path()
            .iter()
            .filter_map(|segment| match segment {
                Node::Symbol(symbol) => Some(self.types.symbol(symbol.as_str())),
                _ => None,
            })
            .collect();
        TypeName {
            namespace: Namespace {
                absolute: namespace.absolute(),
                path,
            },
            name: self.types.symbol(name.name().as_str()),
        }
    }

    fn intern(&mut self, kind: &str, atom: &str, kids: &[TypeId]) -> TypeId {
        let (kind, atom) = (self.types.symbol(kind), self.types.symbol(atom));
        self.types.intern(kind, atom, kids)
    }

    fn list(&mut self, list: &NodeList<'_>) -> Result<Vec<TypeId>, String> {
        list.iter()
            .enumerate()
            .map(|(index, node)| self.kid(index, &node))
            .collect()
    }

    fn applied_type(
        &mut self,
        kind: &str,
        name: &TypeNameNode<'_>,
        args: &NodeList<'_>,
    ) -> Result<TypeId, String> {
        let rendered = self.type_name(name).render(self.types);
        let args = self.list(args)?;
        Ok(self.intern(kind, &rendered, &args))
    }

    fn value(&self, node: &Node<'_>) -> Result<String, String> {
        Ok(match node {
            Node::Integer(integer_node) => format!(
                "i:{}",
                integer(integer_node.string_representation().as_str())?
            ),
            Node::String(string) => format!("s:{}", escape(string.string().as_str())),
            Node::Symbol(symbol) => format!("y:{}", escape(symbol.as_str())),
            Node::Bool(boolean) => format!("b:{}", boolean.value()),
            _ => return Err("unexpected literal".to_string()),
        })
    }

    fn block(&mut self, block: &BlockTypeNode<'_>) -> Result<TypeId, String> {
        let self_type = block.self_type();
        let atom = format!("{}{}", flag(block.required()), flag(self_type.is_some()));
        let mut kids = vec![self.kid(0, &block.type_())?];
        if let Some(self_type) = &self_type {
            kids.push(self.kid(1, self_type)?);
        }
        Ok(self.intern("Block", &atom, &kids))
    }

    fn param_names(params: &NodeList<'_>) -> Vec<String> {
        params
            .iter()
            .filter_map(|param| match param {
                Node::TypeParam(param) => Some(param.name().as_str().to_string()),
                _ => None,
            })
            .collect()
    }

    fn ty(&mut self, node: &Node<'_>) -> Result<TypeId, String> {
        if self.spanned.is_some() {
            let location = self.location(node.location());
            let path = self.path.clone();
            let name = match node {
                Node::ClassInstanceType(t) => Some(t.name_location()),
                Node::InterfaceType(t) => Some(t.name_location()),
                Node::AliasType(t) => Some(t.name_location()),
                Node::ClassSingletonType(t) => Some(t.name_location()),
                _ => None,
            }
            .map(|name| self.location(name));
            if let Some(spanned) = &mut self.spanned {
                if let Some(name) = name {
                    spanned.names.push((path.clone(), name));
                }
                spanned.nodes.push((path, location));
            }
        }
        match node {
            Node::ClassInstanceType(t) => {
                let name = t.name();
                let namespace = name.namespace();
                let bare = !namespace.absolute()
                    && namespace.path().iter().next().is_none()
                    && t.args().iter().next().is_none();
                let simple = name.name().as_str().to_string();
                if bare && self.scope.iter().any(|names| names.contains(&simple)) {
                    return Ok(self.intern("Variable", &simple, &[]));
                }
                self.locate(t.location());
                self.applied_type("ClassInstance", &name, &t.args())
            }
            Node::InterfaceType(t) => {
                self.locate(t.location());
                self.applied_type("Interface", &t.name(), &t.args())
            }
            Node::AliasType(t) => {
                self.locate(t.location());
                self.applied_type("Alias", &t.name(), &t.args())
            }
            Node::ClassSingletonType(t) => {
                self.applied_type("ClassSingleton", &t.name(), &t.args())
            }
            Node::VariableType(t) => Ok(self.intern("Variable", t.name().as_str(), &[])),
            Node::OptionalType(t) => {
                let kid = self.kid(0, &t.type_())?;
                Ok(self.intern("Optional", "", &[kid]))
            }
            Node::UnionType(t) => {
                let kids = self.list(&t.types())?;
                Ok(self.intern("Union", "", &kids))
            }
            Node::IntersectionType(t) => {
                let kids = self.list(&t.types())?;
                Ok(self.intern("Intersection", "", &kids))
            }
            Node::TupleType(t) => {
                let kids = self.list(&t.types())?;
                Ok(self.intern("Tuple", "", &kids))
            }
            Node::RecordType(t) => {
                let mut atom = Vec::new();
                let mut kids = Vec::new();
                for (index, (key, field)) in t.all_fields().iter().enumerate() {
                    let Node::RecordFieldType(field) = field else {
                        return Err("unexpected record field".to_string());
                    };
                    atom.push(format!(
                        "{}{}",
                        self.value(&key)?,
                        if field.required() { "" } else { "?" }
                    ));
                    kids.push(self.kid(index, &field.type_())?);
                }
                Ok(self.intern("Record", &atom.join(","), &kids))
            }
            Node::LiteralType(t) => {
                let atom = self.value(&t.literal())?;
                Ok(self.intern("Literal", &atom, &[]))
            }
            Node::ProcType(t) => {
                let block = t.block();
                let self_type = t.self_type();
                let atom = format!("{}{}", flag(block.is_some()), flag(self_type.is_some()));
                let mut kids = vec![self.kid(0, &t.type_())?];
                if let Some(block) = &block {
                    self.path.push(kids.len() as u32);
                    let block = self.block(block);
                    self.path.pop();
                    kids.push(block?);
                }
                if let Some(self_type) = &self_type {
                    kids.push(self.kid(kids.len(), self_type)?);
                }
                Ok(self.intern("Proc", &atom, &kids))
            }
            Node::FunctionType(f) => self.function(f),
            Node::UntypedFunctionType(f) => {
                let kid = self.kid(0, &f.return_type())?;
                Ok(self.intern("UntypedFunction", "", &[kid]))
            }
            Node::MethodType(m) => {
                let names = Self::param_names(&m.type_params());
                let block = m.block();
                let atom = format!("{}|{}", names.join(","), flag(block.is_some()));
                self.scope.push(names);
                let result = (|| -> Result<Vec<TypeId>, String> {
                    let mut kids = self.list(&m.type_params())?;
                    kids.push(self.kid(kids.len(), &m.type_())?);
                    if let Some(block) = &block {
                        self.path.push(kids.len() as u32);
                        let block = self.block(block);
                        self.path.pop();
                        kids.push(block?);
                    }
                    Ok(kids)
                })();
                self.scope.pop();
                let kids = result?;
                Ok(self.intern("MethodType", &atom, &kids))
            }
            Node::TypeParam(p) => {
                let variance = match p.variance() {
                    TypeParamVariance::Covariant => "covariant",
                    TypeParamVariance::Contravariant => "contravariant",
                    _ => "invariant",
                };
                let bounds = [p.upper_bound(), p.lower_bound(), p.default_type()];
                let atom = format!(
                    "{}|{}|{}|{}",
                    p.name().as_str(),
                    variance,
                    flag(p.unchecked()),
                    bounds.iter().map(|b| flag(b.is_some())).collect::<String>()
                );
                let mut kids = Vec::new();
                for bound in bounds.iter().flatten() {
                    kids.push(self.kid(kids.len(), bound)?);
                }
                Ok(self.intern("TypeParam", &atom, &kids))
            }
            Node::AnyType(_) => Ok(self.intern("Any", "", &[])),
            Node::BoolType(_) => Ok(self.intern("Bool", "", &[])),
            Node::BottomType(_) => Ok(self.intern("Bottom", "", &[])),
            Node::ClassType(_) => Ok(self.intern("Class", "", &[])),
            Node::InstanceType(_) => Ok(self.intern("Instance", "", &[])),
            Node::NilType(_) => Ok(self.intern("Nil", "", &[])),
            Node::SelfType(_) => Ok(self.intern("Self", "", &[])),
            Node::TopType(_) => Ok(self.intern("Top", "", &[])),
            Node::VoidType(_) => Ok(self.intern("Void", "", &[])),
            _ => Err("unexpected type node".to_string()),
        }
    }

    fn function(&mut self, f: &ruby_rbs::node::FunctionTypeNode<'_>) -> Result<TypeId, String> {
        let key_names = |keywords: ruby_rbs::node::RBSHash<'_>| -> Result<String, String> {
            keywords
                .iter()
                .map(|(key, _)| match key {
                    Node::Symbol(symbol) => Ok(symbol.as_str().to_string()),
                    _ => Err("unexpected keyword".to_string()),
                })
                .collect::<Result<Vec<_>, _>>()
                .map(|names| names.join(","))
        };
        let params: Vec<Node<'_>> = f
            .required_positionals()
            .iter()
            .chain(f.optional_positionals().iter())
            .chain(f.rest_positionals())
            .chain(f.trailing_positionals().iter())
            .chain(f.required_keywords().iter().map(|(_, value)| value))
            .chain(f.optional_keywords().iter().map(|(_, value)| value))
            .chain(f.rest_keywords())
            .collect();
        let mut names = Vec::new();
        let mut kids = Vec::new();
        for param in &params {
            let Node::FunctionParam(param) = param else {
                return Err("unexpected function param".to_string());
            };
            names.push(
                param
                    .name()
                    .map_or_else(|| "~".to_string(), |name| name.as_str().to_string()),
            );
            kids.push(self.kid(kids.len(), &param.type_())?);
        }
        kids.push(self.kid(kids.len(), &f.return_type())?);
        let shape = format!(
            "{}|{}|{}|{}|{}|{}|{}|{}",
            f.required_positionals().iter().count(),
            f.optional_positionals().iter().count(),
            flag(f.rest_positionals().is_some()),
            f.trailing_positionals().iter().count(),
            key_names(f.required_keywords())?,
            key_names(f.optional_keywords())?,
            flag(f.rest_keywords().is_some()),
            names.join(",")
        );
        Ok(self.intern("Function", &shape, &kids))
    }

    fn directive(&mut self, node: &Node<'_>) -> Result<Vec<UseClause>, String> {
        let Node::Use(directive) = node else {
            return Err("unexpected directive".to_string());
        };
        let mut clauses = Vec::new();
        for clause in directive.clauses().iter() {
            clauses.push(match clause {
                Node::UseSingleClause(single) => UseClause::Single {
                    name: self.type_name(&single.type_name()),
                    new_name: single
                        .new_name()
                        .map(|new_name| self.types.symbol(new_name.as_str())),
                },
                Node::UseWildcardClause(wildcard) => {
                    let namespace = wildcard.namespace();
                    let path = namespace
                        .path()
                        .iter()
                        .filter_map(|segment| match segment {
                            Node::Symbol(symbol) => Some(self.types.symbol(symbol.as_str())),
                            _ => None,
                        })
                        .collect();
                    UseClause::Wildcard {
                        namespace: Namespace {
                            absolute: namespace.absolute(),
                            path,
                        },
                    }
                }
                _ => return Err("unexpected use clause".to_string()),
            });
        }
        Ok(clauses)
    }

    fn with_params<T>(
        &mut self,
        params: &NodeList<'_>,
        body: impl FnOnce(&mut Self) -> Result<T, String>,
    ) -> Result<T, String> {
        self.scope.push(Self::param_names(params));
        let result = body(self);
        self.scope.pop();
        result
    }

    fn members(&mut self, members: &NodeList<'_>) -> Result<Vec<Member>, String> {
        let mut read = Vec::new();
        for (index, member) in members.iter().enumerate() {
            self.site.push(index as u32);
            let member = self.member(&member);
            self.site.pop();
            read.push(member?);
        }
        Ok(read)
    }

    fn declaration(&mut self, node: &Node<'_>) -> Result<Decl, String> {
        match node {
            Node::Class(class) => self.with_params(&class.type_params(), |reader| {
                let (params, mut types) = reader.spanned_list(&class.type_params())?;
                let mut parts = Vec::new();
                let super_class = match class.super_class() {
                    Some(super_class) => {
                        parts.push(reader.location(super_class.location()));
                        Some(reader.spanned_applied(
                            &super_class.name(),
                            &super_class.args(),
                            &mut types,
                        )?)
                    }
                    None => None,
                };
                reader.site(class.location(), Some(class.name_location()), parts, types);
                Ok(Decl::Class {
                    name: reader.type_name(&class.name()),
                    params,
                    super_class,
                    members: reader.members(&class.members())?,
                    annotations: annotations(&class.annotations()),
                })
            }),
            Node::Module(module) => self.with_params(&module.type_params(), |reader| {
                let (params, mut types) = reader.spanned_list(&module.type_params())?;
                let mut self_types = Vec::new();
                let mut parts = Vec::new();
                for self_type in module.self_types().iter() {
                    let Node::ModuleSelf(self_type) = self_type else {
                        return Err("unexpected self type".to_string());
                    };
                    parts.push(reader.location(self_type.location()));
                    self_types.push(reader.spanned_applied(
                        &self_type.name(),
                        &self_type.args(),
                        &mut types,
                    )?);
                }
                reader.site(
                    module.location(),
                    Some(module.name_location()),
                    parts,
                    types,
                );
                Ok(Decl::Module {
                    name: reader.type_name(&module.name()),
                    params,
                    self_types,
                    members: reader.members(&module.members())?,
                    annotations: annotations(&module.annotations()),
                })
            }),
            Node::Interface(interface) => self.with_params(&interface.type_params(), |reader| {
                let (params, types) = reader.spanned_list(&interface.type_params())?;
                reader.site(
                    interface.location(),
                    Some(interface.name_location()),
                    Vec::new(),
                    types,
                );
                Ok(Decl::Interface {
                    name: reader.type_name(&interface.name()),
                    params,
                    members: reader.members(&interface.members())?,
                    annotations: annotations(&interface.annotations()),
                })
            }),
            Node::TypeAlias(alias) => self.with_params(&alias.type_params(), |reader| {
                let (params, mut types) = reader.spanned_list(&alias.type_params())?;
                let (ty, body) = reader.spanned(|reader| reader.ty(&alias.type_()))?;
                types.push(body);
                reader.site(
                    alias.location(),
                    Some(alias.name_location()),
                    Vec::new(),
                    types,
                );
                Ok(Decl::TypeAlias {
                    name: reader.type_name(&alias.name()),
                    params,
                    ty,
                    annotations: annotations(&alias.annotations()),
                })
            }),
            Node::Constant(constant) => {
                let (ty, spanned) = self.spanned(|reader| reader.ty(&constant.type_()))?;
                self.site(
                    constant.location(),
                    Some(constant.name_location()),
                    Vec::new(),
                    vec![spanned],
                );
                Ok(Decl::Constant {
                    name: self.type_name(&constant.name()),
                    ty,
                    annotations: annotations(&constant.annotations()),
                })
            }
            Node::Global(global) => {
                let (ty, spanned) = self.spanned(|reader| reader.ty(&global.type_()))?;
                self.site(
                    global.location(),
                    Some(global.name_location()),
                    Vec::new(),
                    vec![spanned],
                );
                Ok(Decl::Global {
                    name: self.types.symbol(global.name().as_str()),
                    ty,
                    annotations: annotations(&global.annotations()),
                })
            }
            Node::ClassAlias(alias) => {
                let old_name = self.location(alias.old_name_location());
                self.site(
                    alias.location(),
                    Some(alias.new_name_location()),
                    vec![old_name],
                    Vec::new(),
                );
                Ok(Decl::ClassAlias {
                    new_name: self.type_name(&alias.new_name()),
                    old_name: self.type_name(&alias.old_name()),
                    annotations: annotations(&alias.annotations()),
                })
            }
            Node::ModuleAlias(alias) => {
                let old_name = self.location(alias.old_name_location());
                self.site(
                    alias.location(),
                    Some(alias.new_name_location()),
                    vec![old_name],
                    Vec::new(),
                );
                Ok(Decl::ModuleAlias {
                    new_name: self.type_name(&alias.new_name()),
                    old_name: self.type_name(&alias.old_name()),
                    annotations: annotations(&alias.annotations()),
                })
            }
            _ => Err("unexpected declaration".to_string()),
        }
    }

    fn ivar(
        &self,
        ivar: AttrIvarName,
        location: Option<ruby_rbs::node::RBSLocationRange>,
    ) -> Result<Ivar, String> {
        Ok(match ivar {
            AttrIvarName::Unspecified => Ivar::Default,
            AttrIvarName::Empty => Ivar::None,
            AttrIvarName::Name(_) => {
                let location = location.ok_or("attribute ivar without a location")?;
                Ivar::Named(
                    self.source[location.start() as usize..location.end() as usize].to_string(),
                )
            }
        })
    }

    fn member(&mut self, node: &Node<'_>) -> Result<Member, String> {
        Ok(match node {
            Node::Class(_)
            | Node::Module(_)
            | Node::Interface(_)
            | Node::TypeAlias(_)
            | Node::Constant(_)
            | Node::Global(_)
            | Node::ClassAlias(_)
            | Node::ModuleAlias(_) => Member::Decl(self.declaration(node)?),
            Node::MethodDefinition(method) => {
                let mut overloads = Vec::new();
                let mut overload_annotations = Vec::new();
                let mut located = Vec::new();
                let mut spans = Vec::new();
                let mut starts = Vec::new();
                for overload in method.overloads().iter() {
                    let Node::MethodDefinitionOverload(overload) = overload else {
                        return Err("unexpected overload".to_string());
                    };
                    let method_type = overload.method_type();
                    starts.push(self.location(method_type.location()).start);
                    let ((ty, locations), spanned) =
                        self.spanned(|reader| reader.located(&method_type))?;
                    overloads.push(ty);
                    located.push(locations);
                    spans.push(spanned);
                    overload_annotations.push(annotations(&overload.annotations()));
                }
                self.site(
                    method.location(),
                    Some(method.name_location()),
                    Vec::new(),
                    spans,
                );
                Member::Def {
                    kind: match method.kind() {
                        MethodDefinitionKind::Singleton => MethodKind::Singleton,
                        MethodDefinitionKind::SingletonInstance => MethodKind::SingletonInstance,
                        _ => MethodKind::Instance,
                    },
                    name: self.types.symbol(method.name().as_str()),
                    visibility: match method.visibility() {
                        MethodDefinitionVisibility::Public => Visibility::Public,
                        MethodDefinitionVisibility::Private => Visibility::Private,
                        _ => Visibility::Unspecified,
                    },
                    overloading: method.overloading(),
                    overloads,
                    annotations: annotations(&method.annotations()),
                    overload_annotations,
                    locations: self.type_locations(located, starts),
                }
            }
            Node::AttrReader(a) => {
                let start = self.location(a.location()).start;
                let ((ty, located), spanned) = self.spanned(|reader| reader.located(&a.type_()))?;
                self.site(
                    a.location(),
                    Some(a.name_location()),
                    Vec::new(),
                    vec![spanned],
                );
                Member::Attr {
                    which: AttrWhich::Reader,
                    singleton: matches!(a.kind(), AttributeKind::Singleton),
                    name: self.types.symbol(a.name().as_str()),
                    ivar: self.ivar(a.ivar_name(), a.ivar_name_location())?,
                    visibility: attr_visibility(a.visibility()),
                    ty,
                    annotations: annotations(&a.annotations()),
                    locations: self.type_locations(vec![located], vec![start]),
                }
            }
            Node::AttrWriter(a) => {
                let start = self.location(a.location()).start;
                let ((ty, located), spanned) = self.spanned(|reader| reader.located(&a.type_()))?;
                self.site(
                    a.location(),
                    Some(a.name_location()),
                    Vec::new(),
                    vec![spanned],
                );
                Member::Attr {
                    which: AttrWhich::Writer,
                    singleton: matches!(a.kind(), AttributeKind::Singleton),
                    name: self.types.symbol(a.name().as_str()),
                    ivar: self.ivar(a.ivar_name(), a.ivar_name_location())?,
                    visibility: attr_visibility(a.visibility()),
                    ty,
                    annotations: annotations(&a.annotations()),
                    locations: self.type_locations(vec![located], vec![start]),
                }
            }
            Node::AttrAccessor(a) => {
                let start = self.location(a.location()).start;
                let ((ty, located), spanned) = self.spanned(|reader| reader.located(&a.type_()))?;
                self.site(
                    a.location(),
                    Some(a.name_location()),
                    Vec::new(),
                    vec![spanned],
                );
                Member::Attr {
                    which: AttrWhich::Accessor,
                    singleton: matches!(a.kind(), AttributeKind::Singleton),
                    name: self.types.symbol(a.name().as_str()),
                    ivar: self.ivar(a.ivar_name(), a.ivar_name_location())?,
                    visibility: attr_visibility(a.visibility()),
                    ty,
                    annotations: annotations(&a.annotations()),
                    locations: self.type_locations(vec![located], vec![start]),
                }
            }
            Node::Alias(alias) => {
                self.site(alias.location(), None, Vec::new(), Vec::new());
                Member::Alias {
                    singleton: matches!(alias.kind(), AliasKind::Singleton),
                    new_name: self.types.symbol(alias.new_name().as_str()),
                    old_name: self.types.symbol(alias.old_name().as_str()),
                    annotations: annotations(&alias.annotations()),
                }
            }
            Node::Include(m) => {
                let mut types = Vec::new();
                let applied = self.spanned_applied(&m.name(), &m.args(), &mut types)?;
                self.site(m.location(), Some(m.name_location()), Vec::new(), types);
                Member::Include(applied)
            }
            Node::Extend(m) => {
                let mut types = Vec::new();
                let applied = self.spanned_applied(&m.name(), &m.args(), &mut types)?;
                self.site(m.location(), Some(m.name_location()), Vec::new(), types);
                Member::Extend(applied)
            }
            Node::Prepend(m) => {
                let mut types = Vec::new();
                let applied = self.spanned_applied(&m.name(), &m.args(), &mut types)?;
                self.site(m.location(), Some(m.name_location()), Vec::new(), types);
                Member::Prepend(applied)
            }
            Node::InstanceVariable(v) => {
                let (ty, spanned) = self.spanned(|reader| reader.ty(&v.type_()))?;
                self.site(
                    v.location(),
                    Some(v.name_location()),
                    Vec::new(),
                    vec![spanned],
                );
                Member::InstanceVariable {
                    name: self.types.symbol(v.name().as_str()),
                    ty,
                }
            }
            Node::ClassInstanceVariable(v) => {
                let (ty, spanned) = self.spanned(|reader| reader.ty(&v.type_()))?;
                self.site(
                    v.location(),
                    Some(v.name_location()),
                    Vec::new(),
                    vec![spanned],
                );
                Member::ClassInstanceVariable {
                    name: self.types.symbol(v.name().as_str()),
                    ty,
                }
            }
            Node::ClassVariable(v) => {
                let (ty, spanned) = self.spanned(|reader| reader.ty(&v.type_()))?;
                self.site(
                    v.location(),
                    Some(v.name_location()),
                    Vec::new(),
                    vec![spanned],
                );
                Member::ClassVariable {
                    name: self.types.symbol(v.name().as_str()),
                    ty,
                }
            }
            Node::Public(_) => Member::Public,
            Node::Private(_) => Member::Private,
            _ => return Err("unexpected member".to_string()),
        })
    }
}
