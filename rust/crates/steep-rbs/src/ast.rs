//! Signatures read out of `ruby-rbs`'s tree into values that outlive the
//! parser: declarations, members, and types interned in a `steep_types::Types`
//! store with the kinds and atoms `rust/scripts/canon.rb` renders.

use ruby_rbs::node::{
    parse, AliasKind, AttrIvarName, AttributeKind, AttributeVisibility, BlockTypeNode,
    MethodDefinitionKind, MethodDefinitionVisibility, Node, NodeList, TypeNameNode,
    TypeParamVariance,
};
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
    },
    Attr {
        which: AttrWhich,
        singleton: bool,
        name: Symbol,
        ivar: Ivar,
        visibility: Visibility,
        ty: TypeId,
        annotations: Vec<String>,
    },
    Alias {
        singleton: bool,
        new_name: Symbol,
        old_name: Symbol,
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
    },
    TypeAlias {
        name: TypeName,
        params: Vec<TypeId>,
        ty: TypeId,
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

#[derive(Clone, Debug, Default)]
pub struct Signature {
    pub resolve_type_names: Option<bool>,
    pub uses: Vec<Vec<UseClause>>,
    pub decls: Vec<Decl>,
}

pub fn read(source: &str, types: &mut Types) -> Result<Signature, String> {
    let parsed = parse(source)?;
    let mut reader = Reader {
        source,
        types,
        scope: Vec::new(),
    };
    let mut signature = Signature {
        resolve_type_names: crate::resolve_type_names(source),
        ..Signature::default()
    };
    for directive in parsed.directives().iter() {
        signature.uses.push(reader.directive(&directive)?);
    }
    for declaration in parsed.declarations().iter() {
        signature.decls.push(reader.declaration(&declaration)?);
    }
    Ok(signature)
}

/// One type node, as `read` reads the types of a signature.
pub fn read_type(node: &Node<'_>, source: &str, types: &mut Types) -> Result<TypeId, String> {
    Reader {
        source,
        types,
        scope: Vec::new(),
    }
    .ty(node)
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
}

impl Reader<'_, '_> {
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
        list.iter().map(|node| self.ty(&node)).collect()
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

    fn applied(&mut self, name: &TypeNameNode<'_>, args: &NodeList<'_>) -> Result<Applied, String> {
        Ok(Applied {
            name: self.type_name(name),
            args: self.list(args)?,
        })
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
        let mut kids = vec![self.ty(&block.type_())?];
        if let Some(self_type) = &self_type {
            kids.push(self.ty(self_type)?);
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
                self.applied_type("ClassInstance", &name, &t.args())
            }
            Node::InterfaceType(t) => self.applied_type("Interface", &t.name(), &t.args()),
            Node::AliasType(t) => self.applied_type("Alias", &t.name(), &t.args()),
            Node::ClassSingletonType(t) => {
                self.applied_type("ClassSingleton", &t.name(), &t.args())
            }
            Node::VariableType(t) => Ok(self.intern("Variable", t.name().as_str(), &[])),
            Node::OptionalType(t) => {
                let kid = self.ty(&t.type_())?;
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
                for (key, field) in t.all_fields().iter() {
                    let Node::RecordFieldType(field) = field else {
                        return Err("unexpected record field".to_string());
                    };
                    atom.push(format!(
                        "{}{}",
                        self.value(&key)?,
                        if field.required() { "" } else { "?" }
                    ));
                    kids.push(self.ty(&field.type_())?);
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
                let mut kids = vec![self.ty(&t.type_())?];
                if let Some(block) = &block {
                    kids.push(self.block(block)?);
                }
                if let Some(self_type) = &self_type {
                    kids.push(self.ty(self_type)?);
                }
                Ok(self.intern("Proc", &atom, &kids))
            }
            Node::FunctionType(f) => self.function(f),
            Node::UntypedFunctionType(f) => {
                let kid = self.ty(&f.return_type())?;
                Ok(self.intern("UntypedFunction", "", &[kid]))
            }
            Node::MethodType(m) => {
                let names = Self::param_names(&m.type_params());
                let block = m.block();
                let atom = format!("{}|{}", names.join(","), flag(block.is_some()));
                self.scope.push(names);
                let result = (|| -> Result<Vec<TypeId>, String> {
                    let mut kids = self.list(&m.type_params())?;
                    kids.push(self.ty(&m.type_())?);
                    if let Some(block) = &block {
                        kids.push(self.block(block)?);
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
                    kids.push(self.ty(bound)?);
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
            kids.push(self.ty(&param.type_())?);
        }
        kids.push(self.ty(&f.return_type())?);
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
        members.iter().map(|member| self.member(&member)).collect()
    }

    fn declaration(&mut self, node: &Node<'_>) -> Result<Decl, String> {
        match node {
            Node::Class(class) => self.with_params(&class.type_params(), |reader| {
                Ok(Decl::Class {
                    name: reader.type_name(&class.name()),
                    params: reader.list(&class.type_params())?,
                    super_class: match class.super_class() {
                        Some(super_class) => {
                            Some(reader.applied(&super_class.name(), &super_class.args())?)
                        }
                        None => None,
                    },
                    members: reader.members(&class.members())?,
                    annotations: annotations(&class.annotations()),
                })
            }),
            Node::Module(module) => self.with_params(&module.type_params(), |reader| {
                let mut self_types = Vec::new();
                for self_type in module.self_types().iter() {
                    let Node::ModuleSelf(self_type) = self_type else {
                        return Err("unexpected self type".to_string());
                    };
                    self_types.push(reader.applied(&self_type.name(), &self_type.args())?);
                }
                Ok(Decl::Module {
                    name: reader.type_name(&module.name()),
                    params: reader.list(&module.type_params())?,
                    self_types,
                    members: reader.members(&module.members())?,
                    annotations: annotations(&module.annotations()),
                })
            }),
            Node::Interface(interface) => self.with_params(&interface.type_params(), |reader| {
                Ok(Decl::Interface {
                    name: reader.type_name(&interface.name()),
                    params: reader.list(&interface.type_params())?,
                    members: reader.members(&interface.members())?,
                })
            }),
            Node::TypeAlias(alias) => self.with_params(&alias.type_params(), |reader| {
                Ok(Decl::TypeAlias {
                    name: reader.type_name(&alias.name()),
                    params: reader.list(&alias.type_params())?,
                    ty: reader.ty(&alias.type_())?,
                })
            }),
            Node::Constant(constant) => Ok(Decl::Constant {
                name: self.type_name(&constant.name()),
                ty: self.ty(&constant.type_())?,
                annotations: annotations(&constant.annotations()),
            }),
            Node::Global(global) => Ok(Decl::Global {
                name: self.types.symbol(global.name().as_str()),
                ty: self.ty(&global.type_())?,
                annotations: annotations(&global.annotations()),
            }),
            Node::ClassAlias(alias) => Ok(Decl::ClassAlias {
                new_name: self.type_name(&alias.new_name()),
                old_name: self.type_name(&alias.old_name()),
                annotations: annotations(&alias.annotations()),
            }),
            Node::ModuleAlias(alias) => Ok(Decl::ModuleAlias {
                new_name: self.type_name(&alias.new_name()),
                old_name: self.type_name(&alias.old_name()),
                annotations: annotations(&alias.annotations()),
            }),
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
                for overload in method.overloads().iter() {
                    let Node::MethodDefinitionOverload(overload) = overload else {
                        return Err("unexpected overload".to_string());
                    };
                    overloads.push(self.ty(&overload.method_type())?);
                    overload_annotations.push(annotations(&overload.annotations()));
                }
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
                }
            }
            Node::AttrReader(a) => Member::Attr {
                which: AttrWhich::Reader,
                singleton: matches!(a.kind(), AttributeKind::Singleton),
                name: self.types.symbol(a.name().as_str()),
                ivar: self.ivar(a.ivar_name(), a.ivar_name_location())?,
                visibility: attr_visibility(a.visibility()),
                ty: self.ty(&a.type_())?,
                annotations: annotations(&a.annotations()),
            },
            Node::AttrWriter(a) => Member::Attr {
                which: AttrWhich::Writer,
                singleton: matches!(a.kind(), AttributeKind::Singleton),
                name: self.types.symbol(a.name().as_str()),
                ivar: self.ivar(a.ivar_name(), a.ivar_name_location())?,
                visibility: attr_visibility(a.visibility()),
                ty: self.ty(&a.type_())?,
                annotations: annotations(&a.annotations()),
            },
            Node::AttrAccessor(a) => Member::Attr {
                which: AttrWhich::Accessor,
                singleton: matches!(a.kind(), AttributeKind::Singleton),
                name: self.types.symbol(a.name().as_str()),
                ivar: self.ivar(a.ivar_name(), a.ivar_name_location())?,
                visibility: attr_visibility(a.visibility()),
                ty: self.ty(&a.type_())?,
                annotations: annotations(&a.annotations()),
            },
            Node::Alias(alias) => Member::Alias {
                singleton: matches!(alias.kind(), AliasKind::Singleton),
                new_name: self.types.symbol(alias.new_name().as_str()),
                old_name: self.types.symbol(alias.old_name().as_str()),
            },
            Node::Include(m) => Member::Include(self.applied(&m.name(), &m.args())?),
            Node::Extend(m) => Member::Extend(self.applied(&m.name(), &m.args())?),
            Node::Prepend(m) => Member::Prepend(self.applied(&m.name(), &m.args())?),
            Node::InstanceVariable(v) => Member::InstanceVariable {
                name: self.types.symbol(v.name().as_str()),
                ty: self.ty(&v.type_())?,
            },
            Node::ClassInstanceVariable(v) => Member::ClassInstanceVariable {
                name: self.types.symbol(v.name().as_str()),
                ty: self.ty(&v.type_())?,
            },
            Node::ClassVariable(v) => Member::ClassVariable {
                name: self.types.symbol(v.name().as_str()),
                ty: self.ty(&v.type_())?,
            },
            Node::Public(_) => Member::Public,
            Node::Private(_) => Member::Private,
            _ => return Err("unexpected member".to_string()),
        })
    }
}
