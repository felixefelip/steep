//! The canonical text of a parsed signature file, byte for byte what
//! `rust/scripts/canon.rb` renders from RBS's own AST.

use ruby_rbs::node::{
    parse, AttrIvarName, AttributeKind, AttributeVisibility, BlockTypeNode, MethodDefinitionKind,
    MethodDefinitionVisibility, Node, NodeList, TypeNameNode, TypeParamVariance,
};

use std::fmt::Write;

pub fn signature(source: &str) -> Result<String, String> {
    let parsed = parse(source)?;
    let mut out = String::new();
    if let Some(value) = crate::resolve_type_names(source) {
        let _ = writeln!(out, "resolve_type_names {value}");
    }
    let renderer = Renderer {
        source,
        scope: Default::default(),
    };
    for directive in parsed.directives().iter() {
        renderer.directive(&directive, &mut out)?;
    }
    for declaration in parsed.declarations().iter() {
        renderer.declaration(&declaration, &mut out, "")?;
    }
    Ok(out)
}

struct Renderer<'s> {
    source: &'s str,
    // The type parameters in scope, innermost last. The vendored parser reads
    // a bare name that a later parameter of the same list declares as a class;
    // RBS 4.2 reads it as that variable.
    scope: std::cell::RefCell<Vec<Vec<String>>>,
}

fn flag(value: bool) -> char {
    if value {
        '1'
    } else {
        '0'
    }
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
            other => out.push(other),
        }
    }
    out
}

fn type_name(name: &TypeNameNode<'_>) -> String {
    let namespace = name.namespace();
    let mut out = String::new();
    if namespace.absolute() {
        out.push_str("::");
    }
    for segment in namespace.path().iter() {
        if let Node::Symbol(symbol) = segment {
            out.push_str(symbol.as_str());
            out.push_str("::");
        }
    }
    out.push_str(name.name().as_str());
    out
}

fn visibility(method: MethodDefinitionVisibility) -> &'static str {
    match method {
        MethodDefinitionVisibility::Public => "public",
        MethodDefinitionVisibility::Private => "private",
        _ => "-",
    }
}

fn attr_visibility(attr: AttributeVisibility) -> &'static str {
    match attr {
        AttributeVisibility::Public => "public",
        AttributeVisibility::Private => "private",
        _ => "-",
    }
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

struct Attr<'n, 'a> {
    which: &'static str,
    kind: AttributeKind,
    name: &'n str,
    ivar: AttrIvarName,
    ivar_location: Option<ruby_rbs::node::RBSLocationRange>,
    visibility: AttributeVisibility,
    ty: Node<'a>,
}

struct Scope<'r> {
    scope: &'r std::cell::RefCell<Vec<Vec<String>>>,
}

impl Drop for Scope<'_> {
    fn drop(&mut self) {
        self.scope.borrow_mut().pop();
    }
}

impl Renderer<'_> {
    fn enter(&self, names: Vec<String>) -> Scope<'_> {
        self.scope.borrow_mut().push(names);
        Scope { scope: &self.scope }
    }

    fn in_scope(&self, name: &str) -> bool {
        self.scope
            .borrow()
            .iter()
            .any(|names| names.iter().any(|n| n == name))
    }

    fn param_names(&self, params: &NodeList<'_>) -> Vec<String> {
        params
            .iter()
            .filter_map(|param| match param {
                Node::TypeParam(param) => Some(param.name().as_str().to_string()),
                _ => None,
            })
            .collect()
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

    fn node(
        &self,
        out: &mut String,
        kind: &str,
        atom: &str,
        kids: &[Node<'_>],
    ) -> Result<(), String> {
        out.push('(');
        out.push_str(kind);
        out.push(' ');
        out.push_str(atom);
        for kid in kids {
            out.push(' ');
            self.ty(kid, out)?;
        }
        out.push(')');
        Ok(())
    }

    fn applied(
        &self,
        kind: &str,
        name: &TypeNameNode<'_>,
        args: &NodeList<'_>,
        out: &mut String,
    ) -> Result<(), String> {
        let args: Vec<Node<'_>> = args.iter().collect();
        self.node(out, kind, &type_name(name), &args)
    }

    fn block(&self, block: &BlockTypeNode<'_>, out: &mut String) -> Result<(), String> {
        let self_type = block.self_type();
        let atom = format!("{}{}", flag(block.required()), flag(self_type.is_some()));
        let mut kids = vec![block.type_()];
        kids.extend(self_type);
        self.node(out, "Block", &atom, &kids)
    }

    fn ty(&self, node: &Node<'_>, out: &mut String) -> Result<(), String> {
        match node {
            Node::ClassInstanceType(t) => {
                let name = t.name();
                let namespace = name.namespace();
                let bare = !namespace.absolute()
                    && namespace.path().iter().next().is_none()
                    && t.args().iter().next().is_none();
                if bare && self.in_scope(name.name().as_str()) {
                    return self.node(out, "Variable", name.name().as_str(), &[]);
                }
                self.applied("ClassInstance", &name, &t.args(), out)
            }
            Node::InterfaceType(t) => self.applied("Interface", &t.name(), &t.args(), out),
            Node::AliasType(t) => self.applied("Alias", &t.name(), &t.args(), out),
            Node::ClassSingletonType(t) => {
                self.applied("ClassSingleton", &t.name(), &t.args(), out)
            }
            Node::VariableType(t) => self.node(out, "Variable", t.name().as_str(), &[]),
            Node::OptionalType(t) => self.node(out, "Optional", "", &[t.type_()]),
            Node::UnionType(t) => {
                self.node(out, "Union", "", &t.types().iter().collect::<Vec<_>>())
            }
            Node::IntersectionType(t) => self.node(
                out,
                "Intersection",
                "",
                &t.types().iter().collect::<Vec<_>>(),
            ),
            Node::TupleType(t) => {
                self.node(out, "Tuple", "", &t.types().iter().collect::<Vec<_>>())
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
                    kids.push(field.type_());
                }
                self.node(out, "Record", &atom.join(","), &kids)
            }
            Node::LiteralType(t) => self.node(out, "Literal", &self.value(&t.literal())?, &[]),
            Node::ProcType(t) => {
                let block = t.block();
                let self_type = t.self_type();
                out.push_str("(Proc ");
                out.push(flag(block.is_some()));
                out.push(flag(self_type.is_some()));
                out.push(' ');
                self.ty(&t.type_(), out)?;
                if let Some(block) = &block {
                    out.push(' ');
                    self.block(block, out)?;
                }
                if let Some(self_type) = &self_type {
                    out.push(' ');
                    self.ty(self_type, out)?;
                }
                out.push(')');
                Ok(())
            }
            Node::FunctionType(f) => self.function(f, out),
            Node::UntypedFunctionType(f) => {
                self.node(out, "UntypedFunction", "", &[f.return_type()])
            }
            Node::MethodType(m) => {
                let params: Vec<Node<'_>> = m.type_params().iter().collect();
                let mut names = Vec::new();
                for param in &params {
                    let Node::TypeParam(param) = param else {
                        return Err("unexpected type param".to_string());
                    };
                    names.push(param.name().as_str().to_string());
                }
                let block = m.block();
                let _ = write!(
                    out,
                    "(MethodType {}|{}",
                    names.join(","),
                    flag(block.is_some())
                );
                let _scope = self.enter(names.clone());
                for param in &params {
                    out.push(' ');
                    self.ty(param, out)?;
                }
                out.push(' ');
                self.ty(&m.type_(), out)?;
                if let Some(block) = &block {
                    out.push(' ');
                    self.block(block, out)?;
                }
                out.push(')');
                Ok(())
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
                let kids: Vec<Node<'_>> = bounds.into_iter().flatten().collect();
                self.node(out, "TypeParam", &atom, &kids)
            }
            Node::AnyType(_) => self.node(out, "Any", "", &[]),
            Node::BoolType(_) => self.node(out, "Bool", "", &[]),
            Node::BottomType(_) => self.node(out, "Bottom", "", &[]),
            Node::ClassType(_) => self.node(out, "Class", "", &[]),
            Node::InstanceType(_) => self.node(out, "Instance", "", &[]),
            Node::NilType(_) => self.node(out, "Nil", "", &[]),
            Node::SelfType(_) => self.node(out, "Self", "", &[]),
            Node::TopType(_) => self.node(out, "Top", "", &[]),
            Node::VoidType(_) => self.node(out, "Void", "", &[]),
            _ => Err("unexpected type node".to_string()),
        }
    }

    fn function(
        &self,
        f: &ruby_rbs::node::FunctionTypeNode<'_>,
        out: &mut String,
    ) -> Result<(), String> {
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
        let mut types = Vec::new();
        for param in &params {
            let Node::FunctionParam(param) = param else {
                return Err("unexpected function param".to_string());
            };
            names.push(
                param
                    .name()
                    .map_or_else(|| "~".to_string(), |name| name.as_str().to_string()),
            );
            types.push(param.type_());
        }
        types.push(f.return_type());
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
        self.node(out, "Function", &shape, &types)
    }

    fn types(&self, list: &NodeList<'_>) -> Result<String, String> {
        let mut out = String::from("[");
        for (index, node) in list.iter().enumerate() {
            if index > 0 {
                out.push(' ');
            }
            self.ty(&node, &mut out)?;
        }
        out.push(']');
        Ok(out)
    }

    fn applied_text(&self, name: &TypeNameNode<'_>, args: &NodeList<'_>) -> Result<String, String> {
        Ok(format!("{}{}", type_name(name), self.types(args)?))
    }

    fn directive(&self, node: &Node<'_>, out: &mut String) -> Result<(), String> {
        let Node::Use(directive) = node else {
            return Err("unexpected directive".to_string());
        };
        let mut clauses = Vec::new();
        for clause in directive.clauses().iter() {
            clauses.push(match clause {
                Node::UseSingleClause(single) => match single.new_name() {
                    Some(new_name) => format!(
                        "{} as {}",
                        type_name(&single.type_name()),
                        new_name.as_str()
                    ),
                    None => type_name(&single.type_name()),
                },
                Node::UseWildcardClause(wildcard) => {
                    let namespace = wildcard.namespace();
                    let mut text = String::new();
                    if namespace.absolute() {
                        text.push_str("::");
                    }
                    for segment in namespace.path().iter() {
                        if let Node::Symbol(symbol) = segment {
                            text.push_str(symbol.as_str());
                            text.push_str("::");
                        }
                    }
                    text.push('*');
                    text
                }
                _ => return Err("unexpected use clause".to_string()),
            });
        }
        let _ = writeln!(out, "use {}", clauses.join(", "));
        Ok(())
    }

    fn declaration(&self, node: &Node<'_>, out: &mut String, indent: &str) -> Result<(), String> {
        match node {
            Node::Class(class) => {
                let _scope = self.enter(self.param_names(&class.type_params()));
                let super_class = match class.super_class() {
                    Some(super_class) => {
                        self.applied_text(&super_class.name(), &super_class.args())?
                    }
                    None => "-".to_string(),
                };
                let _ = writeln!(
                    out,
                    "{indent}class {} {} < {super_class}",
                    type_name(&class.name()),
                    self.types(&class.type_params())?
                );
                self.body(&class.members(), out, indent)
            }
            Node::Module(module) => {
                let _scope = self.enter(self.param_names(&module.type_params()));
                let mut self_types = Vec::new();
                for self_type in module.self_types().iter() {
                    let Node::ModuleSelf(self_type) = self_type else {
                        return Err("unexpected self type".to_string());
                    };
                    self_types.push(self.applied_text(&self_type.name(), &self_type.args())?);
                }
                let _ = writeln!(
                    out,
                    "{indent}module {} {} self {}",
                    type_name(&module.name()),
                    self.types(&module.type_params())?,
                    self_types.join(" ")
                );
                self.body(&module.members(), out, indent)
            }
            Node::Interface(interface) => {
                let _scope = self.enter(self.param_names(&interface.type_params()));
                let _ = writeln!(
                    out,
                    "{indent}interface {} {}",
                    type_name(&interface.name()),
                    self.types(&interface.type_params())?
                );
                self.body(&interface.members(), out, indent)
            }
            Node::TypeAlias(alias) => {
                let _scope = self.enter(self.param_names(&alias.type_params()));
                let mut ty = String::new();
                self.ty(&alias.type_(), &mut ty)?;
                let _ = writeln!(
                    out,
                    "{indent}type {} {} = {ty}",
                    type_name(&alias.name()),
                    self.types(&alias.type_params())?
                );
                Ok(())
            }
            Node::Constant(constant) => {
                let mut ty = String::new();
                self.ty(&constant.type_(), &mut ty)?;
                let _ = writeln!(out, "{indent}const {} {ty}", type_name(&constant.name()));
                Ok(())
            }
            Node::Global(global) => {
                let mut ty = String::new();
                self.ty(&global.type_(), &mut ty)?;
                let _ = writeln!(out, "{indent}global {} {ty}", global.name().as_str());
                Ok(())
            }
            Node::ClassAlias(alias) => {
                let _ = writeln!(
                    out,
                    "{indent}class_alias {} {}",
                    type_name(&alias.new_name()),
                    type_name(&alias.old_name())
                );
                Ok(())
            }
            Node::ModuleAlias(alias) => {
                let _ = writeln!(
                    out,
                    "{indent}module_alias {} {}",
                    type_name(&alias.new_name()),
                    type_name(&alias.old_name())
                );
                Ok(())
            }
            other => self.member(other, out, indent),
        }
    }

    fn body(&self, members: &NodeList<'_>, out: &mut String, indent: &str) -> Result<(), String> {
        let inner = format!("{indent}  ");
        for member in members.iter() {
            self.declaration(&member, out, &inner)?;
        }
        let _ = writeln!(out, "{indent}end");
        Ok(())
    }

    fn attr(&self, out: &mut String, indent: &str, attr: Attr<'_, '_>) -> Result<(), String> {
        let ivar = match attr.ivar {
            AttrIvarName::Unspecified => "-".to_string(),
            AttrIvarName::Empty => "~".to_string(),
            AttrIvarName::Name(_) => {
                let location = attr
                    .ivar_location
                    .ok_or("attribute ivar without a location")?;
                self.source[location.start() as usize..location.end() as usize].to_string()
            }
        };
        let kind = match attr.kind {
            AttributeKind::Singleton => "singleton",
            _ => "instance",
        };
        let mut rendered = String::new();
        self.ty(&attr.ty, &mut rendered)?;
        let _ = writeln!(
            out,
            "{indent}{} {kind} {} {ivar} {} {rendered}",
            attr.which,
            attr.name,
            attr_visibility(attr.visibility)
        );
        Ok(())
    }

    fn member(&self, node: &Node<'_>, out: &mut String, indent: &str) -> Result<(), String> {
        match node {
            Node::MethodDefinition(method) => {
                let kind = match method.kind() {
                    MethodDefinitionKind::Singleton => "singleton",
                    MethodDefinitionKind::SingletonInstance => "singleton_instance",
                    _ => "instance",
                };
                let _ = writeln!(
                    out,
                    "{indent}def {kind} {} {} {}",
                    method.name().as_str(),
                    visibility(method.visibility()),
                    flag(method.overloading())
                );
                for overload in method.overloads().iter() {
                    let Node::MethodDefinitionOverload(overload) = overload else {
                        return Err("unexpected overload".to_string());
                    };
                    let mut ty = String::new();
                    self.ty(&overload.method_type(), &mut ty)?;
                    let _ = writeln!(out, "{indent}  | {ty}");
                }
                Ok(())
            }
            Node::AttrReader(a) => self.attr(
                out,
                indent,
                Attr {
                    which: "attr_reader",
                    kind: a.kind(),
                    name: a.name().as_str(),
                    ivar: a.ivar_name(),
                    ivar_location: a.ivar_name_location(),
                    visibility: a.visibility(),
                    ty: a.type_(),
                },
            ),
            Node::AttrWriter(a) => self.attr(
                out,
                indent,
                Attr {
                    which: "attr_writer",
                    kind: a.kind(),
                    name: a.name().as_str(),
                    ivar: a.ivar_name(),
                    ivar_location: a.ivar_name_location(),
                    visibility: a.visibility(),
                    ty: a.type_(),
                },
            ),
            Node::AttrAccessor(a) => self.attr(
                out,
                indent,
                Attr {
                    which: "attr_accessor",
                    kind: a.kind(),
                    name: a.name().as_str(),
                    ivar: a.ivar_name(),
                    ivar_location: a.ivar_name_location(),
                    visibility: a.visibility(),
                    ty: a.type_(),
                },
            ),
            Node::Alias(alias) => {
                let kind = match alias.kind() {
                    ruby_rbs::node::AliasKind::Singleton => "singleton",
                    _ => "instance",
                };
                let _ = writeln!(
                    out,
                    "{indent}alias {kind} {} {}",
                    alias.new_name().as_str(),
                    alias.old_name().as_str()
                );
                Ok(())
            }
            Node::Include(m) => {
                let _ = writeln!(
                    out,
                    "{indent}include {}",
                    self.applied_text(&m.name(), &m.args())?
                );
                Ok(())
            }
            Node::Extend(m) => {
                let _ = writeln!(
                    out,
                    "{indent}extend {}",
                    self.applied_text(&m.name(), &m.args())?
                );
                Ok(())
            }
            Node::Prepend(m) => {
                let _ = writeln!(
                    out,
                    "{indent}prepend {}",
                    self.applied_text(&m.name(), &m.args())?
                );
                Ok(())
            }
            Node::InstanceVariable(v) => {
                self.variable(out, indent, "ivar", v.name().as_str(), &v.type_())
            }
            Node::ClassInstanceVariable(v) => {
                self.variable(out, indent, "civar", v.name().as_str(), &v.type_())
            }
            Node::ClassVariable(v) => {
                self.variable(out, indent, "cvar", v.name().as_str(), &v.type_())
            }
            Node::Public(_) => {
                let _ = writeln!(out, "{indent}public");
                Ok(())
            }
            Node::Private(_) => {
                let _ = writeln!(out, "{indent}private");
                Ok(())
            }
            _ => Err("unexpected member".to_string()),
        }
    }

    fn variable(
        &self,
        out: &mut String,
        indent: &str,
        which: &str,
        name: &str,
        ty: &Node<'_>,
    ) -> Result<(), String> {
        let mut rendered = String::new();
        self.ty(ty, &mut rendered)?;
        let _ = writeln!(out, "{indent}{which} {name} {rendered}");
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::signature;

    #[test]
    fn renders_declarations_members_and_types() {
        let text = signature(
            "# resolve-type-names: false\nuse Foo::Bar as B, Baz::*\nclass A[T] < Object\n  attr_reader x(@y): T\n  def f: [U] (Integer n, ?String, *Symbol, k: 1, ?o: \"s\") { (T) -> void } -> { a: :x, 'b' => bool? }\nend\n",
        )
        .unwrap();

        assert_eq!(
            text,
            "resolve_type_names false\n\
             use Foo::Bar as B, Baz::*\n\
             class A [(TypeParam T|invariant|0|000)] < Object[]\n  \
             attr_reader instance x @y - (Variable T)\n  \
             def instance f - 0\n    \
             | (MethodType U|1 (TypeParam U|invariant|0|000) (Function 1|1|1|0|k|o|0|n,~,~,~,~ (ClassInstance Integer) (ClassInstance String) (ClassInstance Symbol) (Literal i:1) (Literal s:s) (Record y:a,s:b (Literal y:x) (Optional  (Bool )))) (Block 10 (Function 1|0|0|0|||0|~ (Variable T) (Void ))))\n\
             end\n"
        );
    }

    #[test]
    fn a_bound_naming_a_later_parameter_reads_it_as_that_variable() {
        let text = signature("class C\n  def f: [A < Array[U], U] (A) -> A\nend\n").unwrap();

        assert!(
            text.contains("(TypeParam A|invariant|0|100 (ClassInstance Array (Variable U)))"),
            "{text}"
        );
    }
}
