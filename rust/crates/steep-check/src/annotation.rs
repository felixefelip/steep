//! `Steep::AnnotationParser`: the `@type`, `@dynamic` and `@implements`
//! annotations a comment may hold, with their types read through `Factory`.

use std::sync::OnceLock;

use regex::Regex;
use steep_rbs::fragment;
use steep_types::TypeId;

use crate::factory::Factory;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DynamicKind {
    Instance,
    Module,
    ModuleInstance,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImplementsModule {
    pub name: String,
    pub args: Vec<String>,
    pub singleton: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Annotation {
    VarType { name: String, ty: TypeId },
    MethodType { name: String, ty: TypeId },
    ConstType { name: String, ty: TypeId },
    IvarType { name: String, ty: TypeId },
    ReturnType(TypeId),
    BlockType(TypeId),
    SelfMethod { ty: TypeId, method: String },
    SelfType(TypeId),
    InstanceType(TypeId),
    ModuleType(TypeId),
    BreakType(TypeId),
    Dynamic(Vec<(String, DynamicKind)>),
    Implements(Vec<ImplementsModule>),
}

const WS: &str = r"[\t\n\x0B\x0C\r ]";
const VAR_NAME: &str = r"[a-z][A-Za-z0-9_]*";
const METHOD_NAME: &str = r"[^.:\t\n\x0B\x0C\r ]+";
const IVAR_NAME: &str = r"@[^:\t\n\x0B\x0C\r ]+";
const CONST_NAME: &str = r"(?:::)?(?:[A-Z][A-Za-z0-9_]*::)*[A-Z][A-Za-z0-9_]*";
const PARAM: &str = r"[A-Z][A-Za-z0-9_]*";

/// `AnnotationParser`'s patterns, in the order `parse` tries them.
struct Patterns {
    var: Regex,
    method: Regex,
    constant: Regex,
    ivar: Regex,
    /// `@type return:` and `@type block:`, tried before `self_method`.
    typed_before: Vec<(&'static str, Regex)>,
    self_method: Regex,
    /// `@type self:`, `instance:`, `module:` and `break:`.
    typed_after: Vec<(&'static str, Regex)>,
    dynamic: Regex,
    dynamic_separator: Regex,
    implements: Regex,
    implements_name: Regex,
    singleton_name: Regex,
    implements_module: Regex,
}

fn regex(pattern: &str) -> Regex {
    Regex::new(pattern).expect("annotation pattern")
}

fn patterns() -> &'static Patterns {
    static PATTERNS: OnceLock<Patterns> = OnceLock::new();
    PATTERNS.get_or_init(|| {
        let colon = format!("{WS}*:{WS}*");
        let subject = |keyword: &str, name: &str| {
            regex(&format!(
                r"@type{WS}+{keyword}{WS}+(?P<name>{name}){colon}(?P<type>.*)"
            ))
        };
        let typed = |keywords: &[&'static str]| {
            keywords
                .iter()
                .map(|&k| (k, regex(&format!(r"@type{WS}+{k}{colon}(?P<type>.*)"))))
                .collect()
        };
        let dynamic_name = format!(r"(?:self\??\.)?{METHOD_NAME}");
        let type_params = format!(r"\[{PARAM}(?:,{WS}*{PARAM})*\]");
        let module = format!(r"{CONST_NAME}(?:{type_params})?");
        let implements_name = format!(r"(?:singleton\({WS}*{module}{WS}*\)|{module})");
        Patterns {
            var: subject("var", VAR_NAME),
            method: subject("method", METHOD_NAME),
            constant: subject("const", CONST_NAME),
            ivar: subject("ivar", IVAR_NAME),
            typed_before: typed(&["return", "block"]),
            self_method: regex(&format!(
                r"@type{WS}+self_method{colon}(?P<type>{CONST_NAME})#(?P<method>{METHOD_NAME})"
            )),
            typed_after: typed(&["self", "instance", "module", "break"]),
            dynamic: regex(&format!(
                r"@dynamic{WS}+(?P<names>(?:{dynamic_name}{WS}*,{WS}*)*{dynamic_name})"
            )),
            dynamic_separator: regex(&format!("{WS}*,{WS}*")),
            implements: regex(&format!(
                r"@implements{WS}+(?P<names>{implements_name}(?:{WS}*,{WS}*{implements_name})*)$"
            )),
            implements_name: regex(&implements_name),
            singleton_name: regex(&format!(r"\Asingleton\({WS}*(?P<name>.+?){WS}*\)\z")),
            implements_module: regex(&format!(
                r"\A(?P<name>{CONST_NAME})(?:\[(?P<params>{PARAM}(?:,{WS}*{PARAM})*)\])?\z"
            )),
        }
    })
}

/// Ruby's whitespace for `strip`: NUL, tab, newline, vertical tab, form
/// feed, carriage return and space.
pub fn is_strip_space(c: char) -> bool {
    matches!(c, '\0' | '\t' | '\n' | '\x0B' | '\x0C' | '\r' | ' ')
}

pub fn strip(text: &str) -> &str {
    text.trim_matches(is_strip_space)
}

/// `AnnotationParser::SyntaxError`: its message, and the byte range of the
/// annotation it is about.
#[derive(Clone, Debug, PartialEq)]
pub struct AnnotationError {
    pub message: String,
    pub range: (usize, usize),
}

impl std::fmt::Display for AnnotationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl From<AnnotationError> for String {
    fn from(error: AnnotationError) -> String {
        error.message
    }
}

/// `AnnotationParser#parse_type`: the whole of the captured `text`,
/// stripped, has to be one type.
fn parse_type(text: regex::Match<'_>, factory: &mut Factory) -> Result<TypeId, AnnotationError> {
    let fail = |message: String| AnnotationError {
        message,
        range: (text.start(), text.end()),
    };
    let source = text.as_str();
    let parsed = fragment::parse_type(source, false, factory.builder.types_mut())
        .map_err(fail)?
        .ok_or_else(|| fail("Failed to parse a type in annotation".to_string()))?;
    if &source[parsed.begin..parsed.end] != strip(source) {
        return Err(fail("Failed to parse a type in annotation".to_string()));
    }
    Ok(factory.ty(parsed.ty))
}

/// `AnnotationParser#parse`: `Ok(None)` for a comment that holds no
/// annotation, `Err` where Steep raises.
pub fn parse(src: &str, factory: &mut Factory) -> Result<Option<Annotation>, AnnotationError> {
    let p = patterns();
    if let Some(m) = p.var.captures(src) {
        return Ok(Some(Annotation::VarType {
            name: m["name"].to_string(),
            ty: parse_type(m.name("type").expect("a type"), factory)?,
        }));
    }
    if let Some(m) = p.method.captures(src) {
        let whole = |message: String| AnnotationError {
            message,
            range: (0, src.len()),
        };
        let parsed = fragment::parse_method_type(&m["type"], false, factory.builder.types_mut())
            .map_err(whole)?
            .ok_or_else(|| whole("unhandled exception".to_string()))?;
        return Ok(Some(Annotation::MethodType {
            name: m["name"].to_string(),
            ty: factory.method_type(parsed.ty),
        }));
    }
    if let Some(m) = p.constant.captures(src) {
        return Ok(Some(Annotation::ConstType {
            name: m["name"].to_string(),
            ty: parse_type(m.name("type").expect("a type"), factory)?,
        }));
    }
    if let Some(m) = p.ivar.captures(src) {
        return Ok(Some(Annotation::IvarType {
            name: m["name"].to_string(),
            ty: parse_type(m.name("type").expect("a type"), factory)?,
        }));
    }
    for (keyword, regex) in &p.typed_before {
        if let Some(m) = regex.captures(src) {
            let ty = parse_type(m.name("type").expect("a type"), factory)?;
            return Ok(Some(match *keyword {
                "return" => Annotation::ReturnType(ty),
                _ => Annotation::BlockType(ty),
            }));
        }
    }
    if let Some(m) = p.self_method.captures(src) {
        return Ok(Some(Annotation::SelfMethod {
            ty: parse_type(m.name("type").expect("a type"), factory)?,
            method: m["method"].to_string(),
        }));
    }
    for (keyword, regex) in &p.typed_after {
        if let Some(m) = regex.captures(src) {
            let ty = parse_type(m.name("type").expect("a type"), factory)?;
            return Ok(Some(match *keyword {
                "self" => Annotation::SelfType(ty),
                "instance" => Annotation::InstanceType(ty),
                "module" => Annotation::ModuleType(ty),
                _ => Annotation::BreakType(ty),
            }));
        }
    }
    if let Some(m) = p.dynamic.captures(src) {
        let names = p
            .dynamic_separator
            .split(&m["names"])
            .map(|name| {
                if let Some(name) = name.strip_prefix("self.") {
                    (name.to_string(), DynamicKind::Module)
                } else if let Some(name) = name.strip_prefix("self?.") {
                    (name.to_string(), DynamicKind::ModuleInstance)
                } else {
                    (name.to_string(), DynamicKind::Instance)
                }
            })
            .collect();
        return Ok(Some(Annotation::Dynamic(names)));
    }
    if let Some(m) = p.implements.captures(src) {
        let mut modules = Vec::new();
        for name in p.implements_name.find_iter(&m["names"]) {
            match implements_module(name.as_str()) {
                Some(module) => modules.push(module),
                None => return Ok(None),
            }
        }
        return Ok(Some(Annotation::Implements(modules)));
    }
    Ok(None)
}

/// `AnnotationParser#parse_implements_name`.
fn implements_module(text: &str) -> Option<ImplementsModule> {
    let p = patterns();
    let mut text = strip(text);
    let singleton = p.singleton_name.captures(text);
    if let Some(singleton) = &singleton {
        text = singleton.name("name").unwrap().as_str();
    }
    let m = p.implements_module.captures(text)?;
    let args: Vec<String> = m
        .name("params")
        .map(|params| {
            params
                .as_str()
                .split(',')
                .map(|param| strip(param).to_string())
                .collect()
        })
        .unwrap_or_default();
    if singleton.is_some() && !args.is_empty() {
        return None;
    }
    Some(ImplementsModule {
        name: m["name"].to_string(),
        args,
        singleton: singleton.is_some(),
    })
}

impl Annotation {
    /// The canonical text `rust/scripts/steep_sources.rb` writes.
    pub fn render(&self, factory: &Factory, out: &mut String) {
        let ty = |kind: &str, name: Option<&str>, ty: TypeId, out: &mut String| {
            out.push_str(kind);
            if let Some(name) = name {
                out.push(' ');
                out.push_str(name);
            }
            out.push(' ');
            factory.steep.canonical(ty, out);
        };
        match self {
            Annotation::VarType { name, ty: t } => ty("VarType", Some(name), *t, out),
            Annotation::MethodType { name, ty: t } => ty("MethodType", Some(name), *t, out),
            Annotation::ConstType { name, ty: t } => ty("ConstType", Some(name), *t, out),
            Annotation::IvarType { name, ty: t } => ty("IvarType", Some(name), *t, out),
            Annotation::ReturnType(t) => ty("ReturnType", None, *t, out),
            Annotation::BlockType(t) => ty("BlockType", None, *t, out),
            Annotation::SelfMethod { ty: t, method } => ty("SelfMethod", Some(method), *t, out),
            Annotation::SelfType(t) => ty("SelfType", None, *t, out),
            Annotation::InstanceType(t) => ty("InstanceType", None, *t, out),
            Annotation::ModuleType(t) => ty("ModuleType", None, *t, out),
            Annotation::BreakType(t) => ty("BreakType", None, *t, out),
            Annotation::Dynamic(names) => {
                out.push_str("Dynamic");
                for (name, kind) in names {
                    let kind = match kind {
                        DynamicKind::Instance => "instance",
                        DynamicKind::Module => "module",
                        DynamicKind::ModuleInstance => "module_instance",
                    };
                    out.push_str(&format!(" {kind}:{name}"));
                }
            }
            Annotation::Implements(modules) => {
                out.push_str("Implements");
                for module in modules {
                    out.push_str(&format!(
                        " {}{}[{}]",
                        if module.singleton { "singleton:" } else { "" },
                        module.name,
                        module.args.join(",")
                    ));
                }
            }
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use steep_rbs::definition::{Builder, Entries};
    use steep_rbs::{ast, env::Environment};
    use steep_types::Types;

    pub(crate) fn entries(types: &mut Types) -> Entries {
        let signature = ast::read(
            "class Object\nend\nclass Array[unchecked out E]\nend\n",
            types,
        )
        .expect("parse");
        let mut environment = Environment::new();
        environment.insert(&signature);
        let resolved = environment.resolve(&signature, types).expect("resolve");
        Entries::build(&[resolved], types)
    }

    fn read(src: &str) -> Result<Option<String>, String> {
        let mut types = Types::new();
        let entries = entries(&mut types);
        let mut factory = Factory::new(Builder::new(&entries, &mut types));
        Ok(parse(src, &mut factory)?.map(|annotation| {
            let mut out = String::new();
            annotation.render(&factory, &mut out);
            out
        }))
    }

    #[test]
    fn reads_each_kind_of_type_annotation() {
        assert_eq!(
            read("@type var x: Array[String]").unwrap().unwrap(),
            "VarType x (Name::Instance Array (Name::Instance String))"
        );
        assert_eq!(
            read("note @type ivar @y : Integer?").unwrap().unwrap(),
            "IvarType @y (Union  (Name::Instance Integer) (Nil ))"
        );
        assert_eq!(
            read("@type instance: Foo").unwrap().unwrap(),
            "InstanceType (Name::Instance Foo)"
        );
        assert_eq!(
            read("@type module: singleton(Foo)").unwrap().unwrap(),
            "ModuleType (Name::Singleton Foo)"
        );
        assert_eq!(
            read("@type self_method: Foo#bar").unwrap().unwrap(),
            "SelfMethod bar (Name::Instance Foo)"
        );
        assert_eq!(read("just prose").unwrap(), None);
    }

    #[test]
    fn a_type_that_does_not_cover_the_rest_of_the_comment_is_an_error() {
        assert!(read("@type var x: Integer String").is_err());
        assert!(read("@type return: ").is_err());
    }

    #[test]
    fn reads_dynamic_and_implements_lists() {
        assert_eq!(
            read("@dynamic foo, self.bar ,self?.baz").unwrap().unwrap(),
            "Dynamic instance:foo module:bar module_instance:baz"
        );
        assert_eq!(
            read("@implements A[X, Y], singleton(::B)")
                .unwrap()
                .unwrap(),
            "Implements A[X,Y] singleton:::B[]"
        );
        assert_eq!(read("@implements singleton(A[X])").unwrap(), None);
    }
}
