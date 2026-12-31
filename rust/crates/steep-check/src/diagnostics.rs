//! `Steep::Diagnostic::Ruby`: where each diagnostic points and its
//! `header_line`, for the classes whose node says it all; the others carry
//! a `Note` made where they are reported. `ResultPrinter` and
//! `ResultPrinter2` print a subtyping failure path as `detail_lines`.

use steep_syntax::builder::Range;
use steep_syntax::Tree;

use steep_types::TypeId;

use crate::construction::Note;
use crate::subtyping::{Face, Rel, Step, Why, R};
use crate::supers::is_super;
use crate::types::Steep;

/// `Diagnostic::Ruby::<class>#location`, as byte offsets.
pub fn location(class: &str, node: Option<&Tree>, note: Option<&Note>) -> Option<(u32, u32)> {
    if let Some(range) = note.and_then(|note| note.range) {
        return range;
    }
    let node = node?;
    let range = match class.strip_prefix("Ruby::").unwrap_or(class) {
        "InsufficientPositionalArguments" | "InsufficientKeywordArguments" => {
            let send = match node.kind {
                "send" | "csend" => Some(node),
                "block" | "numblock" | "itblock" => node.node(0),
                _ => None,
            };
            match send {
                Some(send) => {
                    let name = if is_super(send) {
                        "keyword"
                    } else {
                        "selector"
                    };
                    let (selector, whole) = (part(send, name), expression(send));
                    selector.zip(whole).map(|(selector, whole)| Range {
                        begin: selector.begin,
                        end: whole.end,
                    })
                }
                None => expression(node),
            }
        }
        "UnexpectedKeywordArgument" => match node.kind {
            "pair" => node.node(0).and_then(expression),
            _ => expression(node),
        },
        "NoMethod" => match node.kind {
            "send" => part(node, "operator").or_else(|| part(node, "selector")),
            "block" | "numblock" | "itblock" => node.node(0).and_then(|s| part(s, "selector")),
            _ => None,
        }
        .or_else(|| expression(node)),
        "UnexpectedBlockGiven" | "BlockBodyTypeMismatch" => {
            join(part(node, "begin"), part(node, "end"))
        }
        "RequiredBlockMissing" => match node.kind {
            "super" | "zsuper" => part(node, "keyword"),
            _ => part(node, "selector"),
        },
        "MethodArityMismatch" => {
            let args = match node.kind {
                "def" => node.node(1),
                "defs" => node.node(2),
                _ => None,
            };
            args.and_then(expression).or_else(|| part(node, "name"))
        }
        "MethodBodyTypeMismatch" => match node.kind {
            "block" => node.node(0).and_then(|s| part(s, "selector")),
            _ => part(node, "name"),
        },
        "UnknownConstant"
        | "UnknownInstanceVariable"
        | "UnknownGlobalVariable"
        | "SetterBodyTypeMismatch"
        | "UndeclaredMethodDefinition"
        | "MethodDefinitionInUndeclaredModule"
        | "ClassModuleMismatch" => part(node, "name"),
        "MethodDefinitionMissing" | "UnexpectedDynamicMethod" => node.node(0).and_then(expression),
        _ => expression(node),
    };
    range.map(|r| (r.begin, r.end))
}

/// `header_line`.
pub fn header(class: &str, node: Option<&Tree>, note: Option<&Note>) -> String {
    if let Some(header) = note.and_then(|note| note.header.clone()) {
        return header;
    }
    let name = class.strip_prefix("Ruby::").unwrap_or(class);
    let kind = node.map_or("", |node| node.kind);
    match name {
        "UnexpectedPositionalArgument" => "Unexpected positional argument".to_string(),
        "InsufficientPositionalArguments" => "More positional arguments are required".to_string(),
        "UnexpectedKeywordArgument" => "Unexpected keyword argument".to_string(),
        "UnexpectedBlockGiven" => "The method cannot be called with a block".to_string(),
        "RequiredBlockMissing" => "The method cannot be called without a block".to_string(),
        "UnexpectedJump" => "Cannot jump from here".to_string(),
        "UnexpectedJumpValue" => format!("The value given to {kind} will be ignored"),
        "UnexpectedYield" => "No block given for `yield`".to_string(),
        "FallbackAny" => "Cannot detect the type of the expression".to_string(),
        "UnreachableBranch" => "The branch is unreachable".to_string(),
        "RedundantIgnoreComment" => "Redundant ignore comment".to_string(),
        "InvalidIgnoreComment" => "Invalid ignore comment".to_string(),
        "UnannotatedEmptyCollection" => format!("Empty {kind} doesn't have type annotation"),
        "UnsupportedSyntax" => format!("Syntax `{kind}` is not supported in Steep"),
        "MethodDefinitionInUndeclaredModule" => {
            let method = node.and_then(|node| match node.kind {
                "def" => crate::construction::sym(node.children.first()),
                "defs" => crate::construction::sym(node.children.get(1)),
                _ => None,
            });
            format!(
                "Method `{}` is defined in undeclared module",
                method.unwrap_or_default()
            )
        }
        _ => name.to_string(),
    }
}

/// `full_message`.
pub fn message(class: &str, node: Option<&Tree>, note: Option<&Note>) -> String {
    let header = header(class, node, note);
    match note.and_then(|note| note.detail.as_deref()) {
        Some(detail) => format!("{header}\n{detail}"),
        None => header,
    }
}

/// What `Relation#type?`, `#method?` and the others say of a relation.
#[derive(PartialEq)]
enum Sort {
    Type,
    Method,
    Entry,
    Interface,
    Function,
    Params,
    Block,
}

fn sort(steep: &Steep, relation: &Rel) -> Sort {
    let (sub, sup) = match *relation {
        Rel::Interface(_) => return Sort::Interface,
        Rel::Entry(..) | Rel::EntryMethod(..) => return Sort::Entry,
        Rel::Pair(sub, sup) => (sub, sup),
    };
    let k = &steep.k;
    let is = |side: Option<TypeId>, kind| side.is_some_and(|t| steep.kind(t) == kind);
    let both = |kind| is(sub, kind) && is(sup, kind);
    if both(k.method_type) {
        Sort::Method
    } else if both(k.function) {
        Sort::Function
    } else if both(k.params) {
        Sort::Params
    } else if (sub.is_none() || is(sub, k.block)) && (sup.is_none() || is(sup, k.block)) {
        Sort::Block
    } else {
        Sort::Type
    }
}

fn side_text(steep: &mut Steep, ty: TypeId) -> String {
    if steep.kind(ty) == steep.k.method_type {
        let method_type = steep.read_method_type(ty);
        return crate::type_text::method_type(steep, &method_type);
    }
    crate::type_text::to_s(steep, ty)
}

/// `Shape#to_s`.
fn shape_text(steep: &Steep, shape: &Face) -> String {
    let mut methods: Vec<&str> = shape.methods.iter().map(|name| &**name).collect();
    methods.sort_unstable();
    format!(
        "#<Steep::Interface::Shape: type={}, private?={}, methods={{{}}}",
        crate::type_text::to_s(steep, shape.ty),
        shape.private,
        methods.join(", ")
    )
}

/// `Shape::Entry#to_s`.
fn entry_text(steep: &mut Steep, method_types: &[TypeId]) -> String {
    let types: Vec<String> = method_types
        .iter()
        .map(|&ty| side_text(steep, ty))
        .collect();
    format!("{{ {} }}", types.join(" || "))
}

/// `Relation#to_s`.
fn relation_text(steep: &mut Steep, relation: &Rel) -> String {
    let (sub, sup) = match relation {
        Rel::Interface(faces) => (shape_text(steep, &faces.0), shape_text(steep, &faces.1)),
        Rel::Entry(sub, sup) => (entry_text(steep, sub), entry_text(steep, sup)),
        Rel::EntryMethod(sub, sup) => (entry_text(steep, sub), side_text(steep, *sup)),
        Rel::Pair(sub, sup) => {
            let mut side =
                |side: &Option<TypeId>| side.map_or(String::new(), |ty| side_text(steep, ty));
            (side(sub), side(sup))
        }
    };
    format!("{sub} <: {sup}")
}

/// `ResultPrinter#relation_message`.
fn relation_message(steep: &mut Steep, step: &Step) -> Option<String> {
    match sort(steep, &step.relation) {
        Sort::Type | Sort::Method => Some(relation_text(steep, &step.relation)),
        Sort::Block => Some("(Blocks are incompatible)".to_string()),
        Sort::Params => Some("(Params are incompatible)".to_string()),
        Sort::Entry | Sort::Interface | Sort::Function => None,
    }
}

/// `ResultPrinter2#result_line`.
fn result_line(steep: &mut Steep, step: &Step) -> Option<String> {
    let Some(error) = &step.error else {
        return Some(relation_text(steep, &step.relation));
    };
    let relation = relation_text(steep, &step.relation);
    match error {
        Why::UnknownPair | Why::LoopAbort => None,
        Why::UnsatisfiedConstraints => Some(format!("Unsatisfied constraints: {relation}")),
        Why::MethodMissing(name) => Some(format!("Method `{name}` is missing")),
        Why::BlockMismatch => Some(format!("Incomaptible block: {relation}")),
        Why::ParameterMismatch => Some(match (sort(steep, &step.relation), &step.relation) {
            (Sort::Params, Rel::Pair(sub, sup)) => {
                let sup = sup.map_or(String::new(), |t| crate::type_text::to_s(steep, t));
                let sub = sub.map_or(String::new(), |t| crate::type_text::to_s(steep, t));
                format!("Incompatible arity: {sup} and {sub}")
            }
            _ => format!("Incompatible arity: {relation}"),
        }),
        Why::PolyMethodSubtyping => Some(format!(
            "Unsupported polymorphic method comparison: {relation}"
        )),
        Why::SelfBindingMismatch => Some(format!("Incompatible block self type: {relation}")),
    }
}

fn indented(messages: Vec<String>) -> Option<String> {
    let lines: Vec<String> = messages
        .into_iter()
        .enumerate()
        .map(|(index, message)| format!("{}{message}", "  ".repeat(index + 1)))
        .collect();
    (!lines.is_empty()).then(|| lines.join("\n"))
}

/// `ResultPrinter#detail_lines`.
pub fn detail_lines(steep: &mut Steep, result: &R) -> Option<String> {
    let messages = result
        .failure_path()
        .into_iter()
        .filter_map(|step| relation_message(steep, step))
        .collect();
    indented(messages)
}

/// `ResultPrinter2#detail_lines`.
pub fn forwarding_detail_lines(steep: &mut Steep, result: &R) -> Option<String> {
    let messages = result
        .failure_path()
        .into_iter()
        .filter_map(|step| result_line(steep, step))
        .collect();
    indented(messages)
}

fn expression(node: &Tree) -> Option<Range> {
    node.loc.as_ref()?.expression
}

fn part(node: &Tree, name: &str) -> Option<Range> {
    node.loc.as_ref()?.get(name)
}

/// `Range#join`.
fn join(a: Option<Range>, b: Option<Range>) -> Option<Range> {
    let (a, b) = (a?, b?);
    Some(Range {
        begin: a.begin.min(b.begin),
        end: a.end.max(b.end),
    })
}

/// The character offset of byte `offset` in `code`, as `Parser` counts.
pub fn char_offset(code: &[u8], offset: u32) -> u32 {
    let end = (offset as usize).min(code.len());
    code[..end].iter().filter(|&&b| (b & 0xC0) != 0x80).count() as u32
}

/// `AnnotationsHelper.deprecated_annotation?`: the message of the last
/// annotation that says `deprecated`, `Some(None)` for one without a
/// message.
pub fn deprecated<'a>(
    annotations: impl DoubleEndedIterator<Item = &'a str>,
) -> Option<Option<String>> {
    for annotation in annotations.rev() {
        let Some(at) = annotation.find("deprecated") else {
            continue;
        };
        let rest = &annotation[at + "deprecated".len()..];
        let message = rest.strip_prefix(':').and_then(|after| {
            let text = after.trim_start_matches(|c: char| c.is_ascii_whitespace());
            let line = text.split('\n').next().unwrap_or("");
            (!line.is_empty()).then(|| line.to_string())
        });
        return Some(message);
    }
    None
}

/// `Diagnostic::Ruby::DeprecatedReference#header_line`.
pub fn deprecated_header(kind: &str, message: Option<&str>) -> String {
    let header = match kind {
        "const" | "casgn" => "The constant is deprecated",
        "gvar" | "gvasgn" => "The global variable is deprecated",
        _ => "The method is deprecated",
    };
    match message {
        Some(message) => format!("{header}: {message}"),
        None => header.to_string(),
    }
}
