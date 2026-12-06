//! `Steep::Diagnostic::Ruby`: where each diagnostic points and its
//! `header_line`, for the classes whose node says it all; the others carry
//! a `Note` made where they are reported.

use steep_syntax::builder::Range;
use steep_syntax::Tree;

use crate::construction::Note;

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
                    let (selector, whole) = (part(send, "selector"), expression(send));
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
