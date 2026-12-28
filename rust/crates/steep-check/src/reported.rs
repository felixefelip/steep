//! The code `Source.parse` parses of a file, and the diagnostics
//! `TypeCheckService::SourceFile#diagnostics` reports of it.

use crate::construction::Typing;
use crate::diagnostics;
use crate::ignores::{IgnoreRanges, Located};
use crate::module_self_types;
use crate::postconditions::Raw;
use crate::source::{Lines, ParseError, Source};

/// `source` as it is parsed: the Ruby of an ERB template, or a `.rb` with the
/// annotations of its module self types `entry` in place.
pub fn parsed_code(
    source: Vec<u8>,
    path: &str,
    erb_convention: bool,
    entry: Option<&Raw>,
) -> Result<Vec<u8>, Unparsed> {
    let mut code = source;
    if path.ends_with(".erb") {
        code = match crate::erb::extract_ruby(&code) {
            Ok(ruby) => ruby.into_bytes(),
            Err(message) => {
                return Err(Unparsed {
                    error: ParseError::Syntax(message),
                    code,
                })
            }
        };
        if let Some(class) = module_self_types::erb_class(path).filter(|_| erb_convention) {
            code.extend(format!("\n# @type self_method: {class}#__rbs_infer__body").bytes());
        }
    }
    Ok(match entry {
        Some(entry) => module_self_types::inject(&code, path, entry),
        None => code,
    })
}

/// A source that did not parse.
pub struct Unparsed {
    pub error: ParseError,
    pub code: Vec<u8>,
}

impl Unparsed {
    /// `None` where the parser does not say where it stopped.
    pub fn diagnostic(&self, path: &str) -> Option<Located<String>> {
        match &self.error {
            ParseError::Annotation { message, range } => Some(Located {
                class: "Ruby::AnnotationSyntaxError",
                range: (range.begin, range.end),
                item: format!("Type annotation has a syntax error: {message}"),
            }),
            ParseError::Syntax(_) => {
                steep_syntax::syntax_error(&self.code, path).map(|(message, range)| Located {
                    class: "Ruby::SyntaxError",
                    range: (range.begin, range.end),
                    item: format!("SyntaxError: {message}"),
                })
            }
        }
    }
}

/// The diagnostics of a checked source once its ignore comments are applied,
/// and the classes of the ones that point nowhere.
pub fn of_checked(
    typing: &Typing,
    parsed: &Source,
    code: &[u8],
) -> (Vec<Located<String>>, Vec<&'static str>) {
    let mut located = Vec::new();
    let mut unlocated = Vec::new();
    for error in &typing.diagnostics() {
        // SAFETY: every error node is a node of the tree that was checked or
        // one the typing keeps.
        let node = error.node.map(|n| unsafe { &*n });
        let note = error.note.as_deref();
        match diagnostics::location(error.class, node, note) {
            Some(range) => located.push(Located {
                class: error.class,
                range,
                item: diagnostics::message(error.class, node, note),
            }),
            None => unlocated.push(error.class),
        }
    }
    let lines = Lines::new(code);
    let (mut kept, made) = IgnoreRanges::new(&parsed.ignores, &lines).filter(code, &lines, located);
    kept.extend(made.into_iter().map(|d| Located {
        class: d.class,
        range: d.range,
        item: diagnostics::message(d.class, None, None),
    }));
    (kept, unlocated)
}

/// `Parser::Source::Range#as_lsp_range` of the byte offsets `begin` and
/// `end`: lines 0-based, columns in characters.
pub fn lsp_range(code: &[u8], (begin, end): (u32, u32)) -> ((u32, u32), (u32, u32)) {
    let position = |offset: u32| {
        let before = &code[..(offset as usize).min(code.len())];
        let start = before
            .iter()
            .rposition(|&b| b == b'\n')
            .map_or(0, |at| at + 1);
        let line = before.iter().filter(|&&b| b == b'\n').count() as u32;
        (line, diagnostics::char_offset(&before[start..], u32::MAX))
    };
    (position(begin), position(end))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lsp_ranges_count_lines_from_zero_and_columns_in_characters() {
        let code = "a = 1\né = b\n".as_bytes();
        assert_eq!(lsp_range(code, (0, 1)), ((0, 0), (0, 1)));
        assert_eq!(lsp_range(code, (11, 12)), ((1, 4), (1, 5)));
        assert_eq!(lsp_range(code, (13, 99)), ((2, 0), (2, 0)));
    }

    #[test]
    fn an_erb_template_is_the_body_of_its_views_method() {
        let code = parsed_code(
            b"<p><%= a %></p>".to_vec(),
            "app/views/a/b.html.erb",
            true,
            None,
        );
        let code = String::from_utf8(code.ok().unwrap()).unwrap();
        assert_eq!(
            code.lines().last(),
            Some("# @type self_method: ERBAB#__rbs_infer__body")
        );
    }
}
