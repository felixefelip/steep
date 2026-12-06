//! `Source::IgnoreRanges` and `SourceFile#diagnostics`: which of a file's
//! diagnostics its `steep:ignore` comments hide, and the diagnostics the
//! comments make themselves.

use steep_syntax::builder::Range;

use crate::source::{Ignore, Lines};

pub const REDUNDANT: &str = "Ruby::RedundantIgnoreComment";
pub const INVALID: &str = "Ruby::InvalidIgnoreComment";

/// A diagnostic of a file: its class, where it is as byte offsets, and
/// what the hiding reads of it.
pub struct Located<T> {
    pub class: &'static str,
    pub range: (u32, u32),
    pub item: T,
}

/// An ignore comment: its whole range, and what it says.
type Comment = (Range, Ignore);

pub struct IgnoreRanges<'s> {
    /// `ignored_lines`, by line, in the order the lines were first ignored.
    lines: Vec<(usize, &'s Comment)>,
    ranges: Vec<(&'s Comment, &'s Comment)>,
    errors: Vec<&'s Comment>,
}

fn keyword(ignore: &Ignore) -> Range {
    match ignore {
        Ignore::Start(range) | Ignore::End(range) | Ignore::Line(range, _) => *range,
    }
}

impl<'s> IgnoreRanges<'s> {
    pub fn new(ignores: &'s [Comment], lines: &Lines) -> IgnoreRanges<'s> {
        let line = |ignore: &Comment| lines.line(keyword(&ignore.1).begin);
        let mut all: Vec<&Comment> = ignores.iter().collect();
        all.sort_by_key(|ignore| line(ignore));
        let mut ranges = IgnoreRanges {
            lines: Vec::new(),
            ranges: Vec::new(),
            errors: Vec::new(),
        };
        let mut last_start = None;
        for ignore in all {
            match ignore.1 {
                Ignore::Start(_) => {
                    if let Some(start) = last_start.replace(ignore) {
                        ranges.errors.push(start);
                    }
                }
                Ignore::End(_) => match last_start.take() {
                    Some(start) => ranges.ranges.push((start, ignore)),
                    None => ranges.errors.push(ignore),
                },
                Ignore::Line(..) => {
                    if last_start.is_some() {
                        ranges.errors.push(ignore);
                    } else {
                        let at = line(ignore);
                        match ranges.lines.iter_mut().find(|(l, _)| *l == at) {
                            Some(slot) => slot.1 = ignore,
                            None => ranges.lines.push((at, ignore)),
                        }
                    }
                }
            }
        }
        if let Some(start) = last_start {
            ranges.errors.push(start);
        }
        ranges
    }

    /// `ignore?`: the comment that hides a diagnostic of `code` from
    /// `start_line` to `end_line`, if any.
    fn ignore(
        &self,
        code: &[u8],
        lines: &Lines,
        start_line: usize,
        end_line: usize,
        class: &str,
    ) -> Option<*const Comment> {
        let at_line = |line: usize| {
            let (_, ignore) = self.lines.iter().find(|(l, _)| *l == line)?;
            ignores_code(code, &ignore.1, class).then_some(*ignore as *const _)
        };
        if let Some(ignore) = at_line(start_line) {
            return Some(ignore);
        }
        if start_line != end_line {
            if let Some(ignore) = at_line(end_line) {
                return Some(ignore);
            }
        }
        self.ranges.iter().find_map(|(start, end)| {
            let range = lines.line(keyword(&start.1).begin)..=lines.line(keyword(&end.1).begin);
            (range.contains(&start_line) && range.contains(&end_line)).then_some(*start as *const _)
        })
    }

    /// `SourceFile#diagnostics`: the diagnostics no comment hides, and a
    /// `RedundantIgnoreComment` for each comment that hid none and an
    /// `InvalidIgnoreComment` for each that is misplaced.
    pub fn filter<T>(
        &self,
        code: &[u8],
        lines: &Lines,
        diagnostics: Vec<Located<T>>,
    ) -> (Vec<Located<T>>, Vec<Located<()>>) {
        let mut used: Vec<*const Comment> = Vec::new();
        let mut kept = Vec::new();
        for diagnostic in diagnostics {
            let (begin, end) = diagnostic.range;
            let first = lines.line(begin);
            let last = lines.line(end);
            match self.ignore(code, lines, first, last, diagnostic.class) {
                Some(ignore) => used.push(ignore),
                None => kept.push(diagnostic),
            }
        }
        let unused = |ignore: &Comment| !used.contains(&(ignore as *const _));
        let mut made = Vec::new();
        for (start, end) in &self.ranges {
            if unused(start) {
                made.push(Located {
                    class: REDUNDANT,
                    range: (keyword(&start.1).begin, keyword(&end.1).end),
                    item: (),
                });
            }
        }
        for (_, ignore) in &self.lines {
            if unused(ignore) {
                let range = keyword(&ignore.1);
                made.push(Located {
                    class: REDUNDANT,
                    range: (range.begin, range.end),
                    item: (),
                });
            }
        }
        for (range, _) in &self.errors {
            made.push(Located {
                class: INVALID,
                range: (range.begin, range.end),
                item: (),
            });
        }
        (kept, made)
    }
}

/// `ignore_code?`: whether an ignore line names the diagnostic `class`, or
/// names none and so hides them all.
fn ignores_code(code: &[u8], ignore: &Ignore, class: &str) -> bool {
    let Ignore::Line(_, diagnostics) = ignore else {
        return false;
    };
    let name = |range: &Range| &code[range.begin as usize..range.end as usize];
    let all = matches!(diagnostics.as_slice(), [(only, None)] if name(only) == b"all");
    if diagnostics.is_empty() || all {
        return true;
    }
    diagnostics
        .iter()
        .any(|(range, _)| class.strip_prefix("Ruby::").map(str::as_bytes) == Some(name(range)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn diagnostics(
        code: &[u8],
        found: &[(&'static str, &str)],
    ) -> (Vec<&'static str>, Vec<(&'static str, String)>) {
        let mut types = steep_types::Types::new();
        let entries = crate::annotation::tests::entries(&mut types);
        let mut factory =
            crate::factory::Factory::new(steep_rbs::definition::Builder::new(&entries, &mut types));
        let source = crate::source::parse(code, "x.rb", &mut factory).unwrap();
        let text = String::from_utf8_lossy(code);
        let located = found
            .iter()
            .map(|(class, word)| {
                let at = text.find(word).unwrap() as u32;
                Located {
                    class,
                    range: (at, at + word.len() as u32),
                    item: (),
                }
            })
            .collect();
        let lines = Lines::new(code);
        let (kept, made) = IgnoreRanges::new(&source.ignores, &lines).filter(code, &lines, located);
        let made = made
            .iter()
            .map(|d| {
                (
                    d.class,
                    String::from_utf8_lossy(&code[d.range.0 as usize..d.range.1 as usize])
                        .into_owned(),
                )
            })
            .collect();
        (kept.iter().map(|d| d.class).collect(), made)
    }

    #[test]
    fn a_line_comment_hides_the_diagnostics_it_names() {
        let code =
            b"a # steep:ignore NoMethod\nb # steep:ignore UnknownConstant\nc # steep:ignore\n";
        let (kept, made) = diagnostics(code, &[("Ruby::NoMethod", "a"), ("Ruby::NoMethod", "b")]);
        assert_eq!(kept, vec!["Ruby::NoMethod"]);
        assert_eq!(
            made,
            vec![
                (REDUNDANT, "steep:ignore UnknownConstant".to_string()),
                (REDUNDANT, "steep:ignore".to_string())
            ]
        );
    }

    #[test]
    fn a_range_hides_what_it_covers_and_unpaired_comments_are_invalid() {
        let code = b"# steep:ignore:start\nx\n# steep:ignore:end\ny\n# steep:ignore:end\n";
        let (kept, made) = diagnostics(code, &[("Ruby::NoMethod", "x"), ("Ruby::NoMethod", "y")]);
        assert_eq!(kept, vec!["Ruby::NoMethod"]);
        assert_eq!(made, vec![(INVALID, "# steep:ignore:end".to_string())]);
    }
}
