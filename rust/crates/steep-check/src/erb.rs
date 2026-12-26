//! `Herb.extract_ruby(source, semicolons: true, comments: true)`: the Ruby
//! of an ERB template, every byte outside its tags a space, so that its
//! lines and columns stay the template's.

/// The openings of a tag, in the order Herb tries them.
const OPENINGS: &[&str] = &[
    "<%==",
    "<%%=",
    "<%graphql",
    "<%=",
    "<%#",
    "<%-",
    "<%%",
    "<%",
];
/// The openings whose content is not Ruby.
const LITERAL: &[&str] = &["<%%", "<%%=", "<%graphql"];
const CLOSINGS: &[&str] = &["%%>", "=%>", "-%>", "%>"];

/// The Ruby in `source`, which Herb reads as a C string, up to its first
/// NUL.
pub fn extract_ruby(source: &[u8]) -> Vec<u8> {
    let end = source.iter().position(|&b| b == 0).unwrap_or(source.len());
    let source = &source[..end];
    let mut out = Vec::with_capacity(source.len());
    let mut at = 0;
    while at < source.len() {
        let Some(opening) = prefix(&source[at..], OPENINGS) else {
            out.push(match source[at] {
                newline @ (b'\n' | b'\r') => newline,
                _ => b' ',
            });
            at += 1;
            continue;
        };
        at += opening.len();
        let content = &source[at..at + content_length(&source[at..])];
        at += content.len();
        let closing = prefix(&source[at..], CLOSINGS).unwrap_or("");
        at += closing.len();

        if opening == "<%#" {
            comment(content, &mut out);
            pad(closing.len(), &mut out);
            continue;
        }
        pad(opening.len(), &mut out);
        if LITERAL.contains(&opening) {
            pad(content.len(), &mut out);
        } else {
            out.extend_from_slice(content);
        }
        if !closing.is_empty() {
            out.extend_from_slice(b" ;");
            pad(closing.len() - 2, &mut out);
        }
    }
    out
}

/// How much of `text` a tag holds: up to its closing, the next tag's
/// opening, or the end.
fn content_length(text: &[u8]) -> usize {
    (0..text.len())
        .find(|&at| text[at..].starts_with(b"<%") || prefix(&text[at..], CLOSINGS).is_some())
        .unwrap_or(text.len())
}

/// A `<%# … %>` as Ruby comments, one per line.
fn comment(content: &[u8], out: &mut Vec<u8>) {
    out.extend_from_slice(if content.contains(&b'\n') {
        b"#  "
    } else {
        b"  #"
    });
    for (index, line) in content.split(|&b| b == b'\n').enumerate() {
        if index == 0 {
            out.extend_from_slice(line);
        } else {
            out.extend_from_slice(b"\n#");
            out.extend_from_slice(line.strip_prefix(b" ").unwrap_or(line));
        }
    }
}

fn prefix(text: &[u8], among: &[&'static str]) -> Option<&'static str> {
    among
        .iter()
        .copied()
        .find(|tag| text.starts_with(tag.as_bytes()))
}

fn pad(count: usize, out: &mut Vec<u8>) {
    out.resize(out.len() + count, b' ');
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each template and what `scripts/erb_cases.rb` has Herb extract.
    const CASES: &str = include_str!("erb_cases.txt");

    #[test]
    fn extracts_what_herb_extracts() {
        let mut count = 0;
        for case in CASES.split_terminator("\n====\n") {
            let (template, expected) = case.split_once("\n----\n").expect("a case");
            let actual = extract_ruby(template.as_bytes());
            assert_eq!(String::from_utf8_lossy(&actual), expected, "{template:?}");
            count += 1;
        }
        assert!(count > 200, "{count} cases");
    }
}
