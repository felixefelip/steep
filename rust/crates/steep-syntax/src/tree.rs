//! The tree the `parser` gem builds: a node's type and its children, which
//! are nodes, symbols, strings, numbers, `nil`, `true` or `false`.

use crate::builder::{Map, Range};

#[derive(Clone, Debug, PartialEq)]
pub enum Child {
    Node(Tree),
    Sym(Vec<u8>),
    Str(Vec<u8>),
    /// An integer, in decimal.
    Int(String),
    Float(f64),
    /// `Rational#to_s`.
    Rational(String),
    /// `Complex#to_s`.
    Complex(String),
    Nil,
    Bool(bool),
    /// The `TypeAssertion` or `TypeApplication` comment an `:assertion` or
    /// `:tapp` node carries, by its byte range.
    Comment(Range),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Tree {
    pub kind: &'static str,
    pub children: Vec<Child>,
    /// `node.location`, in byte offsets.
    pub loc: Option<Map>,
}

impl Tree {
    /// `node.updated(type)`.
    pub fn retyped(mut self, kind: &'static str) -> Tree {
        self.kind = kind;
        self
    }

    pub fn node(&self, index: usize) -> Option<&Tree> {
        match self.children.get(index) {
            Some(Child::Node(tree)) => Some(tree),
            _ => None,
        }
    }

    /// The canonical text `rust/scripts/ruby_trees.rb` writes.
    pub fn render(&self, out: &mut Vec<u8>) {
        self.render_with(out, None);
    }

    /// The canonical text with each node's source map, as
    /// `LOCATIONS=1 ruby_trees.rb` writes it: `chars` maps each byte offset
    /// to the character offset the `parser` gem counts in.
    pub fn render_with(&self, out: &mut Vec<u8>, chars: Option<&[u32]>) {
        out.push(b'(');
        out.extend_from_slice(self.kind.as_bytes());
        if let Some(chars) = chars {
            render_map(self.loc.as_ref(), chars, out);
        }
        for child in &self.children {
            out.push(b' ');
            match child {
                Child::Node(tree) => tree.render_with(out, chars),
                Child::Sym(name) => {
                    out.push(b':');
                    escape(name, out);
                }
                Child::Str(text) => {
                    out.push(b'"');
                    escape(text, out);
                    out.push(b'"');
                }
                Child::Int(text) | Child::Rational(text) | Child::Complex(text) => {
                    let prefix: &[u8] = match child {
                        Child::Rational(_) => b"r:",
                        Child::Complex(_) => b"c:",
                        _ => b"",
                    };
                    out.extend_from_slice(prefix);
                    out.extend_from_slice(text.as_bytes());
                }
                Child::Float(value) => out.extend_from_slice(float_inspect(*value).as_bytes()),
                Child::Nil => out.extend_from_slice(b"nil"),
                Child::Comment(range) => {
                    let (begin, end) = match chars {
                        Some(chars) => (chars[range.begin as usize], chars[range.end as usize]),
                        None => (range.begin, range.end),
                    };
                    out.extend_from_slice(format!("#{begin}-{end}").as_bytes());
                }
                Child::Bool(value) => {
                    out.extend_from_slice(if *value { b"true" } else { b"false" })
                }
            }
        }
        out.push(b')');
    }
}

fn render_map(map: Option<&Map>, chars: &[u32], out: &mut Vec<u8>) {
    let Some(map) = map else {
        out.extend_from_slice(b"{}");
        return;
    };
    let mut parts: Vec<String> = map
        .parts
        .iter()
        .filter_map(|(name, range)| {
            range.map(|r| {
                format!(
                    "{name}={}-{}",
                    chars[r.begin as usize], chars[r.end as usize]
                )
            })
        })
        .collect();
    if let Some(r) = map.expression {
        parts.push(format!(
            "expression={}-{}",
            chars[r.begin as usize], chars[r.end as usize]
        ));
    }
    parts.sort();
    out.extend_from_slice(format!("{{{}|{}}}", map.class, parts.join(",")).as_bytes());
}

/// The character offset of each byte offset of `source`, and of its end:
/// `Prism::Translation::Parser#build_offset_cache`.
pub fn char_offsets(source: &[u8]) -> Vec<u32> {
    let mut out = Vec::with_capacity(source.len() + 1);
    let mut chars = 0u32;
    let mut index = 0;
    while index < source.len() {
        let width = match source[index] {
            b if b < 0x80 => 1,
            b if b >> 5 == 0b110 => 2,
            b if b >> 4 == 0b1110 => 3,
            b if b >> 3 == 0b11110 => 4,
            _ => 1,
        };
        let width = width.min(source.len() - index);
        let valid = (1..width).all(|k| source[index + k] >> 6 == 0b10);
        let width = if valid { width } else { 1 };
        for _ in 0..width {
            out.push(chars);
        }
        chars += 1;
        index += width;
    }
    out.push(chars);
    out
}

/// `Canon.escape`.
fn escape(text: &[u8], out: &mut Vec<u8>) {
    for &byte in text {
        match byte {
            b'\\' => out.extend_from_slice(b"\\\\"),
            b'\n' => out.extend_from_slice(b"\\n"),
            b'\t' => out.extend_from_slice(b"\\t"),
            b'(' => out.extend_from_slice(b"\\("),
            b')' => out.extend_from_slice(b"\\)"),
            b' ' => out.extend_from_slice(b"\\s"),
            b',' => out.extend_from_slice(b"\\c"),
            b'?' => out.extend_from_slice(b"\\q"),
            other => out.push(other),
        }
    }
}

/// `Float#inspect`.
pub fn float_inspect(value: f64) -> String {
    if value.is_nan() {
        return "NaN".to_string();
    }
    if value.is_infinite() {
        return if value > 0.0 { "Infinity" } else { "-Infinity" }.to_string();
    }
    if value == 0.0 {
        return if value.is_sign_negative() {
            "-0.0"
        } else {
            "0.0"
        }
        .to_string();
    }
    let sign = if value < 0.0 { "-" } else { "" };
    let scientific = format!("{:e}", value.abs());
    let (mantissa, exponent) = scientific.split_once('e').expect("exponent");
    let digits: String = mantissa.chars().filter(|c| *c != '.').collect();
    let exponent: i32 = exponent.parse().expect("exponent");
    let decpt = exponent + 1;
    if !(-3..=15).contains(&decpt) {
        let (first, rest) = digits.split_at(1);
        let rest = if rest.is_empty() { "0" } else { rest };
        return format!(
            "{sign}{first}.{rest}e{}{:02}",
            if exponent < 0 { '-' } else { '+' },
            exponent.abs()
        );
    }
    if decpt <= 0 {
        return format!("{sign}0.{}{digits}", "0".repeat((-decpt) as usize));
    }
    let decpt = decpt as usize;
    if decpt >= digits.len() {
        return format!("{sign}{digits}{}.0", "0".repeat(decpt - digits.len()));
    }
    format!("{sign}{}.{}", &digits[..decpt], &digits[decpt..])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn floats_render_as_ruby_inspects_them() {
        assert_eq!(float_inspect(0.1), "0.1");
        assert_eq!(float_inspect(-3.5e20), "-3.5e+20");
        assert_eq!(float_inspect(1e100), "1.0e+100");
        assert_eq!(float_inspect(1.5), "1.5");
        assert_eq!(float_inspect(100.0), "100.0");
        assert_eq!(float_inspect(1e16), "1.0e+16");
        assert_eq!(float_inspect(1e15), "1.0e+15");
        assert_eq!(float_inspect(123456789012345.0), "123456789012345.0");
        assert_eq!(float_inspect(1234567890123456.0), "1.234567890123456e+15");
        assert_eq!(float_inspect(0.0001), "0.0001");
        assert_eq!(float_inspect(0.00001), "1.0e-05");
    }
}
