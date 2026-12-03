//! The tree the `parser` gem builds: a node's type and its children, which
//! are nodes, symbols, strings, numbers, `nil`, `true` or `false`.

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
}

#[derive(Clone, Debug, PartialEq)]
pub struct Tree {
    pub kind: &'static str,
    pub children: Vec<Child>,
    /// A `:begin` or `:hash` written without delimiters: `loc.begin` and
    /// `loc.end` are `nil`, which `Builder#begin` and `#kwargs?` read.
    pub bare: bool,
}

impl Tree {
    pub fn new(kind: &'static str, children: Vec<Child>) -> Tree {
        Tree {
            kind,
            children,
            bare: false,
        }
    }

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
        out.push(b'(');
        out.extend_from_slice(self.kind.as_bytes());
        for child in &self.children {
            out.push(b' ');
            match child {
                Child::Node(tree) => tree.render(out),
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
                Child::Bool(value) => {
                    out.extend_from_slice(if *value { b"true" } else { b"false" })
                }
            }
        }
        out.push(b')');
    }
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
