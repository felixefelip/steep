//! The canonical text `scripts/steep_binding_scans.rb` writes a scan in:
//! `nil`, `true`, `false`, integers, `:symbol`, `"string"`, `[array]`,
//! `{set}` and `{key=>value}` sorted by their text, `Name(field=value …)`.

use std::collections::{BTreeMap, BTreeSet};

/// `ScanCanon.escape`.
pub fn escape(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            ' ' => out.push_str("\\s"),
            '(' => out.push_str("\\o"),
            ')' => out.push_str("\\c"),
            '[' => out.push_str("\\a"),
            ']' => out.push_str("\\z"),
            '{' => out.push_str("\\b"),
            '}' => out.push_str("\\e"),
            '=' => out.push_str("\\q"),
            '>' => out.push_str("\\g"),
            '"' => out.push_str("\\d"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            other => out.push(other),
        }
    }
    out
}

pub trait Canon {
    fn canon(&self) -> String;
}

/// A Ruby symbol.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Sym(pub String);

impl Sym {
    pub fn new(text: impl Into<String>) -> Sym {
        Sym(text.into())
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl Canon for Sym {
    fn canon(&self) -> String {
        format!(":{}", escape(&self.0))
    }
}

impl Canon for String {
    fn canon(&self) -> String {
        format!("\"{}\"", escape(self))
    }
}

impl Canon for bool {
    fn canon(&self) -> String {
        self.to_string()
    }
}

impl Canon for usize {
    fn canon(&self) -> String {
        self.to_string()
    }
}

impl<T: Canon> Canon for Option<T> {
    fn canon(&self) -> String {
        match self {
            Some(value) => value.canon(),
            None => "nil".to_string(),
        }
    }
}

impl<T: Canon> Canon for std::rc::Rc<T> {
    fn canon(&self) -> String {
        (**self).canon()
    }
}

impl<T: Canon> Canon for Vec<T> {
    fn canon(&self) -> String {
        let items: Vec<String> = self.iter().map(Canon::canon).collect();
        format!("[{}]", items.join(" "))
    }
}

impl<T: Canon> Canon for BTreeSet<T> {
    fn canon(&self) -> String {
        let mut items: Vec<String> = self.iter().map(Canon::canon).collect();
        items.sort();
        format!("{{{}}}", items.join(" "))
    }
}

fn map_canon<'m, K: Canon + 'm, V: Canon + 'm>(
    entries: impl Iterator<Item = (&'m K, &'m V)>,
) -> String {
    let mut items: Vec<String> = entries
        .map(|(key, value)| format!("{}=>{}", key.canon(), value.canon()))
        .collect();
    items.sort();
    format!("{{{}}}", items.join(" "))
}

impl<K: Canon, V: Canon> Canon for BTreeMap<K, V> {
    fn canon(&self) -> String {
        map_canon(self.iter())
    }
}

impl<K: Canon, V: Canon> Canon for indexmap::IndexMap<K, V> {
    fn canon(&self) -> String {
        map_canon(self.iter())
    }
}

impl<A: Canon, B: Canon> Canon for (A, B) {
    fn canon(&self) -> String {
        format!("[{} {}]", self.0.canon(), self.1.canon())
    }
}

impl<A: Canon, B: Canon, C: Canon> Canon for (A, B, C) {
    fn canon(&self) -> String {
        format!("[{} {} {}]", self.0.canon(), self.1.canon(), self.2.canon())
    }
}

/// `Name(field=value …)`.
pub fn record(name: &str, fields: &[(&str, String)]) -> String {
    let fields: Vec<String> = fields
        .iter()
        .map(|(field, value)| format!("{field}={value}"))
        .collect();
    format!("{name}({})", fields.join(" "))
}
