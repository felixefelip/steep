//! The text Steep writes for a type (`to_s`), which `Specializations` keys
//! its records on and writes into the sidecar.

use steep_types::TypeId;

use crate::literal::{range_atom, regexp_atom, unescape};
use crate::types::Steep;

/// The words Steep's own text and RBS differ in.
struct Words {
    /// A block's or a proc's parameters nothing is known of.
    unknown: &'static str,
    /// `void`, which RBS does not parse inside another type.
    void: &'static str,
    /// Whether a type parameter is written with its variance.
    variance: bool,
}

const STEEP: Words = Words {
    unknown: "",
    void: "void",
    variance: true,
};

const RBS: Words = Words {
    unknown: "(?)",
    void: RBS_VOID,
    variance: false,
};

/// The type variable `rbs_method_type` writes for `void`.
pub const RBS_VOID: &str = "Void__";

pub fn to_s(steep: &Steep, ty: TypeId) -> String {
    text(steep, &STEEP, ty)
}

fn text(steep: &Steep, words: &Words, ty: TypeId) -> String {
    let mut out = String::new();
    write(steep, ty, words, &mut out);
    out
}

fn write(steep: &Steep, ty: TypeId, words: &Words, out: &mut String) {
    let k = &steep.k;
    let kind = steep.kind(ty);
    let atom = steep.types.text(steep.atom(ty));
    let kids = steep.kids(ty);
    let fixed = [
        (k.any, "untyped"),
        (k.class, "class"),
        (k.instance, "instance"),
        (k.self_type, "self"),
        (k.top, "top"),
        (k.bot, "bot"),
        (k.boolean, "bool"),
        (k.void, words.void),
        (k.nil, "nil"),
    ];
    if let Some((_, text)) = fixed.iter().find(|(fixed, _)| *fixed == kind) {
        out.push_str(text);
    } else if kind == k.name_instance || kind == k.interface || kind == k.alias {
        out.push_str(atom);
        if !kids.is_empty() {
            out.push('[');
            joined(steep, kids, ", ", words, out);
            out.push(']');
        }
    } else if kind == k.singleton {
        out.push_str(&format!("singleton({atom})"));
    } else if kind == k.var {
        out.push_str(atom);
    } else if kind == k.literal {
        out.push_str(&literal_text(atom));
    } else if kind == k.regexp_literal {
        let (options, source) = regexp_atom(atom).unwrap_or_default();
        out.push_str(&regexp_inspect(&source, options));
    } else if kind == k.range_literal {
        out.push_str(&range_inspect(atom));
    } else if kind == k.union || kind == k.intersection {
        out.push('(');
        joined(
            steep,
            kids,
            if kind == k.union { " | " } else { " & " },
            words,
            out,
        );
        out.push(')');
    } else if kind == k.tuple {
        out.push('[');
        joined(steep, kids, ", ", words, out);
        out.push(']');
    } else if kind == k.finite_set {
        out.push_str("Set{");
        joined(steep, kids, ", ", words, out);
        out.push('}');
    } else if kind == k.record {
        record(steep, kids, words, out);
    } else if kind == k.object_state {
        object_state(steep, ty, words, out);
    } else if kind == k.anonymous_class {
        out.push_str(&format!("anonymous_class({atom})"));
    } else if kind == k.meta_class {
        out.push_str(&format!("singleton_class({atom})"));
    } else if kind == k.method_object {
        method_object(atom, out);
    } else if kind == k.proc {
        proc(steep, atom, kids, words, out);
    } else if kind == k.closed_proc {
        let digest = atom.split_once('|').map_or("", |(_, digest)| digest);
        out.push_str(&format!("proc(&{{{digest}}})"));
    } else if kind == k.block {
        block(steep, atom, kids, words, out);
    } else if kind == k.function {
        let (params, return_type) = function_parts(steep, ty);
        match params {
            Some(params) => write_params(steep, params, words, out),
            None => out.push_str("(?)"),
        }
        out.push_str(" -> ");
        write(steep, return_type, words, out);
    } else if kind == k.params {
        write_params(steep, ty, words, out);
    } else {
        let name = steep.types.text(kind);
        out.push_str(&format!("<% Steep::AST::Types::{name} %>"));
    }
}

fn joined(steep: &Steep, kids: &[TypeId], separator: &str, words: &Words, out: &mut String) {
    for (index, &kid) in kids.iter().enumerate() {
        if index > 0 {
            out.push_str(separator);
        }
        write(steep, kid, words, out);
    }
}

/// `Literal#to_s`: the value's `inspect`.
fn literal_text(atom: &str) -> String {
    let Some((tag, rest)) = atom.split_once(':') else {
        return atom.to_string();
    };
    match tag {
        "i" => rest.to_string(),
        "b" => rest.to_string(),
        "s" => string_inspect(&unescape(rest)),
        "y" => symbol_inspect(&unescape(rest)),
        _ => atom.to_string(),
    }
}

/// `Record#to_s`: its fields by the text of their keys.
fn record(steep: &Steep, fields: &[TypeId], words: &Words, out: &mut String) {
    let mut entries: Vec<(Vec<u8>, String, bool, TypeId)> = fields
        .iter()
        .map(|&field| {
            let (sort, text) = record_key(steep, field);
            let optional = steep.kind(field) == steep.k.optional_field;
            (sort, text, optional, steep.kids(field)[0])
        })
        .collect();
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    out.push_str("{ ");
    for (index, (_, key, optional, value)) in entries.iter().enumerate() {
        if index > 0 {
            out.push_str(", ");
        }
        if *optional {
            out.push('?');
        }
        out.push_str(key);
        out.push_str(" => ");
        write(steep, *value, words, out);
    }
    out.push_str(" }");
}

/// A record field's key, as it sorts and as `Record.key_text` writes it.
fn record_key(steep: &Steep, field: TypeId) -> (Vec<u8>, String) {
    let atom = steep.types.text(steep.atom(field));
    match atom.split_once(':') {
        Some(("y", name)) => (unescape(name), symbol_inspect(&unescape(name))),
        Some(("s", text)) => (unescape(text), string_inspect(&unescape(text))),
        Some(("c", name)) => (name.as_bytes().to_vec(), format!("singleton({name})")),
        Some((_, value)) => (value.as_bytes().to_vec(), value.to_string()),
        None => (atom.as_bytes().to_vec(), atom.to_string()),
    }
}

/// `Record.key_text`.
pub fn record_key_text(steep: &Steep, field: TypeId) -> String {
    record_key(steep, field).1
}

/// `ObjectState#to_s`: `back{@a: T, []: contents}`.
fn object_state(steep: &Steep, state: TypeId, words: &Words, out: &mut String) {
    let kids = steep.kids(state);
    write(steep, kids[0], words, out);
    out.push('{');
    let mut parts: Vec<String> = crate::types::state_ivars(steep, state)
        .into_iter()
        .map(|(name, value)| format!("{name}: {}", text(steep, words, value)))
        .collect();
    if let Some(contents) = crate::types::state_contents(steep, state) {
        parts.push(format!("[]: {}", text(steep, words, contents)));
    }
    out.push_str(&parts.join(", "));
    out.push('}');
}

fn method_object(atom: &str, out: &mut String) {
    let mut parts = atom.splitn(3, '|');
    let flags = parts.next().unwrap_or("00").as_bytes();
    let type_name = parts.next().unwrap_or("");
    let method = String::from_utf8_lossy(&unescape(parts.next().unwrap_or(""))).into_owned();
    let unbound = flags.first() == Some(&b'1');
    let singleton = flags.get(1) == Some(&b'1');
    out.push_str(&format!(
        "{}({type_name}{}{method})",
        if unbound { "unbound_method" } else { "method" },
        if singleton { "." } else { "#" }
    ));
}

/// A function's parameters, `None` for `(?)`, and its return type.
fn function_parts(steep: &Steep, function: TypeId) -> (Option<TypeId>, TypeId) {
    let kids = steep.kids(function);
    if steep.types.text(steep.atom(function)) == "-" {
        (None, kids[0])
    } else {
        (Some(kids[0]), kids[1])
    }
}

/// `Proc#to_s`: `^(params) [self: S] block -> R`.
fn proc(steep: &Steep, atom: &str, kids: &[TypeId], words: &Words, out: &mut String) {
    let flags = atom.as_bytes();
    let has_block = flags.first() == Some(&b'1');
    let has_self = flags.get(1) == Some(&b'1');
    let (params, return_type) = function_parts(steep, kids[0]);
    out.push('^');
    match params {
        Some(params) => write_params(steep, params, words, out),
        None => out.push_str(words.unknown),
    }
    out.push(' ');
    if has_self {
        let self_type = kids[1 + usize::from(has_block)];
        out.push_str(&format!("[self: {}] ", text(steep, words, self_type)));
    }
    if has_block {
        write(steep, kids[1], words, out);
        out.push(' ');
    }
    out.push_str("-> ");
    write(steep, return_type, words, out);
}

/// `Interface::Block#to_s`: `?{ (params) [self: S] -> R }`.
fn block(steep: &Steep, atom: &str, kids: &[TypeId], words: &Words, out: &mut String) {
    let flags = atom.as_bytes();
    if flags.first() == Some(&b'1') {
        out.push('?');
    }
    let (params, return_type) = function_parts(steep, kids[0]);
    out.push_str("{ ");
    match params {
        Some(params) => write_params(steep, params, words, out),
        None => out.push_str(words.unknown),
    }
    out.push(' ');
    if flags.get(1) == Some(&b'1') {
        out.push_str(&format!("[self: {}] ", text(steep, words, kids[1])));
    }
    out.push_str("-> ");
    write(steep, return_type, words, out);
    out.push_str(" }");
}

/// `Params#to_s`: the leading required positionals, the optionals before the
/// rest, the rest, then the keywords. A required positional after an
/// optional or the rest is not written.
fn write_params(steep: &Steep, params: TypeId, words: &Words, out: &mut String) {
    let kinds = steep.types.text(steep.atom(params)).as_bytes();
    let kids = steep.kids(params);
    let mut parts: Vec<String> = Vec::new();
    let leading = kinds.iter().take_while(|&&kind| kind == b'r').count();
    for &ty in &kids[..leading] {
        parts.push(text(steep, words, ty));
    }
    let rest = kinds.iter().position(|&kind| kind == b'*');
    let before_rest = rest.unwrap_or(kinds.len());
    for (index, &kind) in kinds[..before_rest].iter().enumerate() {
        if kind == b'o' {
            parts.push(format!("?{}", text(steep, words, kids[index])));
        }
    }
    if let Some(rest) = rest {
        parts.push(format!("*{}", text(steep, words, kids[rest])));
    }
    let keywords = kids[kinds.len()];
    let has_rest = steep.types.text(steep.atom(keywords)) == "1";
    let keys = steep.kids(keywords);
    let named = if has_rest {
        &keys[..keys.len() - 1]
    } else {
        keys
    };
    for optional in [false, true] {
        for &key in named {
            if (steep.kind(key) == steep.k.optional_key) != optional {
                continue;
            }
            let name = steep.types.text(steep.atom(key));
            let value = text(steep, words, steep.kids(key)[0]);
            parts.push(format!(
                "{}{name}: {value}",
                if optional { "?" } else { "" }
            ));
        }
    }
    if has_rest {
        parts.push(format!("**{}", text(steep, words, keys[keys.len() - 1])));
    }
    out.push('(');
    out.push_str(&parts.join(", "));
    out.push(')');
}

/// `String#inspect` of a UTF-8 string.
pub fn string_inspect(bytes: &[u8]) -> String {
    let mut out = String::from("\"");
    inspect_body(bytes, b'"', &mut out);
    out.push('"');
    out
}

fn inspect_body(bytes: &[u8], quote: u8, out: &mut String) {
    let mut at = 0;
    while at < bytes.len() {
        let b = bytes[at];
        let next = bytes.get(at + 1).copied();
        match b {
            b'\\' => out.push_str("\\\\"),
            b'#' if matches!(next, Some(b'{' | b'$' | b'@')) => out.push_str("\\#"),
            b'\n' => out.push_str("\\n"),
            b'\t' => out.push_str("\\t"),
            b'\r' => out.push_str("\\r"),
            0x0c => out.push_str("\\f"),
            0x0b => out.push_str("\\v"),
            0x08 => out.push_str("\\b"),
            0x07 => out.push_str("\\a"),
            0x1b => out.push_str("\\e"),
            _ if b == quote => {
                out.push('\\');
                out.push(b as char);
            }
            0x00..=0x1f | 0x7f => out.push_str(&format!("\\u{b:04X}")),
            0x20..=0x7e => out.push(b as char),
            _ => {
                let width = match b {
                    0xc2..=0xdf => 2,
                    0xe0..=0xef => 3,
                    0xf0..=0xf4 => 4,
                    _ => 0,
                };
                match bytes
                    .get(at..at + width)
                    .and_then(|chunk| std::str::from_utf8(chunk).ok())
                    .filter(|_| width > 0)
                {
                    Some(text) => {
                        out.push_str(text);
                        at += width;
                        continue;
                    }
                    None => out.push_str(&format!("\\x{b:02X}")),
                }
            }
        }
        at += 1;
    }
}

const OPERATORS: &[&str] = &[
    "+", "-", "*", "/", "%", "**", "!", "!=", "!~", "==", "===", "=~", "<", "<=", "<=>", ">", ">=",
    "<<", ">>", "&", "|", "^", "~", "+@", "-@", "[]", "[]=", "`",
];

/// `Symbol#inspect`: `:name` where the name is written bare, `:"…"`
/// otherwise.
pub fn symbol_inspect(name: &[u8]) -> String {
    if bare_symbol(name) {
        format!(":{}", String::from_utf8_lossy(name))
    } else {
        let mut out = String::from(":\"");
        inspect_body(name, b'"', &mut out);
        out.push('"');
        out
    }
}

fn ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_' || b >= 0x80
}

fn ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b >= 0x80
}

fn bare_symbol(name: &[u8]) -> bool {
    if std::str::from_utf8(name).is_err() || name.is_empty() {
        return false;
    }
    if OPERATORS.iter().any(|op| op.as_bytes() == name) {
        return true;
    }
    let identifier = |text: &[u8]| {
        !text.is_empty() && ident_start(text[0]) && text.iter().all(|&b| ident_char(b))
    };
    match name[0] {
        b'$' => {
            let rest = &name[1..];
            identifier(rest)
                || (!rest.is_empty() && rest.iter().all(u8::is_ascii_digit))
                || (rest.len() == 1 && b"~*$?!@/\\;,.=:<>\"&`'+0".contains(&rest[0]))
                || (rest.len() == 2 && rest[0] == b'-' && ident_char(rest[1]))
        }
        b'@' => {
            let rest = name.strip_prefix(b"@@").unwrap_or(&name[1..]);
            identifier(rest)
        }
        _ => {
            let stem = match name[name.len() - 1] {
                b'?' | b'!' | b'=' => &name[..name.len() - 1],
                _ => name,
            };
            identifier(stem)
        }
    }
}

/// `Regexp#inspect`: the source between slashes, each `/` not already
/// escaped escaped, then the options.
/// `Range#inspect`, which leaves out an absent bound unless both are.
fn range_inspect(atom: &str) -> String {
    let (first, last, exclusive) = range_atom(atom).unwrap_or_default();
    let dots = if exclusive { "..." } else { ".." };
    match (first, last) {
        (None, None) => format!("nil{dots}nil"),
        (first, last) => format!(
            "{}{dots}{}",
            first.unwrap_or_default(),
            last.unwrap_or_default()
        ),
    }
}

fn regexp_inspect(source: &[u8], options: u32) -> String {
    let mut bytes = vec![b'/'];
    let mut escaped = false;
    for &b in source {
        if b == b'/' && !escaped {
            bytes.push(b'\\');
        }
        escaped = b == b'\\' && !escaped;
        bytes.push(b);
    }
    bytes.push(b'/');
    let mut out = String::from_utf8_lossy(&bytes).into_owned();
    for (bit, flag) in [(4, 'm'), (1, 'i'), (2, 'x')] {
        if options & bit != 0 {
            out.push(flag);
        }
    }
    if options & 32 != 0 {
        out.push('n');
    }
    out
}

/// `Interface::MethodType#to_s`: `[T] (params) { block } -> R`.
pub fn method_type(steep: &mut Steep, method_type: &crate::iface::MethodType) -> String {
    method_text(steep, method_type, &STEEP)
}

/// `method_type` as RBS parses it.
pub fn rbs_method_type(steep: &mut Steep, method_type: &crate::iface::MethodType) -> String {
    method_text(steep, method_type, &RBS)
}

fn method_text(steep: &mut Steep, method_type: &crate::iface::MethodType, words: &Words) -> String {
    let mut out = String::new();
    if !method_type.type_params.is_empty() {
        let params: Vec<String> = method_type
            .type_params
            .iter()
            .map(|param| param_text(steep, param, words))
            .collect();
        out.push_str(&format!("[{}] ", params.join(", ")));
    }
    match &method_type.function.params {
        Some(params) => {
            let params = steep.write_params(params);
            write_params(steep, params, words, &mut out);
        }
        None => out.push_str(words.unknown),
    }
    if let Some(block) = &method_type.block {
        let block = steep.write_block(block);
        out.push(' ');
        write(steep, block, words, &mut out);
    }
    out.push_str(" -> ");
    write(steep, method_type.function.return_type, words, &mut out);
    out
}

/// `Interface::TypeParam#to_s`.
pub(crate) fn type_param(steep: &Steep, param: &crate::iface::TypeParam) -> String {
    param_text(steep, param, &STEEP)
}

fn param_text(steep: &Steep, param: &crate::iface::TypeParam, words: &Words) -> String {
    let mut out = String::new();
    if words.variance {
        if param.unchecked {
            out.push_str("unchecked ");
        }
        match param.variance.as_str() {
            "covariant" => out.push_str("out "),
            "contravariant" => out.push_str("in "),
            _ => {}
        }
    }
    out.push_str(steep.types.text(param.name));
    if let Some(bound) = param.upper_bound {
        out.push_str(&format!(" < {}", text(steep, words, bound)));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn symbols_are_bare_where_ruby_writes_them_bare() {
        for (name, text) in [
            ("foo", ":foo"),
            ("foo?", ":foo?"),
            ("Foo=", ":Foo="),
            ("@@a", ":@@a"),
            ("$1", ":$1"),
            ("[]=", ":[]="),
            ("foo?=", ":\"foo?=\""),
            ("a-b", ":\"a-b\""),
            ("9a", ":\"9a\""),
            ("", ":\"\""),
            ("ação", ":ação"),
            ("=>", ":\"=>\""),
        ] {
            assert_eq!(symbol_inspect(name.as_bytes()), text, "{name}");
        }
    }

    #[test]
    fn strings_escape_as_ruby_inspects_them() {
        assert_eq!(string_inspect(b"a\"b\\c"), r#""a\"b\\c""#);
        assert_eq!(string_inspect(b"#{x} #x"), r#""\#{x} #x""#);
        assert_eq!(string_inspect(b"\x01\x7f\x1b"), r#""\u0001\u007F\e""#);
        assert_eq!(string_inspect("ação".as_bytes()), "\"ação\"");
        assert_eq!(string_inspect(b"\xff"), r#""\xFF""#);
    }

    #[test]
    fn regexps_escape_their_slashes() {
        assert_eq!(regexp_inspect(b"a/b", 0), r"/a\/b/");
        assert_eq!(regexp_inspect(br"a\/b", 0), r"/a\/b/");
        assert_eq!(regexp_inspect(b"x", 7), "/x/mix");
        assert_eq!(regexp_inspect("ação".as_bytes(), 16), "/ação/");
    }
}
