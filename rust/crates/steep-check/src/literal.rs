//! The fork's literal intrinsics (`LiteralIntrinsics`): a call on literal
//! operands answered by running the Ruby core method on their values. The
//! running is a `Folder`'s, which calls Ruby itself; this side decides whether
//! the call folds and turns types into values and back.

use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::literal_method_registry::LiteralMethodRegistry;
use crate::literal_preflight;
use crate::types::Steep;

/// A literal operand's value, as Ruby holds it.
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    /// An integer, in decimal.
    Int(String),
    Str(Vec<u8>),
    Sym(Vec<u8>),
    Bool(bool),
    Nil,
    Array(Vec<Value>),
    /// A module a method is called on (`Regexp.escape`).
    Module(String),
    /// A pattern: its source and `Regexp#options`.
    Regexp(Vec<u8>, u32),
    /// A `Set`, its members in the order Ruby sorts their types.
    Set(Vec<Value>),
    /// A range of integers: its bounds, in decimal, and whether it excludes
    /// the last.
    Range(Option<String>, Option<String>, bool),
    /// `Held`: an element the fold has no value for, `self` or an object
    /// whose ivars it follows, carried through as its type.
    Held(TypeId),
}

/// Runs Ruby's own core methods on literal values.
pub trait Folder {
    /// What the core method `key` answers, `None` where it raises or its
    /// operands or its answer are over the budgets of
    /// `LiteralIntrinsics.fold_values`. `receiver` is `None` for a method
    /// that answers the same whatever it is called on.
    fn fold(&mut self, key: &str, receiver: Option<&Value>, arguments: &[Value]) -> Option<Value>;

    /// `Regexp.new(source, flags).options`, `None` where Ruby rejects the
    /// pattern. Without Ruby, every pattern is taken as valid, and one
    /// with a byte outside ASCII as fixed to its encoding.
    fn regexp_options(&mut self, source: &[u8], flags: u32) -> Option<u32> {
        Some(flags | if source.is_ascii() { 0 } else { FIXED_ENCODING })
    }

    /// `string.scan(pattern)`, each match as `[pre_match, post_match,
    /// *match.to_a]`, or `None` where Ruby gives up: a pattern that times
    /// out, more matches than `MAX_COLLECTION_SIZE`, or no Ruby to run.
    fn scan_matches(&mut self, _string: &Value, _pattern: &Value) -> Option<Vec<Value>> {
        None
    }
}

/// `Regexp::FIXEDENCODING`.
const FIXED_ENCODING: u32 = 16;

/// A folder that never folds, for a run with no Ruby to call.
pub struct NoFolding;

impl Folder for NoFolding {
    fn fold(
        &mut self,
        _key: &str,
        _receiver: Option<&Value>,
        _arguments: &[Value],
    ) -> Option<Value> {
        None
    }
}

const MODULE_RECEIVERS: &[&str] = &["::Regexp"];

/// `StringMutation::ENTRIES`: the methods known to leave a `String` as it is.
pub const STRING_MUTATION_ENTRIES: &[&str] = &[
    "::String#-@",
    "::String#[]",
    "::String#*",
    "::String#%",
    "::String#+",
    "::String#+@",
    "::String#<=>",
    "::String#==",
    "::String#===",
    "::String#=~",
    "::String#ascii_only?",
    "::String#b",
    "::String#byteindex",
    "::String#byterindex",
    "::String#bytes",
    "::String#bytesize",
    "::String#byteslice",
    "::String#capitalize",
    "::String#casecmp",
    "::String#casecmp?",
    "::String#center",
    "::String#chars",
    "::String#chomp",
    "::String#chop",
    "::String#chr",
    "::String#codepoints",
    "::String#count",
    "::String#crypt",
    "::String#dedup",
    "::String#delete",
    "::String#delete_prefix",
    "::String#delete_suffix",
    "::String#downcase",
    "::String#dump",
    "::String#each_byte",
    "::String#each_char",
    "::String#each_codepoint",
    "::String#each_grapheme_cluster",
    "::String#each_line",
    "::String#empty?",
    "::String#encode",
    "::String#encoding",
    "::String#end_with?",
    "::String#eql?",
    "::String#freeze",
    "::String#getbyte",
    "::String#grapheme_clusters",
    "::String#gsub",
    "::String#hash",
    "::String#hex",
    "::String#include?",
    "::String#index",
    "::String#inspect",
    "::String#intern",
    "::String#length",
    "::String#lines",
    "::String#ljust",
    "::String#lstrip",
    "::String#match",
    "::String#match?",
    "::String#next",
    "::String#oct",
    "::String#ord",
    "::String#partition",
    "::String#reverse",
    "::String#rindex",
    "::String#rjust",
    "::String#rpartition",
    "::String#rstrip",
    "::String#scan",
    "::String#scrub",
    "::String#size",
    "::String#slice",
    "::String#split",
    "::String#squeeze",
    "::String#start_with?",
    "::String#strip",
    "::String#sub",
    "::String#succ",
    "::String#sum",
    "::String#swapcase",
    "::String#to_c",
    "::String#to_f",
    "::String#to_i",
    "::String#to_r",
    "::String#to_s",
    "::String#to_str",
    "::String#to_sym",
    "::String#tr",
    "::String#tr_s",
    "::String#undump",
    "::String#unicode_normalize",
    "::String#unicode_normalized?",
    "::String#unpack",
    "::String#unpack1",
    "::String#upcase",
    "::String#upto",
    "::String#valid_encoding?",
    "::Comparable#<",
    "::Comparable#<=",
    "::Comparable#>",
    "::Comparable#>=",
    "::Comparable#between?",
    "::Comparable#clamp",
    "::Kernel#!~",
    "::Kernel#class",
    "::Kernel#clone",
    "::Kernel#dup",
    "::Kernel#frozen?",
    "::Kernel#instance_of?",
    "::Kernel#is_a?",
    "::Kernel#itself",
    "::Kernel#kind_of?",
    "::Kernel#nil?",
    "::Kernel#object_id",
    "::Kernel#respond_to?",
    "::BasicObject#!",
    "::BasicObject#!=",
    "::BasicObject#equal?",
    "::BasicObject#__id__",
];

pub fn unescape(text: &str) -> Vec<u8> {
    let mut out = Vec::new();
    let mut bytes = text.bytes();
    while let Some(b) = bytes.next() {
        if b != b'\\' {
            out.push(b);
            continue;
        }
        out.push(match bytes.next() {
            Some(b'n') => b'\n',
            Some(b't') => b'\t',
            Some(b's') => b' ',
            Some(b'c') => b',',
            Some(b'q') => b'?',
            Some(other) => other,
            None => b'\\',
        });
    }
    out
}

pub fn escape(bytes: &[u8]) -> String {
    let mut out = Vec::new();
    for &b in bytes {
        match b {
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
    String::from_utf8_lossy(&out).into_owned()
}

/// `operand?`: a type whose value a fold can take.
fn operand(steep: &Steep, ty: TypeId) -> bool {
    let k = &steep.k;
    let kind = steep.kind(ty);
    if kind == k.literal || kind == k.nil || kind == k.regexp_literal || kind == k.range_literal {
        return true;
    }
    if kind == k.singleton {
        return MODULE_RECEIVERS.contains(&steep.types.text(steep.atom(ty)));
    }
    if kind == k.tuple {
        return steep
            .kids(ty)
            .iter()
            .all(|&t| operand(steep, t) || held(steep, t));
    }
    kind == k.finite_set && steep.kids(ty).iter().all(|&t| operand(steep, t))
}

/// `held?`.
pub(crate) fn held(steep: &Steep, ty: TypeId) -> bool {
    let kind = steep.kind(ty);
    kind == steep.k.self_type || kind == steep.k.object_state
}

/// `operand_value`.
pub(crate) fn operand_value(steep: &Steep, ty: TypeId) -> Option<Value> {
    if held(steep, ty) {
        return Some(Value::Held(ty));
    }
    let k = &steep.k;
    let kind = steep.kind(ty);
    let atom = steep.types.text(steep.atom(ty));
    if kind == k.nil {
        return Some(Value::Nil);
    }
    if kind == k.singleton {
        return Some(Value::Module(atom.to_string()));
    }
    if kind == k.tuple {
        return steep
            .kids(ty)
            .iter()
            .map(|&t| operand_value(steep, t))
            .collect::<Option<Vec<_>>>()
            .map(Value::Array);
    }
    if kind == k.finite_set {
        return steep
            .kids(ty)
            .iter()
            .map(|&t| operand_value(steep, t))
            .collect::<Option<Vec<_>>>()
            .map(Value::Set);
    }
    if kind == k.regexp_literal {
        let (options, source) = regexp_atom(atom)?;
        return Some(Value::Regexp(source, options));
    }
    if kind == k.range_literal {
        let (first, last, exclusive) = range_atom(atom)?;
        return Some(Value::Range(first, last, exclusive));
    }
    if kind != k.literal {
        return None;
    }
    let (tag, rest) = atom.split_once(':')?;
    Some(match tag {
        "i" => Value::Int(rest.to_string()),
        "s" => Value::Str(unescape(rest)),
        "y" => Value::Sym(unescape(rest)),
        "b" => Value::Bool(rest == "true"),
        _ => return None,
    })
}

/// `folded_type`.
pub fn folded_type(steep: &mut Steep, value: &Value) -> Option<TypeId> {
    let k = steep.k;
    Some(match value {
        Value::Nil => steep.base(k.nil),
        Value::Int(text) => steep.intern(k.literal, &format!("i:{text}"), &[]),
        Value::Str(bytes) => steep.intern(k.literal, &format!("s:{}", escape(bytes)), &[]),
        Value::Sym(bytes) => steep.intern(k.literal, &format!("y:{}", escape(bytes)), &[]),
        Value::Bool(b) => steep.intern(k.literal, &format!("b:{b}"), &[]),
        Value::Array(values) => {
            let types = values
                .iter()
                .map(|v| folded_type(steep, v))
                .collect::<Option<Vec<_>>>()?;
            steep.intern(k.tuple, "", &types)
        }
        Value::Held(ty) => *ty,
        Value::Module(_) | Value::Range(..) => return None,
        Value::Regexp(source, options) => regexp_literal(steep, source, *options),
        Value::Set(values) => {
            let mut types: Vec<TypeId> = Vec::new();
            for value in values {
                let ty = folded_type(steep, value)?;
                if !types.contains(&ty) {
                    types.push(ty);
                }
            }
            steep.intern(k.finite_set, "", &types)
        }
    })
}

/// A `RegexpLiteral` for `source` read with `options`.
pub fn regexp_literal(steep: &mut Steep, source: &[u8], options: u32) -> TypeId {
    let k = steep.k.regexp_literal;
    steep.intern(k, &format!("{options}:{}", escape(source)), &[])
}

/// A `RangeLiteral` from `first` to `last`.
pub fn range_literal(
    steep: &mut Steep,
    first: Option<&str>,
    last: Option<&str>,
    exclusive: bool,
) -> TypeId {
    let k = steep.k.range_literal;
    let atom = format!(
        "{}|{}|{}",
        first.unwrap_or(""),
        last.unwrap_or(""),
        u8::from(exclusive)
    );
    steep.intern(k, &atom, &[])
}

/// A `RangeLiteral`'s bounds and whether it excludes the last.
pub fn range_atom(atom: &str) -> Option<(Option<String>, Option<String>, bool)> {
    let mut parts = atom.split('|');
    let bound = |text: &str| (!text.is_empty()).then(|| text.to_string());
    let first = bound(parts.next()?);
    let last = bound(parts.next()?);
    Some((first, last, parts.next()? == "1"))
}

/// A `RegexpLiteral`'s options and source.
pub fn regexp_atom(atom: &str) -> Option<(u32, Vec<u8>)> {
    let (options, source) = atom.split_once(':')?;
    Some((options.parse().ok()?, unescape(source)))
}

/// `alternatives`: a union's members, and a tuple of unions as the tuples
/// it may be.
fn alternatives(steep: &mut Steep, ty: TypeId) -> Vec<TypeId> {
    let k = steep.k;
    let kind = steep.kind(ty);
    if kind == k.union {
        let kids = steep.kids(ty).to_vec();
        return kids
            .into_iter()
            .flat_map(|t| alternatives(steep, t))
            .collect();
    }
    if kind == k.tuple {
        let kids = steep.kids(ty).to_vec();
        if kids.is_empty() {
            return vec![ty];
        }
        let choices: Vec<Vec<TypeId>> = kids.iter().map(|&t| alternatives(steep, t)).collect();
        let mut product: Vec<Vec<TypeId>> = vec![Vec::new()];
        for choice in &choices {
            product = product
                .iter()
                .flat_map(|prefix| {
                    choice.iter().map(move |&c| {
                        let mut next = prefix.clone();
                        next.push(c);
                        next
                    })
                })
                .collect();
        }
        return product
            .into_iter()
            .map(|types| steep.intern(k.tuple, "", &types))
            .collect();
    }
    vec![ty]
}

/// `LiteralIntrinsics.fold`: the call's one method key folded over every
/// alternative of its operands, or `None` where any of them declines.
pub fn fold(
    steep: &mut Steep,
    folder: &mut dyn Folder,
    registry: &LiteralMethodRegistry,
    key: &str,
    receiver_type: TypeId,
    argument_types: &[TypeId],
) -> Option<TypeId> {
    let receivers = alternatives(steep, receiver_type);
    let arguments: Vec<Vec<TypeId>> = argument_types
        .iter()
        .map(|&t| alternatives(steep, t))
        .collect();
    let mut combinations: Vec<Vec<TypeId>> = receivers.iter().map(|&r| vec![r]).collect();
    for choice in &arguments {
        combinations = combinations
            .iter()
            .flat_map(|prefix| {
                choice.iter().map(move |&c| {
                    let mut next = prefix.clone();
                    next.push(c);
                    next
                })
            })
            .collect();
    }
    let mut results = Vec::new();
    for combination in combinations {
        let (receiver, values) = combination.split_first()?;
        results.push(fold_key(steep, folder, registry, key, *receiver, values)?);
    }
    Some(steep.union(&results))
}

/// `fold_key` and the checks of `fold_values`: operands to values, the method
/// run in Ruby, the value back to a type.
pub(crate) fn fold_key(
    steep: &mut Steep,
    folder: &mut dyn Folder,
    registry: &LiteralMethodRegistry,
    key: &str,
    receiver: TypeId,
    arguments: &[TypeId],
) -> Option<TypeId> {
    let entry = registry.literal_entry(key)?;
    if !entry.takes(arguments.len()) || !arguments.iter().all(|&t| operand(steep, t)) {
        return None;
    }
    let receiver = if entry.module_function {
        None
    } else if operand(steep, receiver) {
        Some(operand_value(steep, receiver)?)
    } else {
        return None;
    };
    let arguments: Vec<Value> = arguments
        .iter()
        .map(|&t| operand_value(steep, t))
        .collect::<Option<_>>()?;
    if !literal_preflight::passes(key, receiver.as_ref().unwrap_or(&Value::Nil), &arguments)? {
        return None;
    }
    let value = folder.fold(key, receiver.as_ref(), &arguments)?;
    folded_type(steep, &value)
}

/// The value a literal node writes, for `literal_operand_type`: `int`,
/// `str`, `sym`, `true`, `false`, and `-1` / `+1`.
pub fn written_literal(node: &Tree) -> Option<String> {
    let child = node.children.first();
    match (node.kind, child) {
        ("int", Some(Child::Int(text))) => Some(format!("i:{text}")),
        ("str", Some(Child::Str(text))) => Some(format!("s:{}", escape(text))),
        ("sym", Some(Child::Sym(text))) => Some(format!("y:{}", escape(text))),
        ("true", _) => Some("b:true".to_string()),
        ("false", _) => Some("b:false".to_string()),
        ("send", _) => {
            let receiver = node.node(0)?;
            let method = match node.children.get(1) {
                Some(Child::Sym(name)) => name.as_slice(),
                _ => return None,
            };
            if node.children.len() != 2
                || receiver.kind != "int"
                || !(method == b"+@" || method == b"-@")
            {
                return None;
            }
            let Some(Child::Int(text)) = receiver.children.first() else {
                return None;
            };
            Some(if method == b"-@" {
                match text.strip_prefix('-') {
                    Some(positive) => format!("i:{positive}"),
                    None => format!("i:-{text}"),
                }
            } else {
                format!("i:{text}")
            })
        }
        _ => None,
    }
}
