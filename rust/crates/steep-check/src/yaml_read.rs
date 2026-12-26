//! `YAML.safe_load(text, aliases: true)`: libyaml's parser, which Psych runs
//! too, and the types Psych's `ScalarScanner` gives plain scalars.

use std::ffi::CStr;
use std::mem::MaybeUninit;
use std::slice;
use std::sync::OnceLock;

use regex::Regex;
use steep_types::collections::HashMap;
use unsafe_libyaml as unsafe_sys;

use crate::postconditions::Raw;

/// The first document of `text`, `Nil` where it has none, and `None` where
/// Psych raises: a syntax error, an unknown alias, or a value of a class
/// `safe_load` does not permit (a symbol, a date, a time). A value `Raw`
/// cannot hold (a tagged one, a collection inside itself, an integer past 64
/// bits) is `None` as well.
pub fn load(text: &[u8]) -> Option<Raw> {
    let mut events = Events::new(text);
    loop {
        match events.next()? {
            Event::DocumentStart => break,
            Event::StreamEnd => return Some(Raw::Nil),
            _ => {}
        }
    }
    let mut anchors = HashMap::default();
    let first = events.next()?;
    let root = value(first, &mut events, &mut anchors)?;
    matches!(events.next()?, Event::DocumentEnd).then_some(root)
}

#[derive(Debug, Default)]
struct Properties {
    anchor: Option<String>,
    tag: Option<String>,
}

enum Event {
    DocumentStart,
    DocumentEnd,
    StreamEnd,
    Alias(String),
    Scalar(Properties, String, bool),
    SequenceStart(Properties),
    SequenceEnd,
    MappingStart(Properties),
    MappingEnd,
    Other,
}

/// libyaml's events over `text`, which the parser reads in place.
struct Events<'t> {
    parser: Box<MaybeUninit<unsafe_sys::yaml_parser_t>>,
    _text: &'t [u8],
}

impl<'t> Events<'t> {
    fn new(text: &'t [u8]) -> Events<'t> {
        let mut parser = Box::new(MaybeUninit::uninit());
        // SAFETY: the parser is initialized before any other use, stays where
        // the box put it, and `text` outlives it.
        unsafe {
            let raw = parser.as_mut_ptr();
            assert!(
                unsafe_sys::yaml_parser_initialize(raw).ok,
                "libyaml's parser"
            );
            unsafe_sys::yaml_parser_set_encoding(raw, unsafe_sys::YAML_UTF8_ENCODING);
            unsafe_sys::yaml_parser_set_input_string(raw, text.as_ptr(), text.len() as u64);
        }
        Events {
            parser,
            _text: text,
        }
    }

    fn next(&mut self) -> Option<Event> {
        let mut event = MaybeUninit::<unsafe_sys::yaml_event_t>::uninit();
        // SAFETY: `yaml_parser_parse` fills the event it reports as parsed,
        // and what is read of it is copied before it is deleted.
        unsafe {
            let raw = event.as_mut_ptr();
            if unsafe_sys::yaml_parser_parse(self.parser.as_mut_ptr(), raw).fail {
                return None;
            }
            let read = read_event(&*raw);
            unsafe_sys::yaml_event_delete(raw);
            read
        }
    }
}

impl Drop for Events<'_> {
    fn drop(&mut self) {
        // SAFETY: `new` initialized it.
        unsafe { unsafe_sys::yaml_parser_delete(self.parser.as_mut_ptr()) }
    }
}

/// # Safety
/// `event` was filled by `yaml_parser_parse` and not deleted.
unsafe fn read_event(event: &unsafe_sys::yaml_event_t) -> Option<Event> {
    let data = &event.data;
    Some(match event.type_ {
        unsafe_sys::YAML_DOCUMENT_START_EVENT => Event::DocumentStart,
        unsafe_sys::YAML_DOCUMENT_END_EVENT => Event::DocumentEnd,
        unsafe_sys::YAML_STREAM_END_EVENT => Event::StreamEnd,
        unsafe_sys::YAML_ALIAS_EVENT => Event::Alias(text(data.alias.anchor)?),
        unsafe_sys::YAML_SCALAR_EVENT => {
            let scalar = &data.scalar;
            let bytes = slice::from_raw_parts(scalar.value, scalar.length as usize);
            Event::Scalar(
                properties(scalar.anchor, scalar.tag),
                String::from_utf8(bytes.to_vec()).ok()?,
                scalar.quoted_implicit,
            )
        }
        unsafe_sys::YAML_SEQUENCE_START_EVENT => Event::SequenceStart(properties(
            data.sequence_start.anchor,
            data.sequence_start.tag,
        )),
        unsafe_sys::YAML_SEQUENCE_END_EVENT => Event::SequenceEnd,
        unsafe_sys::YAML_MAPPING_START_EVENT => Event::MappingStart(properties(
            data.mapping_start.anchor,
            data.mapping_start.tag,
        )),
        unsafe_sys::YAML_MAPPING_END_EVENT => Event::MappingEnd,
        _ => Event::Other,
    })
}

/// # Safety
/// Each is null or a string libyaml ended with a zero byte.
unsafe fn properties(anchor: *const u8, tag: *const u8) -> Properties {
    Properties {
        anchor: text(anchor),
        tag: text(tag),
    }
}

/// # Safety
/// `pointer` is null or a string libyaml ended with a zero byte.
unsafe fn text(pointer: *const u8) -> Option<String> {
    if pointer.is_null() {
        return None;
    }
    let bytes = CStr::from_ptr(pointer.cast()).to_bytes();
    Some(String::from_utf8_lossy(bytes).into_owned())
}

fn value(event: Event, events: &mut Events<'_>, anchors: &mut HashMap<String, Raw>) -> Option<Raw> {
    let (anchor, value) = match event {
        Event::Alias(anchor) => return anchors.get(&anchor).cloned(),
        Event::Scalar(properties, text, quoted) => {
            let value = match properties.tag.as_deref() {
                None if quoted => Raw::Str(text),
                None => scalar(&text)?,
                Some("tag:yaml.org,2002:str" | "!str") => Raw::Str(text),
                Some(_) => return None,
            };
            (properties.anchor, value)
        }
        Event::SequenceStart(properties) if properties.tag.is_none() => {
            forget(properties.anchor.as_deref(), anchors);
            let mut items = Vec::new();
            loop {
                match events.next()? {
                    Event::SequenceEnd => break,
                    event => items.push(value(event, events, anchors)?),
                }
            }
            (properties.anchor, Raw::Array(items))
        }
        Event::MappingStart(properties) if properties.tag.is_none() => {
            forget(properties.anchor.as_deref(), anchors);
            let mut pairs = Vec::new();
            loop {
                let key = match events.next()? {
                    Event::MappingEnd => break,
                    event => event,
                };
                let tagged =
                    matches!(&key, Event::Scalar(properties, ..) if properties.tag.is_some());
                let key = value(key, events, anchors)?;
                let next = events.next()?;
                let written = value(next, events, anchors)?;
                if !tagged && key.str() == Some("<<") && merge(&mut pairs, &written) {
                    continue;
                }
                store(&mut pairs, key, written);
            }
            (properties.anchor, Raw::Hash(pairs))
        }
        _ => return None,
    };
    if let Some(anchor) = anchor {
        anchors.insert(anchor, value.clone());
    }
    Some(value)
}

/// An anchor names the collection being read from its start on, so an alias
/// to it inside itself is not one to what the anchor named before.
fn forget(anchor: Option<&str>, anchors: &mut HashMap<String, Raw>) {
    if let Some(anchor) = anchor {
        anchors.remove(anchor);
    }
}

/// `hash[key] = value`: a key already there keeps its place.
fn store(pairs: &mut Vec<(Raw, Raw)>, key: Raw, value: Raw) {
    match pairs.iter_mut().find(|(existing, _)| *existing == key) {
        Some(pair) => pair.1 = value,
        None => pairs.push((key, value)),
    }
}

/// `<<: value`, `false` where `value` is not a hash or an array of them.
fn merge(pairs: &mut Vec<(Raw, Raw)>, value: &Raw) -> bool {
    let sources: Vec<&Raw> = match value {
        Raw::Hash(_) => vec![value],
        Raw::Array(items) if items.iter().all(|item| matches!(item, Raw::Hash(_))) => {
            items.iter().rev().collect()
        }
        _ => return false,
    };
    let mut merged = Vec::new();
    for (key, value) in sources.into_iter().flat_map(Raw::pairs) {
        store(&mut merged, key.clone(), value.clone());
    }
    for (key, value) in merged {
        store(pairs, key, value);
    }
    true
}

/// `ScalarScanner`'s patterns, in the order it tries them.
struct Patterns {
    string: Regex,
    time: Regex,
    date: Regex,
    base60: Regex,
    base60_float: Regex,
    float: Regex,
    integer: Regex,
}

fn patterns() -> &'static Patterns {
    static PATTERNS: OnceLock<Patterns> = OnceLock::new();
    PATTERNS.get_or_init(|| {
        let regex = |text: &str| Regex::new(text).expect("a scalar's pattern");
        Patterns {
            string: regex(r"^[^0-9.:-]?[\p{Alphabetic}_\t\n\v\f\r !@#$%^&*(){}<>|/\\~;=]"),
            time: regex(
                r"^-?[0-9]{4}-[0-9]{1,2}-[0-9]{1,2}(?:[Tt]|[\t\v\f\r ]+)[0-9]{1,2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]*)?(?:[\t\v\f\r ]*(?:Z|[-+][0-9]{1,2}:?(?:[0-9]{2})?))?$",
            ),
            date: regex(
                r"^[0-9]{4}-(?:1[012]|0[0-9]|[0-9])-(?:[12][0-9]|3[01]|0[0-9]|[0-9])$",
            ),
            base60: regex(r"^[-+]?[0-9][0-9_]*(:[0-5]?[0-9]){1,2}$"),
            base60_float: regex(r"^[-+]?[0-9][0-9_]*(:[0-5]?[0-9]){1,2}\.[0-9_]*$"),
            float: regex(r"^[-+]?(?:[0-9][0-9_,]*)?\.[0-9]*(?:[eE][-+][0-9]+)?$"),
            integer: regex(
                r"^[-+]?(?:0b[_,]*[01][01_,]*|0[_,]*[0-7][0-7_,]*|(?:0|[1-9](?:[0-9]|,[0-9]|_[0-9])*)|0x[_,]*[0-9a-fA-F][0-9a-fA-F_,]*)$",
            ),
        }
    })
}

/// `ScalarScanner#tokenize`.
fn scalar(text: &str) -> Option<Raw> {
    let patterns = patterns();
    let string = || Some(Raw::Str(text.to_string()));
    if text.is_empty() {
        return Some(Raw::Nil);
    }
    if patterns.string.is_match(text) || text.contains('\n') {
        return Some(match text.to_ascii_lowercase().as_str() {
            "~" | "null" => Raw::Nil,
            "yes" | "true" | "on" => Raw::Bool(true),
            "no" | "false" | "off" => Raw::Bool(false),
            _ => return string(),
        });
    }
    if patterns.time.is_match(text) || patterns.date.is_match(text) {
        return None;
    }
    match text.to_ascii_lowercase().as_str() {
        ".inf" | "+.inf" => return Some(Raw::Other("Infinity".to_string())),
        "-.inf" => return Some(Raw::Other("-Infinity".to_string())),
        ".nan" => return Some(Raw::Other("NaN".to_string())),
        _ => {}
    }
    if text.starts_with(':') && text.len() > 1 {
        return None;
    }
    if patterns.base60.is_match(text) {
        return base60(text, |digits| digits.replace('_', "").parse::<i64>().ok()).map(Raw::Int);
    }
    if patterns.base60_float.is_match(text) {
        let sum = base60(text, |digits| digits.replace('_', "").parse::<f64>().ok())?;
        return Some(Raw::Other(float_text(sum)));
    }
    if patterns.float.is_match(text) {
        if matches!(text, "." | "+." | "-.") {
            return string();
        }
        let number: f64 = text.replace([',', '_'], "").parse().ok()?;
        return Some(Raw::Other(float_text(number)));
    }
    if patterns.integer.is_match(text) {
        return integer(&text.replace([',', '_'], "")).map(Raw::Int);
    }
    string()
}

/// Psych weighs the parts 3600, 60 and 1 from the left, however many there are.
fn base60<N>(text: &str, parse: impl Fn(&str) -> Option<N>) -> Option<N>
where
    N: std::iter::Sum + std::ops::Mul<Output = N> + From<u16>,
{
    text.split(':')
        .zip([3600u16, 60, 1])
        .map(|(digits, weight)| Some(parse(digits)? * N::from(weight)))
        .sum()
}

/// `Integer(text)`.
fn integer(text: &str) -> Option<i64> {
    let (sign, digits) = match text.split_at(usize::from(text.starts_with(['-', '+']))) {
        ("-", digits) => ("-", digits),
        (_, digits) => ("", digits),
    };
    let (radix, digits) = if let Some(digits) = digits.strip_prefix("0b") {
        (2, digits)
    } else if let Some(digits) = digits.strip_prefix("0x") {
        (16, digits)
    } else if digits.len() > 1 && digits.starts_with('0') {
        (8, &digits[1..])
    } else {
        (10, digits)
    };
    i64::from_str_radix(&format!("{sign}{digits}"), radix).ok()
}

/// `Float#to_s`.
fn float_text(number: f64) -> String {
    if number.is_infinite() {
        return if number > 0.0 {
            "Infinity"
        } else {
            "-Infinity"
        }
        .to_string();
    }
    if number == 0.0 || (1e-4..1e16).contains(&number.abs()) {
        return format!("{number:?}");
    }
    let text = format!("{number:e}");
    let (mantissa, exponent) = text.split_once('e').unwrap_or((&text, "0"));
    let point = if mantissa.contains('.') { "" } else { ".0" };
    let exponent: i32 = exponent.parse().unwrap_or(0);
    format!("{mantissa}{point}e{exponent:+03}")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `Raw` as `inspect` writes the value Psych answers.
    fn inspect(raw: &Raw) -> String {
        match raw {
            Raw::Str(text) => format!("{text:?}"),
            Raw::Int(number) => number.to_string(),
            Raw::Bool(value) => value.to_string(),
            Raw::Nil => "nil".to_string(),
            Raw::Other(text) => text.clone(),
            Raw::Array(items) => {
                let items: Vec<String> = items.iter().map(inspect).collect();
                format!("[{}]", items.join(", "))
            }
            Raw::Hash(pairs) => {
                let pairs: Vec<String> = pairs
                    .iter()
                    .map(|(k, v)| format!("{} => {}", inspect(k), inspect(v)))
                    .collect();
                format!("{{{}}}", pairs.join(", "))
            }
        }
    }

    /// Each document and what `scripts/yaml_read_cases.rb` has Psych answer.
    const CASES: &str = include_str!("yaml_read_cases.txt");

    #[test]
    fn reads_what_psych_reads() {
        let mut count = 0;
        for case in CASES.split_terminator("\n====\n") {
            let (document, expected) = case.rsplit_once("\n----\n").expect("a case");
            let actual = load(document.as_bytes()).map_or("refused".to_string(), |v| inspect(&v));
            assert_eq!(actual, expected, "{document}");
            count += 1;
        }
        assert!(count > 100, "{count} cases");
    }

    #[test]
    fn refuses_what_raw_cannot_hold() {
        for document in [
            "a: &x [*x]",
            "9223372036854775808",
            "!ruby/object:Object {}",
            "!!set {a: }",
        ] {
            assert_eq!(load(document.as_bytes()), None, "{document}");
        }
    }
}
