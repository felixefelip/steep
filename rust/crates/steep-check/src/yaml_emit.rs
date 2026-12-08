//! `YAML.dump` of plain data: Psych's choice of a string's style, and
//! libyaml's block emitter (two-space indent, sequences indentless inside a
//! mapping, scalars wrapped at spaces past column 80).

use std::sync::LazyLock;

use regex::Regex;

pub enum Value {
    Str(String),
    Int(i64),
    Bool(bool),
    Nil,
    Map(Vec<(Value, Value)>),
    Seq(Vec<Value>),
}

impl From<&str> for Value {
    fn from(text: &str) -> Value {
        Value::Str(text.to_string())
    }
}

impl From<String> for Value {
    fn from(text: String) -> Value {
        Value::Str(text)
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Style {
    Plain,
    Single,
    Double,
    Literal,
}

const BEST_WIDTH: usize = 80;
const BEST_INDENT: i64 = 2;

pub fn dump(value: &Value) -> String {
    let mut emitter = Emitter {
        out: String::new(),
        column: 0,
        whitespace: true,
        indention: true,
        indent: -1,
    };
    emitter.out.push_str("---");
    emitter.column = 3;
    emitter.whitespace = false;
    emitter.indention = false;
    emitter.node(value, false, false);
    emitter.write_indent();
    emitter.out
}

struct Emitter {
    out: String,
    column: usize,
    whitespace: bool,
    indention: bool,
    indent: i64,
}

impl Emitter {
    fn put(&mut self, c: char) {
        self.out.push(c);
        self.column += 1;
    }

    fn put_break(&mut self) {
        self.out.push('\n');
        self.column = 0;
    }

    fn write_indent(&mut self) {
        let indent = self.indent.max(0) as usize;
        if !self.indention || self.column > indent || (self.column == indent && !self.whitespace) {
            self.put_break();
        }
        while self.column < indent {
            self.put(' ');
        }
        self.whitespace = true;
        self.indention = true;
    }

    fn write_indicator(
        &mut self,
        text: &str,
        need_whitespace: bool,
        is_whitespace: bool,
        is_indention: bool,
    ) {
        if need_whitespace && !self.whitespace {
            self.put(' ');
        }
        for c in text.chars() {
            self.put(c);
        }
        self.whitespace = is_whitespace;
        self.indention = self.indention && is_indention;
    }

    fn increase_indent(&mut self, flow: bool, indentless: bool) {
        if self.indent < 0 {
            self.indent = if flow { BEST_INDENT } else { 0 };
        } else if !indentless {
            self.indent += BEST_INDENT;
        }
    }

    /// `mapping_context`: the node is a mapping's value; `simple_key`: it is
    /// a mapping's key.
    fn node(&mut self, value: &Value, mapping_context: bool, simple_key: bool) {
        match value {
            Value::Str(text) if text == "<<" => {
                self.write_indicator("!!str", true, false, false);
                self.scalar(text, Style::Single, simple_key);
            }
            Value::Str(text) => self.scalar(text, psych_style(text), simple_key),
            Value::Int(i) => self.scalar(&i.to_string(), Style::Plain, simple_key),
            Value::Bool(b) => self.scalar(&b.to_string(), Style::Plain, simple_key),
            Value::Nil => self.scalar("", Style::Plain, simple_key),
            Value::Map(pairs) if pairs.is_empty() => self.write_indicator("{}", true, false, false),
            Value::Seq(items) if items.is_empty() => self.write_indicator("[]", true, false, false),
            Value::Map(pairs) => {
                let saved = self.indent;
                self.increase_indent(false, false);
                for (key, value) in pairs {
                    self.write_indent();
                    if simple(key) {
                        self.node(key, false, true);
                        self.write_indicator(":", false, false, false);
                    } else {
                        self.write_indicator("?", true, false, true);
                        self.node(key, false, false);
                        self.write_indent();
                        self.write_indicator(":", true, false, true);
                    }
                    self.node(value, true, false);
                }
                self.indent = saved;
            }
            Value::Seq(items) => {
                let saved = self.indent;
                let indentless = mapping_context && !self.indention;
                self.increase_indent(false, indentless);
                for item in items {
                    self.write_indent();
                    self.write_indicator("-", true, false, true);
                    self.node(item, false, false);
                }
                self.indent = saved;
            }
        }
    }

    fn scalar(&mut self, text: &str, requested: Style, simple_key: bool) {
        let analysis = analyze(text);
        let mut style = requested;
        if simple_key && analysis.multiline {
            style = Style::Double;
        }
        if style == Style::Plain
            && (!analysis.block_plain_allowed || (text.is_empty() && simple_key))
        {
            style = Style::Single;
        }
        if style == Style::Single && !analysis.single_quoted_allowed {
            style = Style::Double;
        }
        if style == Style::Literal && (!analysis.block_allowed || simple_key) {
            style = Style::Double;
        }
        let saved = self.indent;
        self.increase_indent(true, false);
        let allow_breaks = !simple_key;
        match style {
            Style::Plain => self.write_plain(text, allow_breaks),
            Style::Single => self.write_single(text, allow_breaks),
            Style::Double => self.write_double(text, allow_breaks),
            Style::Literal => self.write_literal(text),
        }
        self.indent = saved;
    }

    fn write_plain(&mut self, text: &str, allow_breaks: bool) {
        if !self.whitespace && !text.is_empty() {
            self.put(' ');
        }
        let chars: Vec<char> = text.chars().collect();
        let mut spaces = false;
        for (i, &c) in chars.iter().enumerate() {
            if c == ' ' {
                if allow_breaks
                    && !spaces
                    && self.column > BEST_WIDTH
                    && chars.get(i + 1) != Some(&' ')
                {
                    self.write_indent();
                } else {
                    self.put(c);
                }
                spaces = true;
            } else {
                self.put(c);
                self.indention = false;
                spaces = false;
            }
        }
        self.whitespace = false;
        self.indention = false;
    }

    fn write_literal(&mut self, text: &str) {
        self.write_indicator("|", true, false, false);
        if text.starts_with(' ') || text.starts_with(is_break) {
            self.write_indicator(&BEST_INDENT.to_string(), false, false, false);
        }
        let mut last_two = text.chars().rev();
        let chomp = match (last_two.next(), last_two.next()) {
            (Some(last), _) if !is_break(last) => Some("-"),
            (None, _) => Some("-"),
            (Some(_), None) => Some("+"),
            (Some(_), Some(before)) if is_break(before) => Some("+"),
            _ => None,
        };
        if let Some(chomp) = chomp {
            self.write_indicator(chomp, false, false, false);
        }
        self.put_break();
        self.indention = true;
        self.whitespace = true;
        let mut breaks = true;
        for c in text.chars() {
            if is_break(c) {
                self.put_break();
                self.indention = true;
                breaks = true;
            } else {
                if breaks {
                    self.write_indent();
                }
                self.put(c);
                self.indention = false;
                breaks = false;
            }
        }
    }

    fn write_single(&mut self, text: &str, allow_breaks: bool) {
        self.write_indicator("'", true, false, false);
        let chars: Vec<char> = text.chars().collect();
        let mut spaces = false;
        for (i, &c) in chars.iter().enumerate() {
            if c == ' ' {
                if allow_breaks
                    && !spaces
                    && self.column > BEST_WIDTH
                    && i != 0
                    && i != chars.len() - 1
                    && chars.get(i + 1) != Some(&' ')
                {
                    self.write_indent();
                } else {
                    self.put(c);
                }
                spaces = true;
            } else {
                if c == '\'' {
                    self.put('\'');
                }
                self.put(c);
                self.indention = false;
                spaces = false;
            }
        }
        self.write_indicator("'", false, false, false);
    }

    fn write_double(&mut self, text: &str, allow_breaks: bool) {
        self.write_indicator("\"", true, false, false);
        let chars: Vec<char> = text.chars().collect();
        let mut spaces = false;
        for (i, &c) in chars.iter().enumerate() {
            if !printable(c) || c == '\u{feff}' || is_break(c) || c == '"' || c == '\\' {
                self.put('\\');
                match c {
                    '\0' => self.put('0'),
                    '\u{7}' => self.put('a'),
                    '\u{8}' => self.put('b'),
                    '\t' => self.put('t'),
                    '\n' => self.put('n'),
                    '\u{b}' => self.put('v'),
                    '\u{c}' => self.put('f'),
                    '\r' => self.put('r'),
                    '\u{1b}' => self.put('e'),
                    '"' => self.put('"'),
                    '\\' => self.put('\\'),
                    '\u{85}' => self.put('N'),
                    '\u{a0}' => self.put('_'),
                    '\u{2028}' => self.put('L'),
                    '\u{2029}' => self.put('P'),
                    _ => {
                        let code = c as u32;
                        let hex = if code <= 0xff {
                            format!("x{code:02X}")
                        } else if code <= 0xffff {
                            format!("u{code:04X}")
                        } else {
                            format!("U{code:08X}")
                        };
                        for h in hex.chars() {
                            self.put(h);
                        }
                    }
                }
                spaces = false;
            } else if c == ' ' {
                if allow_breaks
                    && !spaces
                    && self.column > BEST_WIDTH
                    && i != 0
                    && i != chars.len() - 1
                {
                    self.write_indent();
                    if chars.get(i + 1) == Some(&' ') {
                        self.put('\\');
                    }
                } else {
                    self.put(c);
                }
                spaces = true;
            } else {
                self.put(c);
                spaces = false;
            }
        }
        self.write_indicator("\"", false, false, false);
    }
}

/// libyaml's `yaml_emitter_check_simple_key`, for a scalar key.
fn simple(key: &Value) -> bool {
    let (length, text) = match key {
        Value::Str(text) if text == "<<" => (text.len() + "!!str".len(), text),
        Value::Str(text) => (text.len(), text),
        Value::Int(_) | Value::Bool(_) | Value::Nil => return true,
        Value::Map(_) | Value::Seq(_) => return false,
    };
    length <= 128 && !text.chars().any(is_break)
}

/// libyaml's `IS_PRINTABLE`.
fn printable(c: char) -> bool {
    let code = c as u32;
    code == 0x0a
        || (0x20..=0x7e).contains(&code)
        || (0xa0..=0xd7ff).contains(&code)
        || ((0xe000..=0xfffd).contains(&code) && code != 0xfeff)
}

fn is_break(c: char) -> bool {
    matches!(c, '\r' | '\n' | '\u{85}' | '\u{2028}' | '\u{2029}')
}

fn blankz(c: Option<char>) -> bool {
    match c {
        None => true,
        Some(c) => c == ' ' || c == '\t' || is_break(c) || c == '\0',
    }
}

struct Analysis {
    multiline: bool,
    block_allowed: bool,
    block_plain_allowed: bool,
    single_quoted_allowed: bool,
}

/// libyaml's `yaml_emitter_analyze_scalar`, for a block context.
fn analyze(text: &str) -> Analysis {
    if text.is_empty() {
        return Analysis {
            multiline: false,
            block_allowed: true,
            block_plain_allowed: true,
            single_quoted_allowed: true,
        };
    }
    let chars: Vec<char> = text.chars().collect();
    let mut block_indicators = text.starts_with("---") || text.starts_with("...");
    let (mut leading_space, mut leading_break, mut trailing_space, mut trailing_break) =
        (false, false, false, false);
    let (mut break_space, mut space_break, mut previous_space, mut previous_break) =
        (false, false, false, false);
    let (mut special, mut line_breaks) = (false, false);
    let mut preceded_by_whitespace = true;
    let mut followed_by_whitespace = blankz(chars.get(1).copied());
    for (i, &c) in chars.iter().enumerate() {
        if i == 0 {
            if "#,[]{}&*!|>'\"%@`".contains(c) {
                block_indicators = true;
            }
            if (c == '?' || c == ':') && followed_by_whitespace {
                block_indicators = true;
            }
            if c == '-' && followed_by_whitespace {
                block_indicators = true;
            }
        } else {
            if c == ':' && followed_by_whitespace {
                block_indicators = true;
            }
            if c == '#' && preceded_by_whitespace {
                block_indicators = true;
            }
        }
        if !printable(c) {
            special = true;
        }
        if is_break(c) {
            line_breaks = true;
        }
        let last = i == chars.len() - 1;
        if c == ' ' {
            leading_space |= i == 0;
            trailing_space |= last;
            break_space |= previous_break;
            previous_space = true;
            previous_break = false;
        } else if is_break(c) {
            leading_break |= i == 0;
            trailing_break |= last;
            space_break |= previous_space;
            previous_space = false;
            previous_break = true;
        } else {
            previous_space = false;
            previous_break = false;
        }
        preceded_by_whitespace = blankz(Some(c));
        if !last {
            followed_by_whitespace = blankz(chars.get(i + 2).copied());
        }
    }
    let mut block_plain_allowed = true;
    let mut single_quoted_allowed = true;
    if leading_space || leading_break || trailing_space || trailing_break {
        block_plain_allowed = false;
    }
    if break_space {
        block_plain_allowed = false;
        single_quoted_allowed = false;
    }
    if space_break || special {
        block_plain_allowed = false;
        single_quoted_allowed = false;
    }
    if line_breaks || block_indicators {
        block_plain_allowed = false;
    }
    Analysis {
        multiline: line_breaks,
        block_allowed: !(trailing_space || space_break || special),
        block_plain_allowed,
        single_quoted_allowed,
    }
}

/// `Psych::Visitors::YAMLTree#visit_String`'s style.
fn psych_style(text: &str) -> Style {
    static NON_WORD_FIRST: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r#"(?m)^[^\w][^"]*$"#).unwrap());
    static OCTAL_LIKE: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"\A0[0-7]*[89]").unwrap());
    if inner_line_break(text) {
        Style::Literal
    } else if matches!(text, "y" | "Y" | "n" | "N") || NON_WORD_FIRST.is_match(text) {
        Style::Double
    } else if !tokenizes_to_string(text) || OCTAL_LIKE.is_match(text) {
        Style::Single
    } else {
        Style::Plain
    }
}

/// `/\n(?!\Z)/`: a line break that does not end the text.
fn inner_line_break(text: &str) -> bool {
    text.match_indices('\n')
        .any(|(at, _)| !matches!(&text[at + 1..], "" | "\n"))
}

/// Whether `Psych::ScalarScanner#tokenize` (legacy integers) reads `text`
/// back as the same string.
fn tokenizes_to_string(text: &str) -> bool {
    static WORDY: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"(?m)^[^0-9.:\-]?[\p{Alphabetic}_ \t\r\n\x0C\x0B!@#$%\^&*(){}<>|/\\~;=]+")
            .unwrap()
    });
    static FIRST_NOT_SPECIAL: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"(?mi)^[^ytonf~]").unwrap());
    static NULL: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"(?mi)^null$").unwrap());
    static BOOL: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"(?mi)^(yes|true|on|no|false|off)$").unwrap());
    static TIME: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"(?m)^-?[0-9]{4}-[0-9]{1,2}-[0-9]{1,2}(?:[Tt]|[ \t\r\n\x0C\x0B]+)[0-9]{1,2}:[0-9][0-9]:[0-9][0-9](?:\.[0-9]*)?(?:[ \t\r\n\x0C\x0B]*(?:Z|[-+][0-9]{1,2}:?(?:[0-9][0-9])?))?$").unwrap()
    });
    static DATE: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"(?m)^[0-9]{4}-(?:1[012]|0[0-9]|[0-9])-(?:[12][0-9]|3[01]|0[0-9]|[0-9])$")
            .unwrap()
    });
    static SPECIAL_FLOAT: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"(?mi)^(\+?\.inf|-\.inf|\.nan)$").unwrap());
    static SYMBOL: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"(?m)^:.").unwrap());
    static SEXAGESIMAL: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"(?m)^[-+]?[0-9][0-9_]*(:[0-5]?[0-9]){1,2}(\.[0-9_]*)?$").unwrap()
    });
    static FLOAT: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"(?m)^(?:[-+]?([0-9][0-9_,]*)?\.[0-9]*([eE][-+][0-9]+)?)$").unwrap()
    });
    static LONE_DOT: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"\A[-+]?\.\z").unwrap());
    static INTEGER: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"(?m)^(?:[-+]?0b[_,]*[0-1][0-1_,]*|[-+]?0[_,]*[0-7][0-7_,]*|[-+]?(?:0|[1-9](?:[0-9]|,[0-9]|_[0-9])*)|[-+]?0x[_,]*[0-9a-fA-F][0-9a-fA-F_,]*)$").unwrap()
    });
    if text.is_empty() {
        return false;
    }
    if WORDY.is_match(text) || text.contains('\n') {
        if text.chars().count() > 5 || FIRST_NOT_SPECIAL.is_match(text) {
            return true;
        }
        return !(text == "~" || NULL.is_match(text) || BOOL.is_match(text));
    }
    if TIME.is_match(text)
        || DATE.is_match(text)
        || SPECIAL_FLOAT.is_match(text)
        || SYMBOL.is_match(text)
    {
        return false;
    }
    if SEXAGESIMAL.is_match(text) {
        return false;
    }
    if FLOAT.is_match(text) {
        return LONE_DOT.is_match(text);
    }
    !INTEGER.is_match(text)
}

#[cfg(test)]
mod tests {
    use super::*;

    const STRINGS: &[&str] = &[
        "plain",
        "true",
        "1",
        "0x1F",
        "::String",
        "@x",
        "q's",
        "a: b",
        "a #b",
        " lead",
        "trail ",
        "\"foo\"",
        "y",
        "",
        "<<",
        "2024-01-01",
        "1.5",
        ":sym",
        "with\ttab",
        "é",
        "-",
        "- x",
        "?",
        "089",
        ".inf",
        "null",
        "~",
        "Yes",
        "12:30",
        "1,000",
        "Foo::Bar & Foo::Bar::AfterBaz",
        "::Hash[untyped, untyped]{@__rbs_infer__default_proc: proc(&{939eb0f200ceb408}), foo: bar}",
    ];

    /// What `YAML.dump` (Psych 5, libyaml 0.2.5) writes for the same document.
    const EXPECTED: &str = include_str!("yaml_emit_expected.yml");

    #[test]
    fn dumps_as_psych_does() {
        let mut strings: Vec<String> = STRINGS.iter().map(|s| s.to_string()).collect();
        strings.push(format!("{}end", "word ".repeat(30)));
        strings.push(format!("{} y  z", "x".repeat(85)));
        let keys = strings
            .iter()
            .map(|s| (Value::from(s.as_str()), Value::from(s.as_str())))
            .collect();
        let seq = strings.iter().map(|s| Value::from(s.as_str())).collect();
        let nested = Value::Seq(vec![Value::Map(vec![
            ("a".into(), Value::Map(vec![(Value::Int(0), "b".into())])),
            ("c".into(), Value::Bool(true)),
        ])]);
        let document = Value::Map(vec![
            ("keys".into(), Value::Map(keys)),
            ("seq".into(), Value::Seq(seq)),
            ("nested".into(), nested),
        ]);
        assert_eq!(dump(&document), EXPECTED);
    }

    #[test]
    fn dumps_line_breaks_and_nil_as_psych_does() {
        let texts = [
            "def a\n  1\nend\n",
            "x\ny",
            " lead\nb",
            "a\n\n",
            "a\n\nb\n",
            "a\n\n\n",
            "\n",
            "tail \nx",
            "end\n\n\nx",
        ];
        let mut seq = vec![Value::Nil];
        seq.extend(texts.iter().map(|text| Value::from(*text)));
        let document = Value::Map(vec![
            ("seq".into(), Value::Seq(seq)),
            ("k".into(), Value::Nil),
            (
                "m".into(),
                Value::Map(vec![("s".into(), "one\ntwo".into())]),
            ),
        ]);
        assert_eq!(dump(&document), include_str!("yaml_emit_multiline.yml"));
    }
}
