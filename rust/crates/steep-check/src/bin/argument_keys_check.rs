//! Rebuilds each key `steep_argument_keys.rb` recorded from the arguments it
//! was built from, and each type's text, and reports where they differ.
//!
//! usage: argument_keys_check <ruby out.txt>

use std::fs;

use steep_check::arguments::Arguments;
use steep_check::type_text::to_s;
use steep_check::types::Steep;

/// Splits a line into fields, keeping each quoted text and each
/// parenthesized type whole.
fn fields(line: &str) -> Vec<&str> {
    let bytes = line.as_bytes();
    let mut out = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let start = at;
        let quoted = bytes[at] == b'"';
        if quoted {
            at += 1;
        }
        let mut depth = 0i32;
        while at < bytes.len() {
            match bytes[at] {
                b'\\' => at += 1,
                b'"' if quoted => {
                    at += 1;
                    break;
                }
                b'(' if !quoted => depth += 1,
                b')' if !quoted => depth -= 1,
                b' ' if depth == 0 && !quoted => break,
                _ => {}
            }
            at += 1;
        }
        out.push(&line[start..at.min(bytes.len())]);
        at += 1;
    }
    out
}

fn unquote(text: &str) -> String {
    let inner = &text[1..text.len() - 1];
    let mut out = String::new();
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        out.push(if c == '\\' {
            chars.next().unwrap_or('\\')
        } else {
            c
        });
    }
    out
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let text = fs::read_to_string(&args[1]).expect("the Ruby keys");
    let mut steep = Steep::new();
    let (mut keys, mut texts, mut unrepresentable, mut mismatches) = (0, 0, 0, 0);
    let mut expected_key: Option<String> = None;
    let mut arguments = Arguments::default();
    for line in text.lines() {
        let parts = fields(line);
        let mut ty = |field: &str| {
            steep
                .types
                .parse_canonical(field)
                .expect("a canonical type")
        };
        match parts[0] {
            "T" => {
                texts += 1;
                let id = ty(parts[1]);
                let expected = unquote(parts[2]);
                let actual = to_s(&steep, id);
                if actual != expected {
                    mismatches += 1;
                    println!("T {}\n  ruby: {expected}\n  rust: {actual}", parts[1]);
                }
            }
            "K!" => unrepresentable += 1,
            "K" => {
                expected_key = Some(unquote(parts[1]));
                arguments = Arguments::default();
            }
            "P" => arguments.positionals.push(ty(parts[1])),
            "W" => arguments.keywords.push((unquote(parts[1]), ty(parts[2]))),
            "R" => arguments.keyword_rest = Some(ty(parts[1])),
            "S" => arguments.self_type = Some(ty(parts[1])),
            "B" => arguments.block = Some(unquote(parts[1])),
            "X" => arguments.block_return = Some(ty(parts[1])),
            "I" => arguments.self_ivars.push((unquote(parts[1]), ty(parts[2]))),
            "N" => arguments.self_contents = Some(ty(parts[1])),
            "C" => {
                let class = unquote(parts[1]);
                let ivar = (parts.len() > 2).then(|| (unquote(parts[2]), ty(parts[3])));
                match arguments
                    .class_states
                    .iter_mut()
                    .find(|(name, _)| *name == class)
                {
                    Some((_, ivars)) => ivars.extend(ivar),
                    None => arguments
                        .class_states
                        .push((class, ivar.into_iter().collect())),
                }
            }
            "." => {
                keys += 1;
                let expected = expected_key.take().expect("a key");
                let actual = arguments.key(&steep);
                if actual != expected {
                    mismatches += 1;
                    println!("K\n  ruby: {expected}\n  rust: {actual}");
                }
            }
            other => panic!("unexpected line {other}"),
        }
    }
    println!("keys={keys} texts={texts} unrepresentable={unrepresentable} mismatches={mismatches}");
    if mismatches > 0 {
        std::process::exit(1);
    }
}
