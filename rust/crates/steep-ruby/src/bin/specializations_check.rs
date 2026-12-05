//! Compares the specializations store the Rust loader reads, each type
//! parsed in the project's environment, with the one
//! `steep_specializations.rb` wrote.
//!
//! usage (from the project dir): specializations_check <resolved.tsv> <ruby out.txt>

use std::fs;

use steep_check::differential;
use steep_check::factory::Factory;
use steep_check::postconditions::{q, Raw};
use steep_check::specializations::{Exit, Parser, Value};
use steep_rbs::definition::Builder;
use steep_ruby::RubyFolder;
use steep_types::Types;

fn canon(factory: &Factory, value: Option<Value>) -> String {
    match value {
        None => "-".to_string(),
        Some(Value::Unrepresentable) => "!".to_string(),
        Some(Value::Type(ty)) => {
            let mut out = String::new();
            factory.steep.canonical(ty, &mut out);
            out
        }
    }
}

fn values(factory: &Factory, values: &[(String, Value)]) -> String {
    let mut sorted: Vec<&(String, Value)> = values.iter().collect();
    sorted.sort_by(|a, b| a.0.cmp(&b.0));
    sorted
        .iter()
        .map(|(name, value)| format!("{name}={}", canon(factory, Some(*value))))
        .collect::<Vec<_>>()
        .join(",")
}

fn exit_canon(factory: &Factory, exit: Option<Exit>) -> String {
    let Some(exit) = exit else {
        return "-".to_string();
    };
    let mut classes: Vec<&(String, Vec<(String, Value)>)> = exit.classes.iter().collect();
    classes.sort_by(|a, b| a.0.cmp(&b.0));
    let classes: Vec<String> = classes
        .iter()
        .map(|(name, ivars)| format!("{name}{{{}}}", values(factory, ivars)))
        .collect();
    let params: Vec<String> = exit
        .params
        .iter()
        .map(|(slot, value)| format!("{slot}={}", canon(factory, Some(*value))))
        .collect();
    format!(
        "ivars={{{}}} classes={{{}}} params={{{}}} keeps_self={} name_error={}",
        values(factory, &exit.ivars),
        classes.join(","),
        params.join(","),
        u8::from(exit.keeps_self),
        exit.name_error.as_deref().unwrap_or("-")
    )
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let expected = fs::read_to_string(&args[2]).expect("the Ruby store");
    let dir = std::env::current_dir().expect("the project dir");
    let prefix = format!("{}/", dir.display());
    let relative = |site: &str| site.strip_prefix(&prefix).unwrap_or(site).to_string();
    let ruby = unsafe { RubyFolder::start(&RubyFolder::repository_lib()) }.expect("embedded Ruby");
    let store = ruby.specializations(&dir).expect("the sidecar");
    let mut types = Types::new();
    let entries = differential::entries(&args[1], &mut types);
    let mut factory = Factory::new(Builder::new(&entries, &mut types));
    let mut actual: Vec<String> = Vec::new();
    {
        let mut parser = Parser {
            factory: &mut factory,
        };
        let mut lines = Vec::new();
        for (key, entries) in &store.methods.entries {
            for (argument_key, raw) in &entries.entries {
                let value = parser.parse(key, raw).expect("a parse");
                lines.push((format!("M {} {} ", q(key), q(argument_key)), value));
            }
        }
        for (key, raw) in &store.declarations.entries {
            let value = parser.parse(key, &Raw::Str(raw.clone())).expect("a parse");
            lines.push((format!("D {} ", q(key)), value));
        }
        let rendered: Vec<String> = lines
            .into_iter()
            .map(|(head, value)| format!("{head}{}", canon(parser.factory, value)))
            .collect();
        actual.extend(rendered);
        for (key, raws) in &store.selves.entries {
            let mut parts = Vec::new();
            let mut all = true;
            for raw in raws {
                let value = parser.parse(key, &Raw::Str(raw.clone())).expect("a parse");
                all &= value.is_some();
                parts.push(canon(parser.factory, value));
            }
            let parts = if all && !parts.is_empty() {
                parts.join(" ")
            } else {
                "-".to_string()
            };
            actual.push(format!("S {} {parts}", q(key)));
        }
        for (site, raws) in &store.receivers.entries {
            let value = parser.receiver_type(site, raws).expect("a parse");
            actual.push(format!(
                "R {} {}",
                q(&relative(site)),
                canon(parser.factory, value)
            ));
        }
        for (key, entries) in &store.exits.entries {
            for (argument_key, raw) in &entries.entries {
                let exit = match raw {
                    Raw::Hash(_) => parser.parse_exit(key, raw).expect("an exit"),
                    _ => None,
                };
                actual.push(format!(
                    "E {} {} {}",
                    q(key),
                    q(argument_key),
                    exit_canon(parser.factory, exit)
                ));
            }
        }
        for (name, ivars) in parser
            .persisted_classes(store.loaded.as_ref())
            .expect("loaded")
        {
            for (ivar, value) in ivars {
                actual.push(format!(
                    "L {} {ivar} {}",
                    q(&name),
                    canon(parser.factory, Some(value))
                ));
            }
        }
        for (path, classes) in store.entering.as_ref().map_or(&[][..], Raw::pairs) {
            let Some(path) = path.to_s() else { continue };
            let classes = parser.persisted_classes(Some(classes)).expect("entering");
            for (name, ivars) in classes {
                for (ivar, value) in ivars {
                    actual.push(format!(
                        "N {} {} {ivar} {}",
                        q(&relative(&path)),
                        q(&name),
                        canon(parser.factory, Some(value))
                    ));
                }
            }
        }
    }
    for (site, keys) in &store.bodies.entries {
        let keys: Vec<String> = keys.iter().map(|k| q(k)).collect();
        actual.push(format!("B {} {}", q(&relative(site)), keys.join(" ")));
    }
    let expected: Vec<&str> = expected.lines().collect();
    let mut mismatches = 0;
    for index in 0..expected.len().max(actual.len()) {
        let (e, a) = (
            expected.get(index).copied(),
            actual.get(index).map(String::as_str),
        );
        if e != a {
            mismatches += 1;
            if mismatches <= 10 {
                println!(
                    "line {index}\n  ruby: {}\n  rust: {}",
                    e.unwrap_or("-"),
                    a.unwrap_or("-")
                );
            }
        }
    }
    println!("lines={} mismatches={mismatches}", expected.len());
    std::process::exit(i32::from(mismatches > 0));
}
