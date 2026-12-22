//! Replays every `LiteralMethodRegistry` `scripts/steep_registry.rb`
//! recorded, the fork's tests' and each project's, and checks what each
//! blocks against Ruby's.
//!
//! usage: registry_check <registry.txt>

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::rc::Rc;
use steep_types::collections::HashSet;

use steep_check::literal_method_registry::{LiteralMethodRegistry, Tables};

/// A registry Ruby built: its name, the ops that built it, and the keys
/// and names it blocked.
type Case = (String, Vec<String>, BTreeSet<String>, BTreeSet<String>);

fn hex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).expect("hex"))
        .collect()
}

fn main() {
    let path = std::env::args()
        .nth(1)
        .expect("usage: registry_check <registry.txt>");
    let text = fs::read_to_string(path).expect("registry.txt");
    let mut tables = Tables::default();
    let mut cases: Vec<Case> = Vec::new();
    for line in text.lines() {
        if tables.read_line(line) {
            continue;
        }
        let (tag, rest) = line.split_once(' ').unwrap_or((line, ""));
        match tag {
            "G" => cases.push((
                rest.to_string(),
                Vec::new(),
                BTreeSet::new(),
                BTreeSet::new(),
            )),
            "I" | "F" | "Q" | "P" => cases.last_mut().expect("case").1.push(line.to_string()),
            "B" => {
                cases.last_mut().expect("case").2.insert(rest.to_string());
            }
            "N" => {
                cases.last_mut().expect("case").3.insert(rest.to_string());
            }
            "." => {}
            _ => panic!("unexpected line: {line}"),
        }
    }
    let tables = Rc::new(tables);
    let mut mismatches = 0;
    for (name, ops, blocked, names) in &cases {
        let root = Path::new(name);
        let mut registry = LiteralMethodRegistry::new(tables.clone());
        for op in ops {
            let (tag, rest) = op.split_once(' ').unwrap_or((op, ""));
            match tag {
                "I" => registry.ingest_source(&hex(rest), "(source)"),
                "F" => registry.ingest(&root.join(rest)),
                "Q" => {
                    registry.is_empty();
                }
                "P" => registry = registry.fork(),
                _ => unreachable!(),
            }
        }
        let got = registry.to_set();
        let got_names = registry.blocked_names();
        if &got != blocked || &got_names != names {
            mismatches += 1;
            println!("MISMATCH {name}");
            for key in blocked.difference(&got) {
                println!("  missing {key}");
            }
            for key in got.difference(blocked) {
                println!("  extra {key}");
            }
            let names: HashSet<_> = names.iter().collect();
            let got_names: HashSet<_> = got_names.iter().collect();
            for key in names.symmetric_difference(&got_names) {
                println!("  name {key}");
            }
        }
    }
    println!("registries={} mismatches={mismatches}", cases.len());
    if mismatches > 0 {
        std::process::exit(1);
    }
}
