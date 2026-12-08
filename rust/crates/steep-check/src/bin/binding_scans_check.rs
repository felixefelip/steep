//! Scans every file `scripts/steep_binding_scans.rb` scanned, the way
//! `ConstructorBindingRegistry` reads a source, and checks each `Scan`'s
//! canonical text against Ruby's.
//!
//! usage: binding_scans_check <scans.txt> [path to print]

use std::fs;

use steep_check::constructor_bindings::canon::Canon;
use steep_check::constructor_bindings::uses::ElementNames;
use steep_check::constructor_bindings::{analyzer, SourceText};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let print = args.get(2).cloned();
    let text = fs::read_to_string(&args[1]).expect("scans");
    let mut folded = std::collections::BTreeSet::new();
    let mut elements = ElementNames::default();
    let mut files: Vec<(String, String)> = Vec::new();
    for line in text.lines() {
        let (tag, rest) = line.split_once(' ').unwrap_or((line, ""));
        match tag {
            "E" => {
                folded.insert(rest.to_string());
            }
            "N" => {
                elements.names.insert(rest.to_string());
            }
            "R" => {
                elements.receiver_names.insert(rest.to_string());
            }
            "F" => files.push((rest.to_string(), String::new())),
            "S" => files.last_mut().expect("a file").1 = rest.to_string(),
            _ => panic!("unexpected line: {line}"),
        }
    }
    let folded = steep_check::evals_folds::Assumed::new(folded);
    let (mut checked, mut mismatches) = (0, 0);
    for (path, want) in &files {
        let bytes = fs::read(path).expect("source");
        let got = match steep_syntax::parse(&bytes, path) {
            Ok(Some(tree)) => {
                let tree = steep_syntax::legacy::legacy(&tree);
                let source = SourceText::new(path, &bytes);
                analyzer::scan(Some(&tree), &folded, &source, &elements).canon()
            }
            Ok(None) | Err(_) => "-".to_string(),
        };
        checked += 1;
        if print.as_deref() == Some(path) {
            println!("--- ruby\n{want}\n--- rust\n{got}");
        }
        if &got != want {
            mismatches += 1;
            if mismatches <= 20 {
                println!("mismatch {path}");
            }
        }
    }
    println!("files={checked} mismatches={mismatches}");
    if mismatches > 0 {
        std::process::exit(1);
    }
}
