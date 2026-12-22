//! Builds the `ConstructorBindingRegistry` of the project
//! `scripts/steep_binding_registry.rb` recorded, from the same sources in
//! the same order, and checks each table and each answer against Ruby's.
//!
//! usage: binding_registry_check <project dir> <registry.txt> [line prefix to print]

use std::collections::BTreeSet;
use std::fs;
use steep_types::collections::HashSet;

use steep_check::constructor_bindings::canon::{Canon, Sym};
use steep_check::constructor_bindings::registry::{
    every_block, every_call, ConstructorBindingRegistry,
};
use steep_check::constructor_bindings::uses::ElementNames;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let root = fs::canonicalize(&args[1]).expect("project dir");
    let text = fs::read_to_string(&args[2]).expect("registry oracle");
    let print = args.get(3).cloned();
    let mut folded = HashSet::default();
    let mut elements = ElementNames::default();
    let mut paths = Vec::new();
    let mut expected = Vec::new();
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
            "F" => paths.push(root.join(rest).to_string_lossy().into_owned()),
            "T" | "A" => expected.push(line.to_string()),
            _ => panic!("unexpected line: {line}"),
        }
    }
    let mut registry = ConstructorBindingRegistry::new(folded, elements);
    registry.build(&paths);
    let got = answers(&mut registry);

    let mut mismatches = 0;
    for (index, want) in expected.iter().enumerate() {
        let have = got.get(index).map(String::as_str).unwrap_or("(missing)");
        if have != want {
            mismatches += 1;
            let head: String = want.chars().take(80).collect();
            if mismatches <= 30 {
                println!("mismatch {head}");
            }
            if print.as_deref().is_some_and(|p| want.starts_with(p)) {
                println!("--- ruby\n{want}\n--- rust\n{have}");
            }
        }
    }
    if got.len() != expected.len() {
        mismatches += 1;
        println!("lines: ruby {} rust {}", expected.len(), got.len());
    }
    println!("lines={} mismatches={mismatches}", expected.len());
    if mismatches > 0 {
        std::process::exit(1);
    }
}

/// The tables and answers in the order `steep_binding_registry.rb` writes
/// them.
fn answers(registry: &mut ConstructorBindingRegistry) -> Vec<String> {
    let mut out = Vec::new();
    let mut table = |name: &str, value: String| out.push(format!("T {name} {value}"));
    table("entries", registry.entries.canon());
    table("initializers", registry.initializers.canon());
    table("methods", registry.methods.canon());
    table("singleton_methods", registry.singleton_methods.canon());
    table("conditional_methods", registry.conditional_methods.canon());
    table("aliases", registry.aliases.canon());
    table("class_bodies", registry.class_bodies.canon());
    table("mixin_bodies", registry.mixin_bodies.canon());
    table("declared", registry.declared.canon());
    table("born_hashes", registry.born_hashes.canon());
    table("born_objects", registry.born_objects.canon());
    table("class_body_cvars", registry.class_body_cvars.canon());
    table("class_body_ivars", registry.class_body_ivars.canon());
    table("constant_literals", registry.constant_literals.canon());
    table("constant_writes", registry.constant_writes.canon());
    table("taken_answers", registry.taken_answers.canon());
    table("uses", registry.uses.clone().unwrap_or_default().canon());
    table("reader_uses", registry.reader_uses.canon());
    table("instance_uses", registry.instance_uses.canon());
    table(
        "hooked_instance_uses",
        registry.hooked_instance_uses.canon(),
    );
    table("calls", registry.calls.canon());
    table("hash_memos", registry.hash_memos.canon());
    table("forwarded_stores", registry.forwarded_stores.canon());
    table("initializing", registry.initializing.canon());
    table("block_calls", registry.block_calls.canon());

    let mut answer = |query: String, value: String| out.push(format!("A {query} {value}"));
    answer(
        "keyed_memo_names".into(),
        registry.keyed_memo_names().canon(),
    );
    for name in registry.declared.clone() {
        answer(format!("inert {name}"), registry.inert(&name).canon());
    }
    for (memo, held) in registry.hash_memos.clone() {
        let closure = registry.storing_closure(&memo, &held, &every_call, &every_block);
        answer(
            format!("storing_closure {} {}", memo.as_str(), held.as_str()),
            closure.canon(),
        );
        let methods = registry.class_body_storing(&memo, &held, &every_call, &every_block);
        answer(
            format!("class_body_storing {} {}", memo.as_str(), held.as_str()),
            methods.canon(),
        );
    }
    let mut born: Vec<Sym> = registry.born_object_ivars();
    born.sort();
    for held in born {
        let closure = registry.forwarded_storing_closure(&held, &every_call, &every_block);
        answer(
            format!("forwarded_storing_closure {}", held.as_str()),
            closure.canon(),
        );
    }
    let names: BTreeSet<Sym> = registry
        .methods
        .values()
        .chain(registry.singleton_methods.values())
        .flat_map(|methods| methods.keys().cloned())
        .collect();
    for name in names {
        let mut owners = registry.owners_of(&name);
        owners.sort_by_key(|row| row.canon());
        answer(format!("owners_of {}", name.as_str()), owners.canon());
        answer(
            format!("initializing {}", name.as_str()),
            registry.initializing(&name).canon(),
        );
        answer(
            format!("replayed_everywhere {}", name.as_str()),
            registry.replayed_everywhere(&name).canon(),
        );
        let closure = registry.running_closure(&name, &every_call, &every_block);
        answer(
            format!("running_closure {}", name.as_str()),
            closure.canon(),
        );
        answer(
            format!("may_call {}", name.as_str()),
            registry.may_call(&name).canon(),
        );
    }
    answer("used_names".into(), registry.used_names().canon());
    let mut writes = registry.cvar_writes_of(None);
    writes.sort_by_key(|row| row.canon());
    answer("cvar_writes_of".into(), writes.canon());
    out.push(format!("T calls {}", registry.calls.canon()));
    out
}
