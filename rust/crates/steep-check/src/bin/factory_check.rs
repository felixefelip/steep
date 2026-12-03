//! Converts every definition of an environment with `Factory` (read, resolved,
//! built, then each method and variable type converted) and checks each one's
//! canonical text against `scripts/steep_factory.rb`; then the alias
//! expansions and union splits of every alias the converted types name and
//! every declared alias; then times the conversion.
//!
//! usage: factory_check <files.tsv> <factory.tsv> [passes] [kind:name-to-print]
//! files.tsv is any listing whose first column is the environment's files in
//! load order (`canonical_signatures.rb` writes one).

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::rc::Rc;
use std::time::Instant;

use steep_check::factory::Factory;
use steep_check::types::Steep;
use steep_rbs::definition::{Builder, Definition, Entries, Res};
use steep_rbs::{ast, env::Environment};
use steep_types::{TypeId, Types};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let passes: usize = args.get(3).map(|p| p.parse().expect("passes")).unwrap_or(3);
    let print = args.get(4).cloned();
    let listing = fs::read_to_string(&args[1]).expect("files listing");
    let paths: Vec<&str> = listing
        .lines()
        .map(|line| line.split('\t').next().unwrap())
        .collect();

    let mut types = Types::new();
    let signatures: Vec<_> = paths
        .iter()
        .map(|path| {
            ast::read(&fs::read_to_string(path).expect("file"), &mut types)
                .unwrap_or_else(|e| panic!("{path}: {e}"))
        })
        .collect();
    let mut environment = Environment::new();
    for signature in &signatures {
        environment.insert(signature);
    }
    let resolved: Vec<_> = signatures
        .iter()
        .map(|s| environment.resolve(s, &mut types).expect("resolve"))
        .collect();
    let entries = Entries::build(&resolved, &mut types);

    let oracle = fs::read_to_string(&args[2]).expect("factory oracle");
    let mut expected: HashMap<(String, String), (u32, usize)> = HashMap::new();
    let mut failed: HashSet<String> = HashSet::new();
    for line in oracle.lines() {
        let f: Vec<&str> = line.split('\t').collect();
        if f[0] == "failed" {
            failed.insert(f[1].to_string());
        } else {
            expected.insert(
                (f[0].to_string(), f[1].to_string()),
                (f[2].parse().unwrap(), f[3].parse().unwrap()),
            );
        }
    }

    let mut builder = Builder::new(&entries, &mut types);
    let mut definitions: Vec<(&str, String, Rc<Definition>)> = Vec::new();
    for name in &entries.class_order {
        if failed.contains(&**name) {
            continue;
        }
        let instance = builder.build_instance(name).expect("instance");
        let singleton = builder.build_singleton(name).expect("singleton");
        definitions.push(("instance", name.to_string(), instance));
        definitions.push(("singleton", name.to_string(), singleton));
    }
    for name in &entries.interface_order {
        if !failed.contains(&**name) {
            let interface = builder.build_interface(name).expect("interface");
            definitions.push(("interface", name.to_string(), interface));
        }
    }

    let mut factory = Factory::new(builder);
    let mut aliases: HashSet<TypeId> = HashSet::new();
    let (mut checked, mut mismatches) = (0, 0);
    let mut seen: HashSet<(String, String)> = HashSet::new();
    let mut compare = |key: (String, String), text: &str, seen: &mut HashSet<_>| {
        checked += 1;
        if print.as_deref() == Some(&format!("{}:{}", key.0, key.1)) {
            print!("{text}");
        }
        if expected.get(&key) != Some(&(crc32(text.as_bytes()), text.len())) {
            mismatches += 1;
            if mismatches <= 10 {
                eprintln!("mismatch {}:{}", key.0, key.1);
            }
        }
        seen.insert(key);
    };
    for (kind, name, definition) in &definitions {
        let mut text = String::new();
        convert(&mut factory, definition, &mut text, Some(&mut aliases));
        compare((kind.to_string(), name.clone()), &text, &mut seen);
    }
    let mut alias_names: Vec<String> = factory
        .builder
        .env()
        .type_alias_names()
        .into_iter()
        .map(|name| name.to_string())
        .collect();
    alias_names.sort();
    for name in alias_names {
        if let Some(alias) = factory.declared_alias(&name) {
            aliases.insert(alias);
        }
    }
    let mut by_text: BTreeMap<String, TypeId> = BTreeMap::new();
    for alias in aliases {
        by_text
            .entry(render(&factory.steep, alias))
            .or_insert(alias);
    }
    for (text, alias) in &by_text {
        let results = [
            shown(factory.expand_alias(*alias).map(Some), &factory.steep),
            shown(factory.deep_expand_alias(*alias), &factory.steep),
            match factory.partition_union(*alias) {
                Ok((truthy, falsy)) => format!(
                    "{} {}",
                    optional(truthy, &factory.steep),
                    optional(falsy, &factory.steep)
                ),
                Err(_) => "!".to_string(),
            },
            shown(factory.unwrap_optional(*alias), &factory.steep),
        ]
        .join("\n");
        compare(("alias".to_string(), text.clone()), &results, &mut seen);
    }
    let missing = expected.keys().filter(|key| !seen.contains(*key)).count();
    println!(
        "checked={checked} mismatches={mismatches} missing={missing} aliases={}",
        by_text.len()
    );

    let mut builder = factory.builder;
    let mut times: Vec<f64> = Vec::new();
    for _ in 0..passes {
        let start = Instant::now();
        let mut fresh = Factory::new(builder);
        for (_, _, definition) in &definitions {
            convert(&mut fresh, definition, &mut String::new(), None);
        }
        builder = fresh.builder;
        times.push(start.elapsed().as_secs_f64());
    }
    let best = times.iter().copied().fold(f64::INFINITY, f64::min);
    println!("rust factory passes(s)={times:.3?} best={best:.3}");
    if mismatches > 0 || missing > 0 {
        std::process::exit(1);
    }
}

fn convert(
    factory: &mut Factory<'_>,
    definition: &Definition,
    out: &mut String,
    mut aliases: Option<&mut HashSet<TypeId>>,
) {
    for (name, method_types) in definition.method_types() {
        out.push_str(name);
        out.push(':');
        for method_type in method_types {
            let ty = factory.method_type(method_type);
            factory.steep.canonical(ty, out);
            collect_aliases(&factory.steep, ty, aliases.as_deref_mut());
            out.push(';');
        }
        out.push('\n');
    }
    for (tag, name, variable) in definition.variable_types() {
        let ty = factory.ty(variable);
        out.push_str(tag);
        out.push(' ');
        out.push_str(name);
        out.push(':');
        factory.steep.canonical(ty, out);
        collect_aliases(&factory.steep, ty, aliases.as_deref_mut());
        out.push('\n');
    }
}

fn collect_aliases(steep: &Steep, ty: TypeId, aliases: Option<&mut HashSet<TypeId>>) {
    let Some(aliases) = aliases else { return };
    let mut stack = vec![ty];
    while let Some(ty) = stack.pop() {
        if steep.is(ty, steep.k.alias) {
            aliases.insert(ty);
        }
        stack.extend(steep.kids(ty).iter().copied());
    }
}

fn render(steep: &Steep, ty: TypeId) -> String {
    let mut out = String::new();
    steep.canonical(ty, &mut out);
    out
}

fn optional(ty: Option<TypeId>, steep: &Steep) -> String {
    ty.map_or_else(|| "-".to_string(), |ty| render(steep, ty))
}

fn shown(result: Res<Option<TypeId>>, steep: &Steep) -> String {
    match result {
        Ok(ty) => optional(ty, steep),
        Err(_) => "!".to_string(),
    }
}

fn crc32(bytes: &[u8]) -> u32 {
    let mut table = [0u32; 256];
    for (i, slot) in table.iter_mut().enumerate() {
        let mut c = i as u32;
        for _ in 0..8 {
            c = if c & 1 != 0 {
                0xEDB8_8320 ^ (c >> 1)
            } else {
                c >> 1
            };
        }
        *slot = c;
    }
    let mut crc = 0xFFFF_FFFFu32;
    for &b in bytes {
        crc = table[((crc ^ b as u32) & 0xFF) as usize] ^ (crc >> 8);
    }
    crc ^ 0xFFFF_FFFF
}
