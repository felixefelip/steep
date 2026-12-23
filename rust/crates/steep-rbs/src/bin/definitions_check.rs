//! Builds every definition of an environment from its files (read, resolved,
//! then `definition::Builder`) and checks each one's canonical text against
//! `scripts/canonical_definitions.rb`; then times building them all.
//!
//! usage: definitions_check <files.tsv> <definitions.tsv> [passes] [kind:name-to-print]
//! files.tsv is any listing whose first column is the environment's files in
//! load order (`canonical_signatures.rb` writes one).

use std::fs;
use std::time::Instant;
use steep_types::collections::{HashMap, HashSet};

use steep_rbs::definition::{Builder, Entries, Name};
use steep_rbs::{ast, env::Environment};
use steep_types::Types;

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

    let oracle = fs::read_to_string(&args[2]).expect("definitions oracle");
    let mut expected: HashMap<(String, String), (u32, usize)> = HashMap::default();
    let mut failed: HashSet<String> = HashSet::default();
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

    let (mut checked, mut mismatches, mut errors) = (0, 0, 0);
    let mut agreed_failures = 0;
    let mut missed_failures: Vec<String> = Vec::new();
    {
        let mut builder = Builder::new(&entries, types);
        let mut check = |kind: &str,
                         name: &Name,
                         result: Result<std::rc::Rc<steep_rbs::definition::Definition>, String>,
                         builder: &Builder<'_>| {
            if failed.contains(&**name) {
                match result {
                    Err(_) => agreed_failures += 1,
                    Ok(_) => missed_failures.push(format!("{kind}:{name}")),
                }
                return;
            }
            checked += 1;
            match result {
                Ok(defn) => {
                    let mut text = String::new();
                    defn.render(builder.types(), &mut text);
                    if print.as_deref() == Some(&format!("{kind}:{name}")) {
                        print!("{text}");
                    }
                    if expected.get(&(kind.to_string(), name.to_string()))
                        != Some(&(crc32(text.as_bytes()), text.len()))
                    {
                        mismatches += 1;
                        if mismatches <= 10 {
                            eprintln!("mismatch {kind}:{name}");
                        }
                    }
                }
                Err(error) => {
                    errors += 1;
                    if errors <= 10 {
                        eprintln!("error {kind}:{name}: {error}");
                    }
                }
            }
        };
        for name in &entries.class_order {
            let instance = builder.build_instance(name);
            check("instance", name, instance, &builder);
            let singleton = builder.build_singleton(name);
            check("singleton", name, singleton, &builder);
        }
        for name in &entries.interface_order {
            let interface = builder.build_interface(name);
            check("interface", name, interface, &builder);
        }
        types = builder.into_types();
    }
    println!("checked={checked} mismatches={mismatches} errors={errors}");
    println!(
        "ruby failed={} rust failed too={agreed_failures} rust built={}",
        failed.len(),
        missed_failures.len()
    );
    for missed in missed_failures.iter().take(10) {
        eprintln!("  built where RBS fails: {missed}");
    }

    let times: Vec<f64> = (0..passes)
        .map(|_| {
            let start = Instant::now();
            let mut builder = Builder::new(&entries, std::mem::take(&mut types));
            let mut sink = 0usize;
            for name in &entries.class_order {
                sink += builder
                    .build_instance(name)
                    .map(|d| d.method_count())
                    .unwrap_or(0);
                sink += builder
                    .build_singleton(name)
                    .map(|d| d.method_count())
                    .unwrap_or(0);
            }
            for name in &entries.interface_order {
                sink += builder
                    .build_interface(name)
                    .map(|d| d.method_count())
                    .unwrap_or(0);
            }
            std::hint::black_box(sink);
            let elapsed = start.elapsed().as_secs_f64();
            types = builder.into_types();
            elapsed
        })
        .collect();
    let best = times.iter().copied().fold(f64::INFINITY, f64::min);
    println!("rust definitions passes(s)={times:.3?} best={best:.3}");
    if mismatches > 0 || errors > 0 || !missed_failures.is_empty() {
        std::process::exit(1);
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
