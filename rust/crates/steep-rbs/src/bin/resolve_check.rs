//! Reads every file `scripts/canonical_signatures.rb RESOLVE=1` listed into one
//! environment, resolves their type names, and checks each file's canonical
//! text against what RBS's `resolve_type_names` left.
//!
//! usage: resolve_check <resolved.tsv> [path-to-print]

use std::fs;

use steep_rbs::{ast, env::Environment, render};
use steep_types::Types;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let listing = fs::read_to_string(&args[1]).expect("listing");
    let print = args.get(2).cloned();
    let files: Vec<Vec<&str>> = listing
        .lines()
        .map(|line| line.split('\t').collect())
        .collect();

    let mut types = Types::new();
    let mut signatures = Vec::new();
    for fields in &files {
        let source = fs::read_to_string(fields[0]).expect("signature file");
        signatures.push(
            ast::read(&source, &mut types).unwrap_or_else(|error| panic!("{}: {error}", fields[0])),
        );
    }
    let mut environment = Environment::new();
    for signature in &signatures {
        environment.insert(signature);
    }

    let (mut mismatches, mut errors) = (0, 0);
    for (fields, signature) in files.iter().zip(&signatures) {
        let (path, crc, size) = (fields[0], fields[1], fields[2]);
        match environment.resolve(signature, &mut types) {
            Ok(resolved) => {
                let text = render::signature(&resolved, &types);
                if print.as_deref() == Some(path) {
                    print!("{text}");
                }
                if crc32(text.as_bytes()).to_string() != crc || text.len().to_string() != size {
                    mismatches += 1;
                    if mismatches <= 10 {
                        eprintln!("mismatch {path}");
                    }
                }
            }
            Err(error) => {
                errors += 1;
                eprintln!("error {path}: {error}");
            }
        }
    }
    println!(
        "checked={} mismatches={mismatches} errors={errors}",
        files.len()
    );
    if mismatches > 0 || errors > 0 {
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
