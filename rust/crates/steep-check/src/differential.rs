//! What the `*_check` binaries share: reading an environment from the files
//! a listing names, and the oracle's checksum.

use std::fs;

use steep_rbs::ast::{self, Signature};
use steep_rbs::definition::Entries;
use steep_rbs::env::Environment;
use steep_types::Types;

/// The entries of the environment whose files are the first column of
/// `listing`, read, resolved and built in that order.
pub fn entries(listing: &str, types: &mut Types) -> Entries {
    let listing = fs::read_to_string(listing).expect("files listing");
    let paths: Vec<&str> = listing
        .lines()
        .map(|line| line.split('\t').next().unwrap())
        .collect();
    entries_of(&paths, types)
}

/// The entries of the environment the files at `paths` declare, read,
/// resolved and built in that order.
pub fn entries_of(paths: &[&str], types: &mut Types) -> Entries {
    environment_of(paths, types).1
}

/// The signatures at `paths`, each with its type names resolved, and the
/// entries they declare.
pub fn environment_of(paths: &[&str], types: &mut Types) -> (Vec<Signature>, Entries) {
    let signatures: Vec<_> = paths
        .iter()
        .map(|&path| {
            ast::read_buffer(&fs::read_to_string(path).expect("file"), Some(path), types)
                .unwrap_or_else(|e| panic!("{path}: {e}"))
        })
        .collect();
    environment_from(&signatures, types)
}

/// The `signatures`, each with its type names resolved, and the entries
/// they declare.
pub fn environment_from(signatures: &[Signature], types: &mut Types) -> (Vec<Signature>, Entries) {
    let mut environment = Environment::new();
    for signature in signatures {
        environment.insert(signature);
    }
    let resolved: Vec<_> = signatures
        .iter()
        .map(|s| environment.resolve(s, types).expect("resolve"))
        .collect();
    let entries = Entries::build(&resolved, types);
    (resolved, entries)
}

pub fn crc32(bytes: &[u8]) -> u32 {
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

/// Compares `actual` with the lines of the file at `path`, prints where they
/// differ and exits. `UPDATE_EXPECTATIONS` writes the file first.
pub fn expect_lines(path: &str, actual: &[String]) -> ! {
    if std::env::var_os("UPDATE_EXPECTATIONS").is_some() {
        std::fs::write(path, actual.join("\n") + "\n").expect("written expectations");
    }
    let expected = std::fs::read_to_string(path).expect("the expected lines");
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
                    "line {index}\n  expected: {}\n  got:      {}",
                    e.unwrap_or("-"),
                    a.unwrap_or("-")
                );
            }
        }
    }
    println!("lines={} mismatches={mismatches}", expected.len());
    std::process::exit(i32::from(mismatches > 0));
}
