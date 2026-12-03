//! Renders every file `scripts/canonical_signatures.rb` listed and checks the
//! CRC32 and size of its canonical text against RBS's.
//!
//! usage: canonical_check <canon.tsv> [path-to-print]

use std::fs;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let listing = fs::read_to_string(&args[1]).expect("listing");
    let print = args.get(2).cloned();
    let (mut checked, mut mismatches, mut errors) = (0, 0, 0);
    for line in listing.lines() {
        let fields: Vec<&str> = line.split('\t').collect();
        let (path, crc, size) = (fields[0], fields[1], fields[2]);
        checked += 1;
        let source = fs::read_to_string(path).expect("signature file");
        match steep_rbs::canonical::signature(&source) {
            Ok(text) => {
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
    println!("checked={checked} mismatches={mismatches} errors={errors}");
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
