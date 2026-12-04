//! Parses every file `scripts/ruby_trees.rb` parsed and checks each tree's
//! canonical text against it; then times parsing them all.
//!
//! usage: trees_check <trees.tsv> [passes] [path to print]
//!   LOCATIONS=1  with each node's source map, as `LOCATIONS=1 ruby_trees.rb`
//!   LEGACY=1     as the default builder writes the tree (`steep_syntax::legacy`)

use std::collections::HashMap;
use std::fs;
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let passes: usize = args.get(2).map(|p| p.parse().expect("passes")).unwrap_or(1);
    let print = args.get(3).cloned();
    let locations = std::env::var("LOCATIONS").as_deref() == Ok("1");
    let legacy = std::env::var("LEGACY").as_deref() == Ok("1");
    let oracle = fs::read_to_string(&args[1]).expect("trees oracle");
    let expected: Vec<(String, String)> = oracle
        .lines()
        .map(|line| {
            let (path, rest) = line.split_once('\t').expect("path");
            (path.to_string(), rest.to_string())
        })
        .collect();
    let sources: HashMap<String, Vec<u8>> = expected
        .iter()
        .map(|(path, _)| (path.clone(), fs::read(path).expect("source")))
        .collect();

    let (mut checked, mut mismatches) = (0, 0);
    for (path, want) in &expected {
        let source = &sources[path];
        let got = match steep_syntax::parse(source, path) {
            Ok(tree) => {
                let mut text = Vec::new();
                let chars = locations.then(|| steep_syntax::tree::char_offsets(source));
                let tree = match tree {
                    Some(tree) if legacy => Some(steep_syntax::legacy::legacy(&tree)),
                    tree => tree,
                };
                match tree {
                    Some(tree) => tree.render_with(&mut text, chars.as_deref()),
                    None => text.extend_from_slice(b"nil"),
                }
                if print.as_deref() == Some(path) {
                    println!("{}", String::from_utf8_lossy(&text));
                }
                format!("{}\t{}", crc32(&text), text.len())
            }
            Err(error) => {
                if print.as_deref() == Some(path) {
                    println!("error: {error}");
                }
                "error".to_string()
            }
        };
        checked += 1;
        let agrees = if want.starts_with("error") {
            got == "error"
        } else {
            &got == want
        };
        if !agrees {
            mismatches += 1;
            if mismatches <= 15 {
                eprintln!("mismatch {path}");
            }
        }
    }
    println!("checked={checked} mismatches={mismatches}");

    let mut times = Vec::new();
    for _ in 0..passes {
        let start = Instant::now();
        for (path, _) in &expected {
            std::hint::black_box(steep_syntax::parse(&sources[path], path).is_ok());
        }
        times.push(start.elapsed().as_secs_f64());
    }
    println!("rust parse passes(s)={times:.3?}");
    if mismatches > 0 {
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
