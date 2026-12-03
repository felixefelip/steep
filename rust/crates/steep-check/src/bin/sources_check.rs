//! Reads every file `scripts/steep_sources.rb` read with `source::parse`, in
//! the same environment, and checks each one's canonical text against it;
//! then times reading them all.
//!
//! usage: sources_check <files.tsv> <sources.tsv> [passes] [path to print]
//! Run from the project dir the listing's paths are relative to; files.tsv is
//! any listing whose first column is the environment's files in load order
//! (`RESOLVE=1 canonical_signatures.rb` writes one).

use std::fs;
use std::time::Instant;

use steep_check::differential::{self, crc32};
use steep_check::factory::Factory;
use steep_check::source;
use steep_rbs::definition::Builder;
use steep_types::Types;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let passes: usize = args.get(3).map(|p| p.parse().expect("passes")).unwrap_or(1);
    let print = args.get(4).cloned();
    let mut types = Types::new();
    let entries = differential::entries(&args[1], &mut types);
    let oracle = fs::read_to_string(&args[2]).expect("sources oracle");
    let expected: Vec<(String, String)> = oracle
        .lines()
        .map(|line| {
            let (path, rest) = line.split_once('\t').expect("path");
            (path.to_string(), rest.to_string())
        })
        .collect();
    let sources: Vec<Vec<u8>> = expected
        .iter()
        .map(|(path, _)| fs::read(path).expect("source"))
        .collect();

    let mut factory = Factory::new(Builder::new(&entries, &mut types));
    let (mut checked, mut mismatches) = (0, 0);
    for ((path, want), code) in expected.iter().zip(&sources) {
        let got = match source::parse(code, path, &mut factory) {
            Ok(parsed) => {
                let text = parsed.render(code, &factory);
                if print.as_deref() == Some(path) {
                    print!("{text}");
                }
                format!("{}\t{}", crc32(text.as_bytes()), text.len())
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
        let mut types = Types::new();
        let entries = differential::entries(&args[1], &mut types);
        let mut fresh = Factory::new(Builder::new(&entries, &mut types));
        let start = Instant::now();
        for ((path, _), code) in expected.iter().zip(&sources) {
            std::hint::black_box(source::parse(code, path, &mut fresh).is_ok());
        }
        times.push(start.elapsed().as_secs_f64());
    }
    println!("rust Source.parse passes(s)={times:.3?}");
    if mismatches > 0 {
        std::process::exit(1);
    }
}
