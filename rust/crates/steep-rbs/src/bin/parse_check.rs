//! Parses every file `scripts/parse_summary.rb` listed and checks that what it
//! declares matches what RBS's parser found, then times parsing them all.
//!
//! usage: parse_check <summary.tsv> [passes]

use std::fs;
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let passes: usize = args.get(2).map(|p| p.parse().expect("passes")).unwrap_or(3);
    let summary = fs::read_to_string(&args[1]).expect("summary file");
    let files: Vec<(&str, &str)> = summary
        .lines()
        .map(|line| line.split_once('\t').unwrap_or((line, "")))
        .collect();
    let contents: Vec<String> = files
        .iter()
        .map(|(path, _)| fs::read_to_string(path).expect("signature file"))
        .collect();

    let mut mismatches = 0;
    for ((path, expected), content) in files.iter().zip(&contents) {
        let got = steep_rbs::summarize(content).map(|s| steep_rbs::render(&s));
        if got.as_deref() != Ok(*expected) {
            mismatches += 1;
            if mismatches <= 5 {
                eprintln!("mismatch {path}\n  got      {got:?}\n  expected {expected}");
            }
        }
    }
    let bytes: usize = contents.iter().map(String::len).sum();
    println!("checked={} mismatches={mismatches}", files.len());

    let times: Vec<f64> = (0..passes)
        .map(|_| {
            let start = Instant::now();
            for content in &contents {
                std::hint::black_box(ruby_rbs::node::parse(content).is_ok());
            }
            start.elapsed().as_secs_f64()
        })
        .collect();
    let best = times.iter().copied().fold(f64::INFINITY, f64::min);
    println!(
        "rust parse files={} bytes={bytes} passes(s)={times:.3?} best={best:.3}",
        files.len()
    );
    if mismatches > 0 {
        std::process::exit(1);
    }
}
