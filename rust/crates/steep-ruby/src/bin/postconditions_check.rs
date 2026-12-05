//! Compares the postconditions store the Rust loader reads from a project's
//! sidecars with the one `steep_postconditions.rb` wrote.
//!
//! usage: postconditions_check <project dir> <ruby out.txt>

use std::path::Path;

use steep_check::postconditions::canon;
use steep_ruby::RubyFolder;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let dir = Path::new(&args[1]);
    let expected = std::fs::read_to_string(&args[2]).expect("the Ruby store");
    let ruby = unsafe { RubyFolder::start(&RubyFolder::repository_lib()) }.expect("embedded Ruby");
    let (paths, store) = ruby.postconditions(dir).expect("the sidecars");
    let mut actual: Vec<String> = paths
        .iter()
        .map(|p| format!("S {}", p.strip_prefix(dir).unwrap_or(p).display()))
        .collect();
    actual.extend(canon(&store));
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
                    "line {index}\n  ruby: {}\n  rust: {}",
                    e.unwrap_or("-"),
                    a.unwrap_or("-")
                );
            }
        }
    }
    println!("lines={} mismatches={mismatches}", expected.len());
    std::process::exit(i32::from(mismatches > 0));
}
