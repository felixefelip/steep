//! Compares the postconditions store the Rust loader reads from a project's
//! sidecars with the expected one, which `steep_postconditions.rb` writes too.
//!
//! usage: postconditions_check <project dir> <expected.txt>

use std::path::Path;

use steep_check::differential::expect_lines;
use steep_check::postconditions::canon;
use steep_check::sidecars;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let dir = Path::new(&args[1]);
    let (paths, store) = sidecars::postconditions(dir);
    let mut actual: Vec<String> = paths
        .iter()
        .map(|p| format!("S {}", p.strip_prefix(dir).unwrap_or(p).display()))
        .collect();
    actual.extend(canon(&store));
    expect_lines(&args[2], &actual);
}
