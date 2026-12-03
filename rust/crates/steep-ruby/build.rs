//! Records where the Ruby this crate links against keeps `libruby`, so the
//! binaries find it without `LD_LIBRARY_PATH`.

use std::process::Command;

fn main() {
    let ruby = std::env::var("RUBY").unwrap_or_else(|_| "ruby".to_string());
    let output = Command::new(&ruby)
        .args(["-e", "print RbConfig::CONFIG['libdir']"])
        .output()
        .expect("ruby, to find libruby");
    let libdir = String::from_utf8(output.stdout).expect("libdir");
    println!("cargo:rustc-link-arg=-Wl,-rpath,{libdir}");
    println!("cargo:rerun-if-env-changed=RUBY");
}
