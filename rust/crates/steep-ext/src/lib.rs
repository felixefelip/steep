//! The Rust port as a Ruby extension (felixefelip/steep#818). Phase 0 exposes
//! the RBS reader, so the binding and its build are exercised from Ruby before
//! any subsystem switches over.

use magnus::{function, prelude::*, Error, Ruby};

fn parse_summary(ruby: &Ruby, source: String) -> Result<String, Error> {
    steep_rbs::summarize(&source)
        .map(|summary| steep_rbs::render(&summary))
        .map_err(|message| Error::new(ruby.exception_arg_error(), message))
}

fn resolve_type_names(source: String) -> Option<bool> {
    steep_rbs::resolve_type_names(&source)
}

#[magnus::init]
fn init(ruby: &Ruby) -> Result<(), Error> {
    let module = ruby.define_module("SteepRust")?;
    module.define_singleton_method("parse_summary", function!(parse_summary, 1))?;
    module.define_singleton_method("resolve_type_names", function!(resolve_type_names, 1))?;
    Ok(())
}
