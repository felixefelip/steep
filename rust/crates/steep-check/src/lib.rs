//! Steep's core in Rust (felixefelip/steep#818, Phase 2): its types, the
//! `Factory` that reads them from RBS, the shapes `Interface::Builder` builds
//! from them, `Subtyping::Check`, and `Source`: a Ruby file with its
//! annotations.

pub mod annotation;
pub mod builder;
pub mod differential;
pub mod factory;
pub mod fold;
pub mod iface;
pub mod shape;
pub mod source;
pub mod subtyping;
pub mod types;
