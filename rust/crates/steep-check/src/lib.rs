//! Steep's core in Rust (felixefelip/steep#818, Phase 2): its types, the
//! `Factory` that reads them from RBS, the shapes `Interface::Builder` builds
//! from them, and `Subtyping::Check`.

pub mod builder;
pub mod differential;
pub mod factory;
pub mod fold;
pub mod iface;
pub mod shape;
pub mod subtyping;
pub mod types;
