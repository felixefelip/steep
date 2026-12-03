//! Steep's core in Rust (felixefelip/steep#818, Phase 2): its types, the
//! `Factory` that reads them from RBS, and the shapes `Interface::Builder`
//! builds from them.

pub mod builder;
pub mod differential;
pub mod factory;
pub mod shape;
pub mod types;
