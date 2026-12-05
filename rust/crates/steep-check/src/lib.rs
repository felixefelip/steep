//! Steep's core in Rust (felixefelip/steep#818, Phase 2): its types, the
//! `Factory` that reads them from RBS, the shapes `Interface::Builder` builds
//! from them, `Subtyping::Check`, `Source` (a Ruby file with its
//! annotations), and `TypeEnv` with the `LogicTypeInterpreter` that narrows
//! it.

pub mod accumulators;
mod aliases;
pub mod annotation;
pub mod annotations;
mod array;
pub mod block_pass;
pub mod blocks;
pub mod builder;
mod built;
mod case_when;
mod class_calls;
mod class_memos;
mod class_moves;
mod class_remembered;
pub mod collection_readers;
pub mod constants;
pub mod construction;
pub mod constructor_bindings;
pub mod contents;
pub mod control;
pub mod defs;
pub mod differential;
pub mod factory;
pub mod fold;
mod hash;
mod hash_elements;
pub mod held_locals;
mod held_records;
pub mod iface;
mod iterations;
mod keyed_memo;
pub mod literal;
pub mod literal_method_registry;
pub mod local_assignments;
pub mod logic;
mod logic_postconditions;
mod loops;
mod masgn;
mod memo_fallbacks;
pub mod method_context;
mod method_effects;
pub mod modules;
pub mod object_states;
pub mod op_assignments;
mod overrides;
mod postcondition_calls;
pub mod postconditions;
pub mod record;
mod record_fold;
pub mod reflection;
mod rescue;
pub mod returned_values;
mod send;
pub mod send_args;
pub mod shape;
pub mod source;
pub mod specializations;
pub mod subtyping;
pub mod supers;
pub mod syntax;
mod tap;
pub mod type_env;
pub mod types;
