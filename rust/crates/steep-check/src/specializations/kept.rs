//! `Store#keep`: what a computation over the store came to, kept for the
//! whole run until the receivers move, and asked again as one question.

use std::rc::Rc;

use crate::arguments::Arguments;
use crate::construction::Context;
use crate::constructor_bindings::registry::StoringClosure;
use crate::constructor_bindings::Use;
use crate::method_effects::Effect;

use super::NodeKey;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum KeptKey {
    CallsOn {
        name: String,
        target: String,
        singleton: bool,
    },
    RunningClosure(String),
    StoringClosure(String, String),
    ForwardedStoringClosure(String),
    MethodEffect {
        instance: String,
        singleton: bool,
        method_name: String,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub enum Kept {
    Calls(Rc<Vec<Use>>),
    Closure(Option<StoringClosure>),
    Effect(Option<Effect>),
}

impl Eq for Kept {}

/// `@keepers[key]`: the check that first kept `key`, which every later
/// computation of it runs in.
pub struct Keeper {
    pub file: usize,
    pub ctx: Context,
    pub active: Vec<(NodeKey, Arguments)>,
    pub demands: bool,
}
