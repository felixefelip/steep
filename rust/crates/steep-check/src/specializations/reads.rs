//! `Specializations::Reads`: the questions one check asked its store, each
//! with the answer it got, in the order first asked. Everything that
//! changes between generations reaches a check through the store, so a
//! later store answering each one the same way is a store under which the
//! check comes out the same.

use std::collections::{BTreeSet, HashMap};

use steep_rbs::definition::Res;
use steep_types::TypeId;

use super::{Exit, Reader};
use crate::arguments::Arguments;
use crate::builder::Builder;
use crate::type_env::ClassState;

/// A reader of `Store` and what it was called with. `ExitIvars` holds its
/// arguments by key; `Reads` keeps them, to ask again.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Question {
    Empty,
    KeepsSelf(String, String),
    ReturnType(String, String),
    DeclarationType(String),
    Selves(String),
    ClassExit(String, String),
    ExitIvars(String, String, bool),
    ReceiverType(String),
    EnteredClasses(String, BTreeSet<String>),
    LoadedClasses(BTreeSet<String>),
    Harvested(String),
    BodyMethods(String),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Answer {
    Bool(bool),
    Type(Option<TypeId>),
    Types(Option<Vec<TypeId>>),
    Exit(Option<Exit>),
    States(Vec<(String, ClassState)>),
    Keys(Option<Vec<String>>),
}

#[derive(Clone, Default)]
pub struct Reads {
    entries: Vec<(Question, Answer)>,
    answers: HashMap<Question, Vec<Answer>>,
    handed: HashMap<String, Arguments>,
}

impl Reads {
    pub fn record(&mut self, question: Question, answer: Answer) {
        let seen = self.answers.entry(question.clone()).or_default();
        if seen.contains(&answer) {
            return;
        }
        seen.push(answer.clone());
        self.entries.push((question, answer));
    }

    pub fn hand(&mut self, argument_key: &str, arguments: &Arguments) {
        self.handed
            .entry(argument_key.to_string())
            .or_insert_with(|| arguments.clone());
    }

    /// `merge`: `other`'s questions recorded as asked here too.
    pub fn merge(&mut self, other: &Reads) {
        for (question, answer) in &other.entries {
            self.record(question.clone(), answer.clone());
        }
        for (argument_key, arguments) in &other.handed {
            self.hand(argument_key, arguments);
        }
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// `same?`: whether `reader` answers every question as it was answered.
    pub fn same(&self, reader: &Reader, builder: &mut Builder<'_>) -> Res<bool> {
        for (question, answer) in &self.entries {
            if reader.answer(question, &self.handed, builder)? != *answer {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// `FileStates.among`: `states` of the classes in `names`, each class's
/// ivars sorted by name.
pub fn among(
    states: &[(String, ClassState)],
    names: &BTreeSet<String>,
) -> Vec<(String, ClassState)> {
    let mut found: Vec<(String, ClassState)> = states
        .iter()
        .filter(|(name, _)| names.contains(name.trim_start_matches("::")))
        .map(|(name, ivars)| {
            let mut ivars = ivars.clone();
            ivars.sort_by(|a, b| a.0.cmp(&b.0));
            (name.clone(), ivars)
        })
        .collect();
    found.sort_by(|a, b| a.0.cmp(&b.0));
    found
}
