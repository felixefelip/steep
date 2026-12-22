//! `Specializations::Reads`: the questions one check asked its store, each
//! with the answer it got, in the order first asked. Everything that
//! changes between generations reaches a check through the store, so a
//! later store answering each one the same way is a store under which the
//! check comes out the same.

use std::collections::BTreeSet;
use std::hash::{Hash, Hasher};
use std::rc::Rc;
use steep_types::collections::HashMap;

use indexmap::IndexSet;

use steep_rbs::definition::Res;
use steep_types::TypeId;

use super::{Exit, Reader, Value};
use crate::arguments::Arguments;
use crate::builder::Builder;
use crate::type_env::ClassState;
use crate::types::Steep;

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
    Kept(super::KeptKey),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    Bool(bool),
    Type(Option<TypeId>),
    Types(Option<Vec<TypeId>>),
    Exit(Option<Box<Exit>>),
    States(Vec<(String, ClassState)>),
    Keys(Option<Vec<String>>),
    Kept(super::Kept),
}

impl Answer {
    /// The answer with each type replaced by the one Steep's `==` holds it
    /// equal to: an object state's origin does not count.
    fn keyed(&self, steep: &mut Steep) -> Answer {
        let mut key = |ty: TypeId| steep.equality_key(ty);
        let mut values = |list: &[(String, Value)]| -> Vec<(String, Value)> {
            list.iter()
                .map(|(name, value)| match *value {
                    Value::Type(ty) => (name.clone(), Value::Type(key(ty))),
                    Value::Unrepresentable => (name.clone(), Value::Unrepresentable),
                })
                .collect()
        };
        match self {
            Answer::Type(ty) => Answer::Type(ty.map(&mut key)),
            Answer::Types(types) => Answer::Types(
                types
                    .as_ref()
                    .map(|types| types.iter().copied().map(&mut key).collect()),
            ),
            Answer::Exit(Some(exit)) => Answer::Exit(Some(Box::new(Exit {
                ivars: values(&exit.ivars),
                classes: exit
                    .classes
                    .iter()
                    .map(|(class, ivars)| (class.clone(), values(ivars)))
                    .collect(),
                params: values(&exit.params),
                keeps_self: exit.keeps_self,
                name_error: exit.name_error.clone(),
            }))),
            Answer::States(states) => Answer::States(
                states
                    .iter()
                    .map(|(class, ivars)| {
                        (
                            class.clone(),
                            ivars
                                .iter()
                                .map(|(name, ty)| (name.clone(), key(*ty)))
                                .collect(),
                        )
                    })
                    .collect(),
            ),
            other => other.clone(),
        }
    }
}

/// A question with one answer it got, hashed by the question alone.
#[derive(Clone, PartialEq, Eq)]
struct Asked {
    question: Question,
    answer: Answer,
}

impl Hash for Asked {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.question.hash(state);
    }
}

#[derive(Default)]
pub struct Reads {
    asked: IndexSet<Asked>,
    handed: HashMap<String, Arguments>,
}

impl Reads {
    pub fn record(&mut self, question: Question, answer: Answer) {
        self.asked.insert(Asked { question, answer });
    }

    pub fn hand(&mut self, argument_key: &str, arguments: &Arguments) {
        self.handed
            .entry(argument_key.to_string())
            .or_insert_with(|| arguments.clone());
    }

    /// `merge`: `other`'s questions recorded as asked here too.
    pub fn merge(&mut self, other: &Reads) {
        for asked in &other.asked {
            if !self.asked.contains(asked) {
                self.asked.insert(asked.clone());
            }
        }
        for (argument_key, arguments) in &other.handed {
            self.hand(argument_key, arguments);
        }
    }

    pub fn is_empty(&self) -> bool {
        self.asked.is_empty()
    }

    /// These reads for a check the run keeps, without the room they grew
    /// with.
    pub fn kept(mut self) -> Rc<Reads> {
        self.asked.shrink_to_fit();
        self.handed.shrink_to_fit();
        Rc::new(self)
    }

    /// `same?`: whether `reader` answers every question as it was answered.
    pub fn same(&self, reader: &Reader, builder: &mut Builder<'_>) -> Res<bool> {
        for Asked { question, answer } in &self.asked {
            let now = reader.answer(question, &self.handed, builder)?;
            if now != *answer {
                let steep = &mut builder.factory.steep;
                if now.keyed(steep) != answer.keyed(steep) {
                    return Ok(false);
                }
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
