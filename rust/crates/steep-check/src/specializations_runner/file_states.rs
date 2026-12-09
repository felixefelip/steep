//! `Specializations::FileStates`: the class states a file's top level starts
//! with, what the one file defining each class left it holding.

use std::collections::{BTreeMap, BTreeSet};

use indexmap::{IndexMap, IndexSet};

use crate::type_env::ClassState;

pub type States = BTreeMap<String, ClassState>;

/// `typing.top_level_states` with what the rest of the typing says of the
/// classes: what one check of a file read and left of them.
pub struct TopLevel {
    pub entered: States,
    pub left: States,
    pub loaded: States,
    pub observed: BTreeSet<String>,
    pub defined: IndexSet<String>,
    pub coded: IndexSet<String>,
}

#[derive(Default)]
pub struct FileStates {
    by_path: IndexMap<String, TopLevel>,
    rewritten_elsewhere: BTreeSet<String>,
}

/// `FileStates.among`: `states` of the classes in `names`.
fn among<'s>(states: &'s States, names: &BTreeSet<String>) -> BTreeMap<&'s str, &'s ClassState> {
    states
        .iter()
        .filter(|(name, _)| names.contains(name.trim_start_matches("::")))
        .map(|(name, ivars)| (name.as_str(), ivars))
        .collect()
}

/// `Hash#==` of two classes' ivars, which holds whatever order each was
/// written in.
pub fn same_ivars(left: Option<&ClassState>, right: Option<&ClassState>) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => {
            left.len() == right.len() && left.iter().all(|pair| right.contains(pair))
        }
        (left, right) => left.is_none() && right.is_none(),
    }
}

fn same_among(left: &BTreeMap<&str, &ClassState>, right: &BTreeMap<&str, &ClassState>) -> bool {
    left.len() == right.len()
        && left
            .iter()
            .all(|(name, &ivars)| same_ivars(Some(ivars), right.get(name).copied()))
}

impl FileStates {
    /// A check of only some of a file's bodies skips the ones no call
    /// specializes, which enter with the file's states too: the file stays
    /// recorded as entered by the last check that ran them all.
    pub fn record(&mut self, path: &str, mut top: TopLevel, whole: bool) {
        for (name, ivars) in &top.entered {
            if !same_ivars(top.left.get(name), Some(ivars)) {
                self.rewritten_elsewhere.insert(name.clone());
            }
        }
        if !whole {
            if let Some(last) = self.by_path.get(path) {
                top.entered = last.entered.clone();
                top.loaded = last.loaded.clone();
                top.observed.extend(last.observed.iter().cloned());
            }
        }
        self.by_path.insert(path.to_string(), top);
    }

    pub fn entering(&self) -> IndexMap<String, Vec<(String, ClassState)>> {
        let loaded = self.loaded();
        self.by_path
            .iter()
            .map(|(path, top)| {
                let states = loaded
                    .iter()
                    .filter(|(name, _)| !top.defined.contains(name))
                    .cloned()
                    .collect();
                (path.clone(), states)
            })
            .collect()
    }

    /// What the program's load leaves each class holding: what the one file
    /// defining it left it holding, where no other file's top level changes
    /// it. A file whose bodies of the class only define methods and mix in
    /// inert modules defines it only where no file runs code in it.
    pub fn loaded(&self) -> Vec<(String, ClassState)> {
        let mut definers: IndexMap<&str, Vec<&str>> = IndexMap::new();
        let mut coders: IndexMap<&str, Vec<&str>> = IndexMap::new();
        for (path, top) in &self.by_path {
            for name in &top.defined {
                definers.entry(name).or_default().push(path);
            }
            for name in &top.coded {
                coders.entry(name).or_default().push(path);
            }
        }
        definers
            .iter()
            .filter_map(|(&name, paths)| {
                let paths = coders.get(name).unwrap_or(paths);
                if paths.len() > 1 || self.rewritten_elsewhere.contains(name) {
                    return None;
                }
                let ivars = self.by_path[paths[0]].left.get(name)?;
                Some((name.to_string(), ivars.clone()))
            })
            .collect()
    }

    /// The files last checked entering, or with their methods starting,
    /// with other states than they would now, of the classes that check
    /// observed.
    pub fn stale_paths(&self) -> Vec<String> {
        let loaded: States = self.loaded().into_iter().collect();
        self.entering()
            .into_iter()
            .filter_map(|(path, states)| {
                let top = &self.by_path[&path];
                let states: States = states.into_iter().collect();
                let same = same_among(
                    &among(&top.entered, &top.observed),
                    &among(&states, &top.observed),
                ) && same_among(
                    &among(&top.loaded, &top.observed),
                    &among(&loaded, &top.observed),
                );
                (!same).then_some(path)
            })
            .collect()
    }
}
