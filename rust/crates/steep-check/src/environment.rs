//! `SignatureService#update`: the environment of a target's signature files,
//! or the diagnostics that keep it from loading.

use std::rc::Rc;

use steep_rbs::ast::{self, Signature};
use steep_rbs::definition::Entries;
use steep_rbs::loading::{self, Problem};
use steep_types::Types;

use crate::differential;

pub struct File<'f> {
    pub path: &'f str,
    /// The name a syntax error calls it by.
    pub name: &'f str,
    pub text: &'f str,
    /// Whether it is the project's, not a library's: what a library's file
    /// raises on its own is not reported.
    pub project: bool,
}

/// The `files` in load order, with their type names resolved.
pub fn load(files: &[File], types: &mut Types) -> Result<(Vec<Signature>, Entries), Vec<Problem>> {
    let syntax: Vec<Problem> = files
        .iter()
        .filter(|file| file.project)
        .filter_map(|file| {
            let (location, message) = loading::syntax_error(file.text, file.name)?;
            let buffer: Rc<str> = Rc::from(file.path);
            Some(Problem::error(
                Some(&buffer),
                location,
                "RBS::SyntaxError",
                message,
            ))
        })
        .collect();
    failing(syntax)?;

    let mut parsed = Vec::with_capacity(files.len());
    for file in files {
        let signature = ast::read_buffer(file.text, Some(file.path), types).map_err(|error| {
            let buffer: Rc<str> = Rc::from(file.path);
            let message = error.to_string();
            vec![Problem::error(
                Some(&buffer),
                loading::NOWHERE,
                "RBS::SyntaxError",
                message,
            )]
        })?;
        parsed.push(signature);
    }
    let flagged: Vec<(&Signature, bool)> = parsed
        .iter()
        .zip(files)
        .map(|(signature, file)| (signature, file.project))
        .collect();
    failing(loading::environment_errors(&flagged, types))?;

    let (resolved, entries) = differential::environment_from(&parsed, types);
    let every: Vec<&Signature> = resolved.iter().collect();
    failing(loading::ancestor_errors(&every, &entries, types))?;
    Ok((resolved, entries))
}

fn failing(problems: Vec<Problem>) -> Result<(), Vec<Problem>> {
    if problems.is_empty() {
        Ok(())
    } else {
        Err(problems)
    }
}
