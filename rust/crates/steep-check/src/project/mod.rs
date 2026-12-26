//! What `steep check` reads from a project before it type checks anything:
//! the Steepfile's targets, the signature files each one's environment loads,
//! the sources it checks, and the sources the project's registries read.

mod gems;
mod pattern;
mod signatures;
mod steepfile;

use std::fs;
use std::path::Path;

use steep_types::collections::HashSet;

use crate::evals_folds;
use gems::Gems;
pub(crate) use pattern::clean;
use steepfile::{Severities, Steepfile};

pub const STEEPFILE: &str = "Steepfile";
const ERB_CONVENTION: &str = "STEEP_ERB_CONVENTION";
const MODULE_CONVENTION: &str = "STEEP_MODULE_CONVENTION";

#[derive(Debug, Default)]
pub struct Project {
    pub targets: Vec<Target>,
    /// The sources the project's registries read, relative to it.
    pub registry_sources: Vec<String>,
    /// The ones the literal method registry reads.
    pub literal_sources: Vec<String>,
    /// The string evals the last run folded, `None` where no run recorded
    /// any: a specializations run then starts taking every one as folded.
    pub folded: Option<HashSet<String>>,
    /// `STEEP_ERB_CONVENTION` and `STEEP_MODULE_CONVENTION`.
    pub erb_convention: bool,
    pub module_convention: bool,
}

#[derive(Debug, Default)]
pub struct Target {
    pub name: String,
    pub underscore_casts: bool,
    pub implicitly_returns_nil: bool,
    /// The files of its environment, in the order it loads them.
    pub signatures: Vec<String>,
    /// The project's signatures among `signatures`.
    pub project: HashSet<String>,
    /// The signatures the target validates.
    pub own: Vec<String>,
    /// The sources it checks, relative to the project.
    pub sources: Vec<String>,
    pub severities: Severities,
}

impl Project {
    /// The project in `base_dir`, an absolute path. `patterns` narrow what is
    /// checked, as `steep check <patterns>` does.
    pub fn load(base_dir: &Path, patterns: &[String]) -> Result<Project, String> {
        let file = match fs::read(base_dir.join(STEEPFILE)) {
            Ok(source) => steepfile::read(&source, STEEPFILE)?,
            Err(_) => steepfile::missing(),
        };
        let gems = Gems::installed(base_dir)?;
        let targets: Result<Vec<Target>, String> = (0..file.targets.len())
            .map(|index| target(base_dir, &file, index, patterns, &gems))
            .collect();

        let mut project = Project {
            targets: targets?,
            folded: evals_folds::read(base_dir),
            erb_convention: enabled(&file, ERB_CONVENTION),
            module_convention: enabled(&file, MODULE_CONVENTION),
            ..Project::default()
        };
        let mut seen = HashSet::default();
        for target in &file.targets {
            let mut paths = target.sources.paths(base_dir, &[]);
            paths.extend(target.signatures.paths(base_dir, &[]));
            let mut listed = HashSet::default();
            paths.retain(|path| listed.insert(path.clone()));
            let literal = paths
                .iter()
                .filter(|path| target.sources.matches(path) && !path.ends_with(".erb"));
            project.literal_sources.extend(literal.cloned());
            let new = paths.into_iter().filter(|path| seen.insert(path.clone()));
            project.registry_sources.extend(new);
        }
        Ok(project)
    }

    /// The project as `scripts/steep_project.rb` writes the one Steep reads.
    pub fn canon(&self) -> String {
        let flag = |value| u8::from(value);
        let mut out = String::new();
        let mut line = |tag: &str, rest: &str| out.push_str(&format!("{tag} {rest}\n"));
        for (name, set) in [
            (ERB_CONVENTION, self.erb_convention),
            (MODULE_CONVENTION, self.module_convention),
        ] {
            if set {
                line("X", name);
            }
        }
        for target in &self.targets {
            let casts = flag(target.underscore_casts);
            let returns_nil = flag(target.implicitly_returns_nil);
            line("T", &format!("{} {casts} {returns_nil}", target.name));
            for path in &target.signatures {
                let project = target.project.contains(path);
                line(if project { "TP" } else { "TS" }, path);
            }
            target.own.iter().for_each(|path| line("TG", path));
            target.sources.iter().for_each(|path| line("TC", path));
            for (diagnostic, severity) in &target.severities {
                let severity = severity.as_deref().unwrap_or("-");
                line("TD", &format!("{diagnostic} {severity}"));
            }
        }
        self.registry_sources
            .iter()
            .for_each(|path| line("F", path));
        self.literal_sources
            .iter()
            .for_each(|path| line("RF", path));
        match &self.folded {
            Some(folded) => {
                let mut folded: Vec<&String> = folded.iter().collect();
                folded.sort();
                folded.iter().for_each(|site| line("BE", site));
            }
            None => out.push_str("BA\n"),
        }
        out
    }
}

fn target(
    base_dir: &Path,
    file: &Steepfile,
    index: usize,
    patterns: &[String],
    gems: &Gems,
) -> Result<Target, String> {
    let target = &file.targets[index];
    let absolute = |path: &str| clean(&format!("{}/{path}", base_dir.display()));
    let mut seen = HashSet::default();
    let mut signatures = Vec::new();
    let libraries = target.libraries.as_ref().unwrap_or(&file.libraries);
    for path in signatures::files(base_dir, libraries, gems)? {
        let path = clean(&path.to_string_lossy());
        if seen.insert(path.clone()) {
            signatures.push(path);
        }
    }
    let mut project = HashSet::default();
    // `TypeCheckService#update_signature`: every target's signatures, in
    // target order, but those of the other `unreferenced!` ones.
    for (other_index, other) in file.targets.iter().enumerate() {
        if other_index != index && other.unreferenced {
            continue;
        }
        for path in other.signatures.paths(base_dir, &[]) {
            let path = absolute(&path);
            if seen.insert(path.clone()) {
                signatures.push(path.clone());
                project.insert(path);
            }
        }
    }

    let mut own = target.signatures.paths(base_dir, patterns);
    own.retain(|path| first(file, |t| t.signatures.matches(path)) == Some(index));
    let mut sources = target.sources.paths(base_dir, patterns);
    sources.retain(|path| first(file, |t| t.sources.matches(path)) == Some(index));
    Ok(Target {
        name: target.name.clone(),
        underscore_casts: target.underscore_casts,
        implicitly_returns_nil: target.implicitly_returns_nil,
        signatures,
        project,
        own: own.iter().map(|path| absolute(path)).collect(),
        sources,
        severities: target.severities.clone(),
    })
}

fn first(file: &Steepfile, matches: impl Fn(&steepfile::Target) -> bool) -> Option<usize> {
    file.targets.iter().position(matches)
}

fn enabled(file: &Steepfile, name: &str) -> bool {
    match file.env.get(name) {
        Some(value) => value.is_some(),
        None => std::env::var_os(name).is_some(),
    }
}
