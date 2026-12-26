//! `Specializations::Evals::Folds` and `Assumed`: whether each string eval
//! folded, at every call site a run read it under, into a chunk that runs
//! nothing but definitions, and which evals a run takes as folded while it
//! checks.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use steep_types::collections::HashSet;

use steep_syntax::Tree;

use crate::constructor_bindings::SourceText;
use crate::postconditions::Raw;
use crate::project::clean;
use crate::yaml_read;

/// `Evals::SCHEMA_VERSION`.
pub const SCHEMA_VERSION: i64 = 4;

/// `Evals::DEFAULT_OUTPUT_PATH`.
const SIDECAR_PATH: &str = "sig/generated/.steep_string_evals.yml";

/// `ClassMemoAnalyzer::STRING_EVALS`.
const STRING_EVALS: &[&str] = &[
    "eval",
    "instance_eval",
    "class_eval",
    "module_eval",
    "class_exec",
];

/// `Assumed`: the evals taken as folded (`None` for every one) less the ones
/// dropped, and the ones asked about.
#[derive(Debug)]
pub struct Assumed {
    folded: Option<BTreeSet<String>>,
    dropped: BTreeSet<String>,
    consulted: RefCell<BTreeSet<String>>,
}

/// What `Assumed#state` compares: the evals taken and the ones dropped.
pub type AssumedState = (Option<BTreeSet<String>>, BTreeSet<String>);

/// No eval taken as folded.
impl Default for Assumed {
    fn default() -> Assumed {
        Assumed::new(BTreeSet::new())
    }
}

impl Assumed {
    pub fn all() -> Assumed {
        Assumed {
            folded: None,
            dropped: BTreeSet::new(),
            consulted: RefCell::default(),
        }
    }

    pub fn new(folded: BTreeSet<String>) -> Assumed {
        Assumed {
            folded: Some(folded),
            dropped: BTreeSet::new(),
            consulted: RefCell::default(),
        }
    }

    /// `include?`: whether `site` is taken as folded, remembering it was
    /// asked.
    pub fn contains(&self, site: &str) -> bool {
        self.consulted.borrow_mut().insert(site.to_string());
        self.taken(site)
    }

    pub fn state(&self) -> AssumedState {
        (self.folded.clone(), self.dropped.clone())
    }

    /// `next_from`: what to take next from a run's folds, `None` when they
    /// agree with this. An eval that folded although taken as unfolded is
    /// taken as folded before any is dropped.
    pub fn next_from(&self, folded: &BTreeSet<String>) -> Option<Assumed> {
        let consulted = self.consulted.borrow();
        let gained: BTreeSet<String> = consulted
            .iter()
            .filter(|site| !self.taken(site) && folded.contains(*site))
            .cloned()
            .collect();
        if !gained.is_empty() {
            return Some(Assumed {
                folded: self
                    .folded
                    .as_ref()
                    .map(|taken| taken.union(&gained).cloned().collect()),
                dropped: self.dropped.difference(&gained).cloned().collect(),
                consulted: RefCell::default(),
            });
        }
        let lost: BTreeSet<String> = consulted
            .iter()
            .filter(|site| self.taken(site) && !folded.contains(*site))
            .cloned()
            .collect();
        (!lost.is_empty()).then(|| Assumed {
            folded: self.folded.clone(),
            dropped: self.dropped.union(&lost).cloned().collect(),
            consulted: RefCell::default(),
        })
    }

    fn taken(&self, site: &str) -> bool {
        self.folded
            .as_ref()
            .is_none_or(|folded| folded.contains(site))
            && !self.dropped.contains(site)
    }
}

impl From<HashSet<String>> for Assumed {
    fn from(folded: HashSet<String>) -> Assumed {
        Assumed::new(folded.into_iter().collect())
    }
}

/// `Folds`: by the eval's site, whether every chunk it wrote only defines.
#[derive(Debug, Default, Clone, PartialEq)]
pub struct Folds {
    folds: BTreeMap<String, bool>,
}

impl Folds {
    /// `record` of an eval's chunk, `None` for a hole.
    pub fn record(&mut self, source: &SourceText, node: &Tree, chunk: Option<&str>) {
        let folded = chunk.is_some_and(defines_only);
        let entry = self.folds.entry(source.eval_site(node)).or_insert(true);
        *entry = *entry && folded;
    }

    /// `unread`: a frame a call site does not read; every eval its body
    /// makes is not placed.
    pub fn unread(&mut self, source: &SourceText, node: &Tree) {
        if node.kind == "send"
            && crate::construction::sym(node.children.get(1))
                .is_some_and(|name| STRING_EVALS.contains(&name.as_str()))
        {
            self.folds.insert(source.eval_site(node), false);
        }
        for child in &node.children {
            if let steep_syntax::Child::Node(child) = child {
                self.unread(source, child);
            }
        }
    }

    pub fn folded(&self) -> BTreeSet<String> {
        self.folds
            .iter()
            .filter(|(_, folded)| **folded)
            .map(|(site, _)| site.clone())
            .collect()
    }

    /// One run's folds over several targets: an eval folds where it folded
    /// in each.
    pub fn absorb(&mut self, other: Folds) {
        for (site, folded) in other.folds {
            let entry = self.folds.entry(site).or_insert(true);
            *entry = *entry && folded;
        }
    }

    /// `sites`: the folded evals, relative to `base_dir`, sorted.
    pub fn sites(&self, base_dir: &str) -> Vec<String> {
        let prefix = format!("{}/", base_dir.trim_end_matches('/'));
        let mut sites: Vec<String> = self
            .folded()
            .into_iter()
            .map(|site| match site.strip_prefix(&prefix) {
                Some(relative) => relative.to_string(),
                None => site,
            })
            .collect();
        sites.sort();
        sites
    }
}

/// `Folds.read`: the evals the last run folded, `None` where no sidecar of
/// this version says.
pub fn read(base_dir: &Path) -> Option<HashSet<String>> {
    let raw = yaml_read::load(&std::fs::read(base_dir.join(SIDECAR_PATH)).ok()?)?;
    let (Raw::Int(SCHEMA_VERSION), Raw::Array(sites)) = (raw.get("version"), raw.get("folded"))
    else {
        return None;
    };
    let absolute = |site: &Raw| {
        let site = site.str()?;
        let (path, text) = site.split_once(':').unwrap_or((site, ""));
        let path = base_dir.join(path);
        Some(format!("{}:{text}", clean(&path.to_string_lossy())))
    };
    Some(sites.iter().filter_map(absolute).collect())
}

/// `Folds.defines_only?`: a chunk that runs nothing but definitions.
fn defines_only(source: &str) -> bool {
    match steep_syntax::parse(source.as_bytes(), "(eval)") {
        Ok(tree) => crate::constructor_bindings::helpers::code(tree.as_ref(), &[], &|_, _| {
            vec![String::new()]
        })
        .is_none(),
        Err(_) => false,
    }
}
