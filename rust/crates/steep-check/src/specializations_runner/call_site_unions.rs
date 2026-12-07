//! `CallSiteUnions::Reader`: the arguments every call of a method passes,
//! read where the call is made. A call inside the body of another method is
//! read under each set of arguments THAT method is called with, where all of
//! them are known.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use super::{affected_paths, push_unique, Checked, Runner};
use crate::arguments::Arguments;
use crate::builder::Builder;
use crate::construction::CallKind;
use crate::local_assignments::{expression_begin, expression_end};

/// A call of a method, as `CallSiteUnions.sites` lists it: where it is, and
/// what it passes under the declarations.
#[derive(Clone)]
struct Site {
    file: usize,
    node: *const Tree,
    arguments: Option<Arguments>,
}

/// A body's file checked under one set of its arguments, or `None` where
/// the check failed.
type BodyCheck = ((String, Arguments), Option<Checked>);

pub(super) struct SiteReader<'r> {
    /// Each file's check under the declarations.
    typings: &'r [Checked],
    callees: &'r [(usize, BTreeSet<String>)],
    sites: RefCell<HashMap<usize, Vec<(String, Site)>>>,
    arguments: RefCell<HashMap<String, Option<Vec<Arguments>>>>,
    selves: RefCell<HashMap<String, Vec<Option<TypeId>>>>,
    framed: RefCell<HashMap<String, bool>>,
    checks: RefCell<Vec<BodyCheck>>,
    /// Whether the store its checks read may demand an exit.
    demands: bool,
}

/// The method name and separator of a key, which every namesake shares.
fn name_of(key: &str) -> &str {
    let at = key.rfind(['.', '#']).unwrap_or(0);
    &key[at..]
}

/// `names_of`: an `initialize` runs where its class is built, as well as
/// where a `super` reaches it.
fn names_of(key: &str) -> Vec<String> {
    match key.strip_suffix("#initialize") {
        Some(class) => vec![key.to_string(), format!("{class}.new")],
        None => vec![key.to_string()],
    }
}

impl<'r> SiteReader<'r> {
    pub(super) fn new(
        typings: &'r [Checked],
        callees: &'r [(usize, BTreeSet<String>)],
        demands: bool,
    ) -> SiteReader<'r> {
        SiteReader {
            typings,
            callees,
            sites: RefCell::new(HashMap::new()),
            arguments: RefCell::new(HashMap::new()),
            selves: RefCell::new(HashMap::new()),
            framed: RefCell::new(HashMap::new()),
            checks: RefCell::new(Vec::new()),
            demands,
        }
    }

    /// `framed?`: whether the call at `node` in `file` is made inside a
    /// method every call of which is read here, each with arguments its body
    /// is re-checked under (`specialized`), and made outside any method or
    /// inside one that is itself framed.
    pub(super) fn framed<'a>(
        &self,
        runner: &Runner<'_, 'a>,
        builder: &mut Builder<'a>,
        file: usize,
        node: *const Tree,
        specialized: &dyn Fn(&mut Builder<'a>, &str, &Arguments) -> bool,
    ) -> Res<bool> {
        let Some(key) = enclosing_key(runner, file, node) else {
            return Ok(false);
        };
        self.framed_key(runner, builder, &key, specialized)
    }

    /// `selves`: the `self` every call of `key` runs its body on, or `None`
    /// where one is not known.
    #[allow(dead_code)]
    pub(super) fn selves<'a>(
        &self,
        runner: &Runner<'_, 'a>,
        builder: &mut Builder<'a>,
        key: &str,
    ) -> Res<Option<Vec<TypeId>>> {
        if self.arguments_of(runner, builder, key)?.is_none() {
            return Ok(None);
        }
        let selves = self.selves.borrow().get(key).cloned().unwrap_or_default();
        let mut unique = Vec::new();
        for ty in selves {
            let Some(ty) = ty else { return Ok(None) };
            if !unique.contains(&ty) {
                unique.push(ty);
            }
        }
        Ok(Some(unique))
    }

    fn framed_key<'a>(
        &self,
        runner: &Runner<'_, 'a>,
        builder: &mut Builder<'a>,
        key: &str,
        specialized: &dyn Fn(&mut Builder<'a>, &str, &Arguments) -> bool,
    ) -> Res<bool> {
        if let Some(&known) = self.framed.borrow().get(key) {
            return Ok(known);
        }
        self.framed.borrow_mut().insert(key.to_string(), false);
        let framed = self.framed_calls(runner, builder, key, specialized)?;
        self.framed.borrow_mut().insert(key.to_string(), framed);
        Ok(framed)
    }

    fn framed_calls<'a>(
        &self,
        runner: &Runner<'_, 'a>,
        builder: &mut Builder<'a>,
        key: &str,
        specialized: &dyn Fn(&mut Builder<'a>, &str, &Arguments) -> bool,
    ) -> Res<bool> {
        let Some(calls) = self.arguments_of(runner, builder, key)? else {
            return Ok(false);
        };
        if !calls
            .iter()
            .all(|arguments| specialized(builder, key, arguments))
        {
            return Ok(false);
        }
        for (site, _) in self.namesake_sites(runner, builder, key)? {
            if let Some(outer) = enclosing_key(runner, site.file, site.node) {
                if !self.framed_key(runner, builder, &outer, specialized)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// `arguments_of`: `None` while `key` is being read, so a call reached
    /// again through itself is read under the declarations instead, and for
    /// a method nothing in the source calls.
    fn arguments_of<'a>(
        &self,
        runner: &Runner<'_, 'a>,
        builder: &mut Builder<'a>,
        key: &str,
    ) -> Res<Option<Vec<Arguments>>> {
        if let Some(known) = self.arguments.borrow().get(key) {
            return Ok(known.clone());
        }
        self.arguments.borrow_mut().insert(key.to_string(), None);
        let mut selves: Vec<Option<TypeId>> = Vec::new();
        let mut read: Vec<Arguments> = Vec::new();
        let names = names_of(key);
        for (site, own) in self.namesake_sites(runner, builder, key)? {
            // SAFETY: a node of a source the run keeps.
            let node = unsafe { &*site.node };
            let enclosing = enclosing_key(runner, site.file, site.node);
            let outer = match &enclosing {
                Some(enclosing) => self.arguments_of(runner, builder, enclosing)?,
                None => None,
            };
            let (Some(enclosing), Some(outer)) = (enclosing, outer) else {
                if !own {
                    continue;
                }
                let checked = &self.typings[site.file];
                selves
                    .push(runner.with_construction(builder, checked, |c| Ok(c.callee_self(node)))?);
                match site.arguments {
                    Some(arguments) => {
                        push_unique(&mut read, arguments);
                    }
                    None => return Ok(None),
                }
                continue;
            };
            for each in outer {
                self.check(runner, builder, &enclosing, &each)?;
                let checks = self.checks.borrow();
                let Some(checked) = checks
                    .iter()
                    .find(|(at, _)| at.0 == enclosing && at.1 == each)
                    .and_then(|(_, checked)| checked.as_ref())
                else {
                    continue;
                };
                let call = checked.typing.borrow().call_of(node).cloned();
                if call
                    .as_ref()
                    .is_some_and(|call| call.kind == CallKind::Untyped)
                {
                    continue;
                }
                let ran = match &call {
                    Some(call) => {
                        runner.with_construction(builder, checked, |c| c.runs_at(node, call))?
                    }
                    None => None,
                };
                let runs_here = match ran {
                    Some(ran) => ran.iter().any(|(ran, _)| names.contains(ran)),
                    None => own,
                };
                if !runs_here {
                    continue;
                }
                selves
                    .push(runner.with_construction(builder, checked, |c| Ok(c.callee_self(node)))?);
                let Some(call) = call else { return Ok(None) };
                match runner
                    .with_construction(builder, checked, |c| c.recorded_arguments(node, &call))?
                {
                    Some(arguments) => {
                        push_unique(&mut read, arguments);
                    }
                    None => return Ok(None),
                }
            }
        }
        self.selves.borrow_mut().insert(key.to_string(), selves);
        if !read.is_empty() {
            self.arguments
                .borrow_mut()
                .insert(key.to_string(), Some(read.clone()));
            return Ok(Some(read));
        }
        Ok(None)
    }

    /// The runner's `body_checker`: the file of `key` checked with its body
    /// under `arguments`, once per pair.
    fn check<'a>(
        &self,
        runner: &Runner<'_, 'a>,
        builder: &mut Builder<'a>,
        key: &str,
        arguments: &Arguments,
    ) -> Res<()> {
        let known = self
            .checks
            .borrow()
            .iter()
            .any(|(at, _)| at.0 == key && at.1 == *arguments);
        if known {
            return Ok(());
        }
        let (file, def_node) = runner.definition(key).ok_or("a definition")?;
        // SAFETY: a node of a source the run keeps.
        let def_node = unsafe { &*def_node };
        let node_key = runner.node_key(file, def_node, key);
        let with = runner.with_defaults(builder, key, arguments, def_node);
        let (checked, read) = runner.check(
            builder,
            file,
            false,
            self.demands,
            vec![(node_key, with, arguments.clone())],
            |_, _| Ok(()),
        )?;
        let checked = read.map(|()| checked);
        self.checks
            .borrow_mut()
            .push(((key.to_string(), arguments.clone()), checked));
        Ok(())
    }

    /// Each call of `key` and of every method named as it is, with whether
    /// the call is of `key` itself.
    fn namesake_sites<'a>(
        &self,
        runner: &Runner<'_, 'a>,
        builder: &mut Builder<'a>,
        key: &str,
    ) -> Res<Vec<(Site, bool)>> {
        let name = name_of(key);
        let namesakes: Vec<String> = {
            let definitions = runner.definitions.borrow();
            let found: Vec<String> = definitions
                .iter()
                .filter(|(known, _)| name_of(known) == name)
                .map(|(known, _)| known.clone())
                .collect();
            if found.is_empty() {
                vec![key.to_string()]
            } else {
                found
            }
        };
        let mut sites = Vec::new();
        for namesake in namesakes {
            for name in names_of(&namesake) {
                for site in self.sites_named(runner, builder, &name)? {
                    sites.push((site, namesake == key));
                }
            }
        }
        Ok(sites)
    }

    /// `CallSiteUnions.sites`: every call of `key`, in the files that call
    /// it, read off each file's check under the declarations.
    fn sites_named<'a>(
        &self,
        runner: &Runner<'_, 'a>,
        builder: &mut Builder<'a>,
        key: &str,
    ) -> Res<Vec<Site>> {
        let keys = BTreeSet::from([key.to_string()]);
        let mut found = Vec::new();
        for file in affected_paths(self.callees, &keys) {
            if !self.sites.borrow().contains_key(&file) {
                let checked = &self.typings[file];
                let read =
                    runner.with_construction(builder, checked, |c| c.each_call_site(true))?;
                let sites = read
                    .into_iter()
                    .map(|site| {
                        (
                            site.key,
                            Site {
                                file,
                                node: site.node,
                                arguments: site.arguments,
                            },
                        )
                    })
                    .collect();
                self.sites.borrow_mut().insert(file, sites);
            }
            let sites = self.sites.borrow();
            found.extend(
                sites[&file]
                    .iter()
                    .filter(|(known, _)| known == key)
                    .map(|(_, site)| site.clone()),
            );
        }
        Ok(found)
    }
}

/// `Collector.enclosing`: the innermost method of `file` whose `def` holds
/// `node`.
fn enclosing_key(runner: &Runner<'_, '_>, file: usize, node: *const Tree) -> Option<String> {
    // SAFETY: a node of a source the run keeps.
    let node = unsafe { &*node };
    let begin = expression_begin(node)?;
    let end = expression_end(node)?;
    let definitions = runner.definitions.borrow();
    let mut best: Option<(&String, u32)> = None;
    for (key, (at, def_node)) in definitions.iter() {
        if *at != file {
            continue;
        }
        // SAFETY: a node of a source the run keeps.
        let def_node = unsafe { &**def_node };
        let (Some(def_begin), Some(def_end)) =
            (expression_begin(def_node), expression_end(def_node))
        else {
            continue;
        };
        if def_begin <= begin && end <= def_end {
            let size = def_end - def_begin;
            if best.is_none_or(|(_, known)| size < known) {
                best = Some((key, size));
            }
        }
    }
    best.map(|(key, _)| key.clone())
}
