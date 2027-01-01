//! `CallSiteUnions::Reader`: the arguments every call of a method passes,
//! read where the call is made. A call inside the body of another method is
//! read under each set of arguments THAT method is called with, where all of
//! them are known.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;
use steep_types::collections::HashMap;

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use super::harvested_methods::Definitions;
use super::{affected_paths, push_unique, Checked, Runner};
use crate::arguments::Arguments;
use crate::builder::Builder;
use crate::construction::CallKind;
use crate::local_assignments::{expression_begin, expression_end};
use crate::specializations::Reader;

/// A call of a method, as `CallSiteUnions.sites` lists it: where it is, and
/// what it passes under the declarations.
#[derive(Clone)]
struct Site {
    file: usize,
    node: *const Tree,
    arguments: Option<Arguments>,
}

/// The `self` a call runs a body on, where it is known, and its arguments.
type Call = (Option<TypeId>, Arguments);

/// A body's file checked under one set of its arguments, or `None` where
/// the check failed.
type BodyCheck = ((String, Arguments), Option<Checked>);

pub(super) struct SiteReader<'r> {
    /// Each file's check under the declarations, `None` where it failed:
    /// `collect`'s, or checked when first read.
    typings: RefCell<HashMap<usize, Option<Rc<Checked>>>>,
    callees: &'r [(usize, BTreeSet<String>)],
    /// The run's definitions when the reader was made, without the methods
    /// a later harvest finds.
    definitions: Definitions,
    sites: RefCell<HashMap<usize, Vec<(String, Site)>>>,
    arguments: RefCell<HashMap<String, Option<Vec<Arguments>>>>,
    selves: RefCell<HashMap<String, Vec<Option<TypeId>>>>,
    calls: RefCell<HashMap<String, Vec<Call>>>,
    framed: RefCell<HashMap<String, bool>>,
    checks: RefCell<Vec<BodyCheck>>,
    /// Whether the store its checks read may demand an exit.
    demands: bool,
    /// Whether each body is read on the `self` its call runs it on, which
    /// a call's own arguments leave out where the body does not observe it.
    on_selves: bool,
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
    fn definition(&self, key: &str) -> Option<(usize, *const Tree)> {
        self.definitions
            .iter()
            .find(|(known, _)| known == key)
            .map(|(_, at)| *at)
    }

    pub(super) fn new(
        typings: &[Rc<Checked>],
        callees: &'r [(usize, BTreeSet<String>)],
        definitions: Definitions,
        demands: bool,
    ) -> SiteReader<'r> {
        SiteReader {
            definitions,
            typings: RefCell::new(
                typings
                    .iter()
                    .enumerate()
                    .map(|(file, checked)| (file, Some(checked.clone())))
                    .collect(),
            ),
            callees,
            sites: RefCell::new(HashMap::default()),
            arguments: RefCell::new(HashMap::default()),
            selves: RefCell::new(HashMap::default()),
            calls: RefCell::new(HashMap::default()),
            framed: RefCell::new(HashMap::default()),
            checks: RefCell::new(Vec::new()),
            demands,
            on_selves: false,
        }
    }

    pub(super) fn on_selves(self) -> SiteReader<'r> {
        SiteReader {
            on_selves: true,
            ..self
        }
    }

    /// `union`: what every call of `key` returned, `None` where one is not
    /// known or answers its receiver.
    pub(super) fn union<'a>(
        &self,
        runner: &Runner<'_, 'a>,
        builder: &mut Builder<'a>,
        store: &Reader,
        key: &str,
    ) -> Res<Option<TypeId>> {
        let Some(arguments) = self.arguments_of(runner, builder, key)? else {
            return Ok(None);
        };
        let mut types = Vec::new();
        for each in arguments {
            let ty = match runner.call_return_type(builder, store, key, &each)? {
                Some(ty) => Some(ty),
                None => self.checked_return(runner, builder, key, &each)?,
            };
            match ty {
                Some(ty) if !builder.factory.steep.mentions_self(ty) => types.push(ty),
                _ => return Ok(None),
            }
        }
        Ok(Some(builder.factory.steep.union(&types)))
    }

    /// `checked_return`: what the body answers checked for `arguments`, for
    /// a call whose answer the run left out for being what the body
    /// answers anyway.
    fn checked_return<'a>(
        &self,
        runner: &Runner<'_, 'a>,
        builder: &mut Builder<'a>,
        key: &str,
        arguments: &Arguments,
    ) -> Res<Option<TypeId>> {
        let Some((_, def_node)) = self.definition(key) else {
            return Ok(None);
        };
        let at = self.check(runner, builder, key, arguments)?;
        let checks = self.checks.borrow();
        let Some(checked) = checks[at].1.as_ref() else {
            return Ok(None);
        };
        // SAFETY: a node of a source the run keeps.
        let def_node = unsafe { &*def_node };
        runner.with_construction(builder, checked, |c| {
            Ok(runner.known_answer(c, def_node, key))
        })
    }

    /// `foreign_selves`: the `self`s every call of `key` runs its body on,
    /// as RBS, where they are not just the class `key` is defined in.
    pub(super) fn foreign_selves<'a>(
        &self,
        runner: &Runner<'_, 'a>,
        builder: &mut Builder<'a>,
        key: &str,
    ) -> Res<Option<Vec<String>>> {
        let Some((_, def_node)) = self.definition(key) else {
            return Ok(None);
        };
        // SAFETY: a node of a source the run keeps.
        let def_node = unsafe { &*def_node };
        let initialize = def_node.kind == "def"
            && crate::construction::sym(def_node.children.first()).as_deref() == Some("initialize");
        if initialize {
            return Ok(None);
        }
        let Some(selves) = self.selves(runner, builder, key)? else {
            return Ok(None);
        };
        let steep = &mut builder.factory.steep;
        let mut written: Vec<String> = selves
            .into_iter()
            .map(|ty| {
                let ty = super::rbs_writable(steep, ty);
                crate::type_text::to_s(steep, ty)
            })
            .collect();
        written.sort();
        let at = key.rfind(['.', '#']).unwrap_or(0);
        let owner = format!("::{}", &key[..at]);
        let own = if key[at..].starts_with('.') {
            format!("singleton({owner})")
        } else {
            owner
        };
        Ok((written != [own]).then_some(written))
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
        let Some(key) = enclosing_key(&self.definitions, file, node) else {
            return Ok(false);
        };
        self.framed_key(runner, builder, &key, specialized)
    }

    /// `selves`: the `self` every call of `key` runs its body on, or `None`
    /// where one is not known.
    fn selves<'a>(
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
            if let Some(outer) = enclosing_key(&self.definitions, site.file, site.node) {
                if !self.framed_key(runner, builder, &outer, specialized)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Every call of `key`, its arguments with the `self` it runs the body
    /// on, or `None` where one of the two is not known.
    pub(super) fn calls_of<'a>(
        &self,
        runner: &Runner<'_, 'a>,
        builder: &mut Builder<'a>,
        key: &str,
    ) -> Res<Option<Vec<Arguments>>> {
        if self.arguments_of(runner, builder, key)?.is_none() {
            return Ok(None);
        }
        let mut known = Vec::new();
        for (callee, arguments) in self.calls.borrow().get(key).into_iter().flatten() {
            if callee.is_none() {
                return Ok(None);
            }
            let steep = &mut builder.factory.steep;
            push_unique(&mut known, arguments.with_self(*callee), steep);
        }
        Ok(Some(known))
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
        let mut calls: Vec<Call> = Vec::new();
        let names = names_of(key);
        for (site, own) in self.namesake_sites(runner, builder, key)? {
            // SAFETY: a node of a source the run keeps.
            let node = unsafe { &*site.node };
            let enclosing = enclosing_key(&self.definitions, site.file, site.node);
            let outer = match &enclosing {
                Some(enclosing) if self.on_selves => self.calls_of(runner, builder, enclosing)?,
                Some(enclosing) => self.arguments_of(runner, builder, enclosing)?,
                None => None,
            };
            let (Some(enclosing), Some(outer)) = (enclosing, outer) else {
                if !own {
                    continue;
                }
                let checked = self.typing(runner, builder, site.file)?.ok_or("a typing")?;
                // SAFETY: a node of the source, or one its typing keeps.
                let node = unsafe { &*checked.typing.borrow().checked_call_node(node) };
                let callee =
                    runner.with_construction(builder, &checked, |c| Ok(c.callee_self(node)))?;
                selves.push(callee);
                match site.arguments {
                    Some(arguments) => {
                        calls.push((callee, arguments.clone()));
                        push_unique(&mut read, arguments, &mut builder.factory.steep);
                    }
                    None => return Ok(None),
                }
                continue;
            };
            let (_, body) = self.definition(&enclosing).ok_or("a definition")?;
            // SAFETY: a node of a source the run keeps.
            let body = unsafe { &*body };
            for each in outer {
                let at = self.check(runner, builder, &enclosing, &each)?;
                let checks = self.checks.borrow();
                let Some(checked) = checks[at].1.as_ref() else {
                    continue;
                };
                let written = node;
                // SAFETY: a node of the source, or one its typing keeps.
                let node = unsafe { &*checked.typing.borrow().checked_call_node(node) };
                if runner
                    .with_construction(builder, checked, |c| Ok(c.passes_over(body, written)))?
                {
                    continue;
                }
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
                let callee =
                    runner.with_construction(builder, checked, |c| Ok(c.callee_self(node)))?;
                selves.push(callee);
                let Some(call) = call else { return Ok(None) };
                match runner
                    .with_construction(builder, checked, |c| c.recorded_arguments(node, &call))?
                {
                    Some(arguments) => {
                        calls.push((callee, arguments.clone()));
                        push_unique(&mut read, arguments, &mut builder.factory.steep);
                    }
                    None => return Ok(None),
                }
            }
        }
        self.selves.borrow_mut().insert(key.to_string(), selves);
        self.calls.borrow_mut().insert(key.to_string(), calls);
        if !read.is_empty() {
            self.arguments
                .borrow_mut()
                .insert(key.to_string(), Some(read.clone()));
            return Ok(Some(read));
        }
        Ok(None)
    }

    /// `typings[path]`: the file's check under the declarations, made the
    /// first time it is read.
    pub(super) fn typing<'a>(
        &self,
        runner: &Runner<'_, 'a>,
        builder: &mut Builder<'a>,
        file: usize,
    ) -> Res<Option<Rc<Checked>>> {
        if let Some(known) = self.typings.borrow().get(&file) {
            return Ok(known.clone());
        }
        let (checked, read) = runner.check(
            builder,
            file,
            false,
            self.demands,
            Vec::new(),
            |c, checked| runner.outcome(c, checked, false).map(|_| ()),
        )?;
        let checked = read.map(|()| Rc::new(checked));
        self.typings.borrow_mut().insert(file, checked.clone());
        Ok(checked)
    }

    /// The runner's `body_checker`: the file of `key` checked with its body
    /// under `arguments`, once per pair.
    fn check<'a>(
        &self,
        runner: &Runner<'_, 'a>,
        builder: &mut Builder<'a>,
        key: &str,
        arguments: &Arguments,
    ) -> Res<usize> {
        let steep = &mut builder.factory.steep;
        let known = self
            .checks
            .borrow()
            .iter()
            .position(|(at, _)| at.0 == key && at.1.same(arguments, steep));
        if let Some(at) = known {
            return Ok(at);
        }
        let (file, def_node) = self.definition(key).ok_or("a definition")?;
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
            |c, checked| runner.outcome(c, checked, false).map(|_| ()),
        )?;
        let checked = read.map(|()| checked);
        let mut checks = self.checks.borrow_mut();
        checks.push(((key.to_string(), arguments.clone()), checked));
        Ok(checks.len() - 1)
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
            let found: Vec<String> = self
                .definitions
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
                let read = match self.typing(runner, builder, file)? {
                    Some(checked) => {
                        runner.with_construction(builder, &checked, |c| c.each_call_site(true))?
                    }
                    None => Vec::new(),
                };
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
fn enclosing_key(definitions: &Definitions, file: usize, node: *const Tree) -> Option<String> {
    // SAFETY: a node of a source the run keeps.
    let node = unsafe { &*node };
    let begin = expression_begin(node)?;
    let end = expression_end(node)?;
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
