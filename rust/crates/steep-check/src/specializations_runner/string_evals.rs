//! `Runner#harvest_evals`: what each call site of a code-writing method
//! writes there, read off one last check of its body under that call's
//! arguments, and whether each string eval it read folded (`Folds`).

use std::collections::BTreeSet;

use steep_rbs::definition::Res;
use steep_syntax::Tree;

use super::{Checked, Runner};
use crate::arguments::Arguments;
use crate::builder::Builder;
use crate::constructor_bindings::SourceText;
use crate::evals::{Chunk, Kind, SelfTarget};

/// What a walk resolves of one write it reaches.
enum Step {
    /// A write, its chunk, and its site where it is a string eval.
    Chunk(Option<Chunk>, Option<*const Tree>),
    /// A frame the call site does not decide runs.
    Unread(String),
    /// A frame entered, under the arguments the call hands it.
    Frame(String, Option<Box<(Arguments, Option<SelfTarget>)>>),
    /// A writer already read on this chain.
    Read,
}

impl<'a> Runner<'_, 'a> {
    /// `@writers`: `Evals.writers(sources)`.
    pub(super) fn find_writers(&self) {
        let mut definitions: Vec<(String, &Tree)> = Vec::new();
        for file in &self.files {
            let source = file.source;
            for (key, node) in crate::collector::definitions(source.tree, &source.annotations) {
                // SAFETY: a node of a source the run keeps.
                definitions.push((key, unsafe { &*node }));
            }
        }
        *self.writers.borrow_mut() = crate::evals::writers(&definitions, false);
    }

    /// `writers | @definers`: the methods whose call sites are located.
    pub(super) fn located_keys(&self) -> BTreeSet<String> {
        let mut keys = self.writers.borrow().clone();
        keys.extend(self.definers.borrow().iter().cloned());
        keys
    }

    /// `harvest_evals`: rounds, like `specialize`, of the writers' bodies
    /// under each set of arguments their call sites pass.
    pub(super) fn harvest_evals(&self, builder: &mut Builder<'a>) -> Res<()> {
        let writers = self.writers.borrow().clone();
        let writing: super::Locations = self
            .locations
            .borrow()
            .iter()
            .filter(|(key, _)| self.definition(key).is_some() && writers.contains(key))
            .cloned()
            .collect();
        if writing.is_empty() {
            return Ok(());
        }
        let tuples: Vec<(String, Vec<Arguments>)> = writing
            .iter()
            .map(|(key, by_arguments)| {
                let arguments = by_arguments.iter().map(|(a, _)| a.clone()).collect();
                (key.clone(), arguments)
            })
            .collect();
        for active in self.rounds(&tuples, &mut builder.factory.steep) {
            let typings = self.check_definitions(builder, &active)?;
            for (key, arguments) in &active {
                let Some((file, def_node)) = self.definition(key) else {
                    continue;
                };
                let Some((_, checked)) = typings.iter().find(|(f, _)| *f == file) else {
                    continue;
                };
                let reading = BTreeSet::from([key.clone()]);
                let sources = self.eval_sources(
                    builder,
                    checked,
                    file,
                    def_node,
                    &reading,
                    &SelfTarget::Caller,
                )?;
                if sources.is_empty() {
                    continue;
                }
                let steep = &mut builder.factory.steep;
                let sites = writing
                    .iter()
                    .find(|(known, _)| known == key)
                    .and_then(|(_, by_arguments)| {
                        by_arguments
                            .iter()
                            .find(|(known, _)| known.same(arguments, steep))
                    })
                    .map(|(_, sites)| sites.clone())
                    .unwrap_or_default();
                let mut evals = self.evals.borrow_mut();
                for site in sites {
                    match evals.iter_mut().find(|(known, _)| *known == site) {
                        Some((_, known)) => *known = sources.clone(),
                        None => evals.push((site, sources.clone())),
                    }
                }
            }
        }
        Ok(())
    }

    /// `eval_sources`: what `def_node`'s body writes, in the order it writes
    /// it, the frames it enters included. `reading` holds the writers
    /// already read on this chain.
    fn eval_sources(
        &self,
        builder: &mut Builder<'a>,
        checked: &Checked,
        file: usize,
        def_node: *const Tree,
        reading: &BTreeSet<String>,
        self_target: &SelfTarget,
    ) -> Res<Vec<Option<Chunk>>> {
        let writers = self.writers.borrow().clone();
        // SAFETY: a node of a source the run keeps.
        let body = unsafe { &*def_node };
        let steps = self.with_construction(builder, checked, |c| {
            c.effects(body, &writers, false, &mut |c, effect| {
                Ok(match &effect.kind {
                    Kind::Frame(callee) if !effect.certain => Step::Unread(callee.clone()),
                    Kind::Frame(callee) if reading.contains(callee) => Step::Read,
                    Kind::Frame(callee) => {
                        Step::Frame(callee.clone(), c.eval_frame(effect.node)?.map(Box::new))
                    }
                    kind => {
                        let chunk = c.chunk_of(kind, effect.node, effect.certain, self_target);
                        let site = (*kind == Kind::Eval).then_some(effect.node as *const Tree);
                        Step::Chunk(chunk, site)
                    }
                })
            })
        })?;
        let mut sources = Vec::new();
        for step in steps {
            match step {
                Step::Chunk(chunk, site) => {
                    if let Some(site) = site {
                        let source = self.source_text(file);
                        // SAFETY: a node of the checked tree.
                        let node = unsafe { &*site };
                        let text = chunk.as_ref().map(|chunk| chunk.source.as_str());
                        self.folds.borrow_mut().record(&source, node, text);
                    }
                    sources.push(chunk);
                }
                Step::Unread(callee) => {
                    if let Some((file, callee_node)) = self.definition(&callee) {
                        self.unread_evals(file, callee_node);
                    }
                    sources.push(None);
                }
                Step::Read => {}
                Step::Frame(callee, frame) => sources.extend(self.frame_sources(
                    builder,
                    &callee,
                    frame.map(|frame| *frame),
                    reading,
                    self_target,
                )?),
            }
        }
        Ok(sources)
    }

    /// `frame_sources`: the callee checked under the arguments the call
    /// hands it; a write on `self` there lands on the call's receiver.
    fn frame_sources(
        &self,
        builder: &mut Builder<'a>,
        callee: &str,
        frame: Option<(Arguments, Option<SelfTarget>)>,
        reading: &BTreeSet<String>,
        self_target: &SelfTarget,
    ) -> Res<Vec<Option<Chunk>>> {
        let Some((file, callee_node)) = self.definition(callee) else {
            return Ok(vec![None]);
        };
        let Some((arguments, target)) = frame else {
            self.unread_evals(file, callee_node);
            return Ok(vec![None]);
        };
        let typings = self.check_definitions(builder, &[(callee.to_string(), arguments)])?;
        let Some((_, inner)) = typings.into_iter().find(|(f, _)| *f == file) else {
            self.unread_evals(file, callee_node);
            return Ok(vec![None]);
        };
        let mut reading = reading.clone();
        reading.insert(callee.to_string());
        let self_target = target.as_ref().unwrap_or(self_target);
        self.eval_sources(builder, &inner, file, callee_node, &reading, self_target)
    }

    fn unread_evals(&self, file: usize, def_node: *const Tree) {
        let source = self.source_text(file);
        // SAFETY: a node of a source the run keeps.
        self.folds
            .borrow_mut()
            .unread(&source, unsafe { &*def_node });
    }

    fn source_text(&self, file: usize) -> SourceText<'_> {
        let source = self.files[file].source;
        SourceText::new(&source.path, source.code)
    }
}
