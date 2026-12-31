//! `Specializations::HarvestedMethods`: the methods a call site defines with
//! `define_method`, found by following it through the frames it runs,
//! where the receiver, name and block are only known under each frame's
//! arguments. Each one is a body the run specializes like a `def`: its
//! block, keyed by the method it defines, and checked in place, in the frame
//! that wrote it.

use std::collections::BTreeSet;

use steep_syntax::{Child, Tree};

use crate::arguments::Arguments;
use crate::local_assignments::expression_begin;
use crate::types::Steep;

/// `definitions`: each method's file and `def`, or block.
pub(super) type Definitions = Vec<(String, (usize, *const Tree))>;

#[derive(Default)]
pub(super) struct HarvestedMethods {
    /// `@pending`: tuples for a method no body is known for yet.
    pending: Vec<(String, Vec<Arguments>)>,
    /// `@blocks`: the block each harvested method's body is, by file and
    /// offset.
    blocks: Vec<(String, (usize, u32))>,
    /// `@enclosing`: the `def` holding each adopted block.
    enclosing: Vec<((usize, u32), Option<*const Tree>)>,
    /// `@nodes`: each harvested method's block.
    nodes: Vec<(String, (usize, *const Tree))>,
    /// `@frames`: the call that wrote each method's block, where one call
    /// under one set of arguments did.
    frames: Vec<(String, Option<(String, Arguments)>)>,
}

/// One method a walk found defined, the block that is its body, and the
/// calls that wrote it (`Walk#record`).
pub(super) type Found = Vec<(String, (usize, *const Tree, Vec<(String, Arguments)>))>;

impl HarvestedMethods {
    /// `harvested?`: whether a block defines `key`.
    pub fn harvested(&self, key: &str) -> bool {
        self.blocks.iter().any(|(known, _)| known == key)
    }

    /// `bodies`: the methods each adopted block is the body of, by the
    /// block's site, each list sorted.
    pub fn bodies(
        &self,
        site: &dyn Fn(usize, *const Tree) -> String,
    ) -> Vec<(String, Vec<String>)> {
        let mut bodies: Vec<(String, Vec<String>)> = Vec::new();
        for (key, (file, block)) in &self.nodes {
            let site = site(*file, *block);
            match bodies.iter_mut().find(|(known, _)| *known == site) {
                Some((_, keys)) => keys.push(key.clone()),
                None => bodies.push((site, vec![key.clone()])),
            }
        }
        for (_, keys) in &mut bodies {
            keys.sort();
        }
        bodies
    }

    /// `remember`: tuples for a method no body is known for yet, kept until
    /// one is.
    pub fn remember(
        &mut self,
        tuples: &[(String, Vec<Arguments>)],
        definitions: &Definitions,
        steep: &mut Steep,
    ) {
        for (key, list) in tuples {
            if definitions.iter().any(|(known, _)| known == key) {
                continue;
            }
            let pending = match self.pending.iter_mut().find(|(known, _)| known == key) {
                Some((_, pending)) => pending,
                None => {
                    self.pending.push((key.clone(), Vec::new()));
                    &mut self.pending.last_mut().expect("just pushed").1
                }
            };
            for arguments in list {
                if arguments.position_in(pending, steep).is_none() {
                    pending.push(arguments.clone());
                }
            }
        }
    }

    /// `adopt`: adds the methods `found` to `definitions`, and the tuples
    /// remembered for each to `tuples`. `enclosing` finds the `def` holding
    /// a block in its file.
    pub fn adopt(
        &mut self,
        found: &Found,
        definitions: &mut Definitions,
        tuples: &mut Vec<(String, Vec<Arguments>)>,
        enclosing: &dyn Fn(usize, &Tree) -> Option<*const Tree>,
        steep: &mut Steep,
    ) {
        for (key, (file, block, _)) in found {
            if definitions.iter().any(|(known, _)| known == key) {
                continue;
            }
            definitions.push((key.clone(), (*file, *block)));
            self.nodes.push((key.clone(), (*file, *block)));
            // SAFETY: a block of a source the run keeps.
            let offset = expression_begin(unsafe { &**block }).unwrap_or(0);
            self.blocks.push((key.clone(), (*file, offset)));
            let holder = enclosing(*file, unsafe { &**block });
            match self
                .enclosing
                .iter_mut()
                .find(|(at, _)| *at == (*file, offset))
            {
                Some(slot) => slot.1 = holder,
                None => self.enclosing.push(((*file, offset), holder)),
            }
            let pending = self
                .pending
                .iter()
                .position(|(known, _)| known == key)
                .map(|at| self.pending.remove(at).1)
                .unwrap_or_default();
            let list = match tuples.iter_mut().find(|(known, _)| known == key) {
                Some((_, list)) => list,
                None => {
                    tuples.push((key.clone(), Vec::new()));
                    &mut tuples.last_mut().expect("just pushed").1
                }
            };
            for arguments in pending {
                if arguments.position_in(list, steep).is_none() {
                    list.push(arguments);
                }
            }
        }
    }

    /// `definers`: the methods that define methods once the blocks found
    /// are bodies too.
    pub fn definers(
        &self,
        definers: &BTreeSet<String>,
        definitions: &Definitions,
    ) -> BTreeSet<String> {
        let mut grown = definers.clone();
        loop {
            let added: Vec<String> = definitions
                .iter()
                .filter(|(key, (_, body))| {
                    // SAFETY: a node of a source the run keeps.
                    !grown.contains(key)
                        && crate::evals::writes_code(unsafe { &**body }, &grown, true)
                })
                .map(|(key, _)| key.clone())
                .collect();
            if added.is_empty() {
                return grown.difference(definers).cloned().collect();
            }
            grown.extend(added);
        }
    }

    /// `harvest`'s last step: each method's frame, where one call under one
    /// set of arguments wrote its block.
    pub fn set_frames(&mut self, frames: Vec<(String, Vec<(String, Arguments)>)>) {
        for (key, writers) in frames {
            let frame = match writers.as_slice() {
                [only] => Some(only.clone()),
                _ => None,
            };
            match self.frames.iter_mut().find(|(known, _)| *known == key) {
                Some(slot) => slot.1 = frame,
                None => self.frames.push((key, frame)),
            }
        }
    }

    fn frame(&self, key: &str) -> Option<&(String, Arguments)> {
        self.frames
            .iter()
            .find(|(known, _)| known == key)
            .and_then(|(_, frame)| frame.as_ref())
    }

    /// Each method and each local its block captures that the `def` holding
    /// the block assigns.
    pub fn captures(&self) -> Vec<(String, String)> {
        let mut captures = Vec::new();
        for (key, (_, block)) in &self.nodes {
            let Some(holder) = self.holder(key) else {
                continue;
            };
            // SAFETY: nodes of sources the run keeps.
            let (holder, block) = unsafe { (&*holder, &**block) };
            let assigned = crate::harvested::assigned_in(holder);
            let captured = crate::harvested::captured_names(block);
            captures.extend(
                captured
                    .intersection(&assigned)
                    .map(|local| (key.clone(), local.clone())),
            );
        }
        captures
    }

    /// The `def` holding `key`'s block.
    pub fn holder(&self, key: &str) -> Option<*const Tree> {
        self.holder_at(self.block_of(key)?)
    }

    fn holder_at(&self, block: (usize, u32)) -> Option<*const Tree> {
        self.enclosing
            .iter()
            .find(|(at, _)| *at == block)
            .and_then(|(_, holder)| *holder)
    }

    /// The methods the call that wrote `key`'s block defined with one of
    /// `blocks`.
    pub fn written_beside(
        &self,
        key: &str,
        blocks: &[*const Tree],
        steep: &mut Steep,
    ) -> Vec<String> {
        let Some((writer, arguments)) = self.frame(key) else {
            return Vec::new();
        };
        self.nodes
            .iter()
            .filter(|(_, (_, block))| blocks.contains(block))
            .filter(|(other, _)| {
                self.frame(other).is_some_and(|(known, other_arguments)| {
                    known == writer && other_arguments.same(arguments, steep)
                })
            })
            .map(|(other, _)| other.clone())
            .collect()
    }

    /// `framed`: `key` under `arguments`, with the frame that wrote its
    /// block under the arguments of the call that defined it.
    pub fn framed(&self, key: &str, arguments: &Arguments) -> Vec<(String, Arguments)> {
        let mut entries = vec![(key.to_string(), arguments.clone())];
        if let Some((frame, frame_arguments)) = self.frame(key) {
            match entries.iter_mut().find(|(known, _)| known == frame) {
                Some(slot) => slot.1 = frame_arguments.clone(),
                None => entries.push((frame.clone(), frame_arguments.clone())),
            }
        }
        entries
    }

    /// `separate`: a round split so that a block is checked as one method
    /// at a time, with the frame that wrote it checked under the arguments
    /// of the call that defined the method.
    pub fn separate(
        &self,
        round: Vec<(String, Arguments)>,
        definitions: &Definitions,
        steep: &mut Steep,
    ) -> Vec<Vec<(String, Arguments)>> {
        let mut rounds: Vec<Vec<(String, Arguments)>> = vec![Vec::new()];
        for (key, arguments) in round {
            let entries = self.framed(&key, &arguments);
            let target = match rounds
                .iter()
                .position(|candidate| self.fits(candidate, &entries, definitions, steep))
            {
                Some(at) => at,
                None => {
                    rounds.push(Vec::new());
                    rounds.len() - 1
                }
            };
            for (key, arguments) in entries {
                match rounds[target].iter_mut().find(|(known, _)| *known == key) {
                    Some(slot) => slot.1 = arguments,
                    None => rounds[target].push((key, arguments)),
                }
            }
        }
        rounds
    }

    /// `fits?`: a key in both under the same arguments, and no two keys
    /// apart unless one is the other's frame under its call's arguments.
    fn fits(
        &self,
        round: &[(String, Arguments)],
        entries: &[(String, Arguments)],
        definitions: &Definitions,
        steep: &mut Steep,
    ) -> bool {
        let mut merged = round.to_vec();
        for (key, arguments) in entries {
            match merged.iter_mut().find(|(known, _)| known == key) {
                Some(slot) => slot.1 = arguments.clone(),
                None => merged.push((key.clone(), arguments.clone())),
            }
        }
        entries.iter().all(|(key, arguments)| {
            round.iter().all(|(other, other_arguments)| {
                if other == key {
                    return other_arguments.same(arguments, steep);
                }
                !self.apart(key, other, definitions)
                    || self.framed_in(key, other, &merged, steep)
                    || self.framed_in(other, key, &merged, steep)
            })
        })
    }

    /// `framed?`: `frame` wrote `key`'s block under the arguments `round`
    /// checks it with.
    fn framed_in(
        &self,
        key: &str,
        frame: &str,
        round: &[(String, Arguments)],
        steep: &mut Steep,
    ) -> bool {
        let checked = round
            .iter()
            .find(|(known, _)| known == frame)
            .map(|(_, a)| a);
        self.frame(key).is_some_and(|(writer, arguments)| {
            writer == frame && checked.is_some_and(|checked| checked.same(arguments, steep))
        })
    }

    fn block_of(&self, key: &str) -> Option<(usize, u32)> {
        self.blocks
            .iter()
            .find(|(known, _)| known == key)
            .map(|(_, at)| *at)
    }

    /// `apart?`: two methods one check cannot substitute together: one
    /// block defining both, or one written inside the other's body.
    fn apart(&self, key: &str, other: &str, definitions: &Definitions) -> bool {
        let block = self.block_of(key);
        let other_block = self.block_of(other);
        if block.is_some() && block == other_block {
            return true;
        }
        self.writes(block, other, definitions) || self.writes(other_block, key, definitions)
    }

    /// `writes?`: `key`'s body is the `def` holding `block`.
    fn writes(&self, block: Option<(usize, u32)>, key: &str, definitions: &Definitions) -> bool {
        let Some(block) = block else { return false };
        let holder = self.holder_at(block);
        let body = definitions
            .iter()
            .find(|(known, _)| known == key)
            .map(|(_, (_, node))| *node);
        holder.is_some() && holder == body
    }

    /// `kept_def`: the `def` a pruned check keeps for a block it substitutes.
    pub fn kept_def(&self, file: usize, offset: u32) -> Option<u32> {
        self.holder_at((file, offset))
            // SAFETY: a `def` of a source the run keeps.
            .and_then(|holder| expression_begin(unsafe { &*holder }))
    }

    /// `signatures`: each method found, with the parameters its block takes
    /// and what every call of it returns, or `untyped` where that is not
    /// known, and its block's site.
    pub fn signatures(
        &self,
        declarations: &[(String, String)],
        relative_site: &dyn Fn(usize, *const Tree) -> String,
    ) -> Vec<(String, [String; 3])> {
        self.nodes
            .iter()
            .map(|(key, (file, block))| {
                // SAFETY: a block of a source the run keeps.
                let params = unsafe { &**block }
                    .node(1)
                    .map(|args| {
                        args.children
                            .iter()
                            .filter_map(|child| match child {
                                Child::Node(param) => param_rbs(param),
                                _ => None,
                            })
                            .collect::<Vec<_>>()
                            .join(", ")
                    })
                    .unwrap_or_default();
                let returns = declarations
                    .iter()
                    .find(|(known, _)| known == key)
                    .map_or("untyped".to_string(), |(_, text)| text.clone());
                (
                    key.clone(),
                    [format!("({params})"), returns, relative_site(*file, *block)],
                )
            })
            .collect()
    }
}

/// `PARAMS`: a block parameter as RBS writes a method's.
fn param_rbs(param: &Tree) -> Option<String> {
    let format = match param.kind {
        "arg" | "procarg0" => "untyped %s",
        "optarg" => "?untyped %s",
        "restarg" => "*untyped %s",
        "kwarg" => "%s: untyped",
        "kwoptarg" => "?%s: untyped",
        "kwrestarg" => "**untyped %s",
        _ => return None,
    };
    let name = match param.children.first() {
        Some(Child::Sym(name)) => Some(String::from_utf8_lossy(name).into_owned()),
        _ => None,
    };
    Some(match name {
        Some(name) => format.replace("%s", &name),
        None if format.contains("untyped %s") => format.replace(" %s", ""),
        None => format.replace("%s", ""),
    })
}

use std::rc::Rc;

use steep_rbs::definition::Res;

use super::{entry, same_nodes, Checked, Runner};
use crate::builder::Builder;
use crate::evals::Kind;
use crate::specializations::{ClassExits, NodeKey, Reads};

/// What a walk resolves of one write it reaches, in the typing that typed it.
enum Step {
    Define(String, *const Tree),
    Frame(String, Box<Arguments>),
}

type Typings = Vec<(usize, Rc<Checked>)>;

fn same_active(a: &[(String, Arguments)], b: &[(String, Arguments)], steep: &mut Steep) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b)
            .all(|((a_key, a), (b_key, b))| a_key == b_key && a.same(b, steep))
}

/// `HarvestedMethods`' `@rounds` and `@checks`: what a harvest round, and
/// each check its walk makes, came to, handed back while the store answers
/// what it asked as before. Emptied when a harvest adds a definition, since
/// a walk can then reach a body it could not.
#[derive(Default)]
pub(super) struct HarvestKept {
    rounds: Vec<KeptRound>,
    checks: Vec<KeptDefinitions>,
    /// The reads of the round being walked, and the class exits its checks
    /// left.
    round: Option<(Reads, ClassExits)>,
}

struct KeptRound {
    active: Vec<(String, Arguments)>,
    reads: Rc<Reads>,
    defined: Found,
    left: ClassExits,
}

struct KeptDefinitions {
    by_node: Vec<(NodeKey, Arguments)>,
    reads: Rc<Reads>,
    typings: Typings,
}

impl<'a> Runner<'_, 'a> {
    /// The line and character column the node at `node` starts at.
    fn line_column(&self, file: usize, node: &Tree) -> (usize, usize) {
        let code = self.files[file].source.code;
        let begin = expression_begin(node).unwrap_or(0) as usize;
        let before = &code[..begin.min(code.len())];
        let line = before.iter().filter(|&&b| b == b'\n').count() + 1;
        let start = before
            .iter()
            .rposition(|&b| b == b'\n')
            .map_or(0, |at| at + 1);
        (
            line,
            String::from_utf8_lossy(&before[start..]).chars().count(),
        )
    }

    /// `site`: the block's path, expanded, with its line and column, as
    /// `Store#body_methods` keys it.
    fn block_site(&self, file: usize, block: *const Tree) -> String {
        // SAFETY: a block of a source the run keeps.
        let (line, column) = self.line_column(file, unsafe { &*block });
        format!("{}:{line}:{column}", self.files[file].source.path)
    }

    /// `relative_site`: the same, relative to the project.
    pub(super) fn relative_block_site(&self, file: usize, block: *const Tree) -> String {
        let (line, column) = self.line_column(file, unsafe { &*block });
        format!("{}:{line}:{column}", self.files[file].path)
    }

    /// The store's `bodies`: `HarvestedMethods#bodies` as the run stands.
    pub(super) fn publish_bodies(&self) {
        let bodies = self
            .harvested
            .borrow()
            .bodies(&|file, block| self.block_site(file, block));
        self.state.borrow_mut().bodies = bodies;
    }

    /// `record_location`: the site a call of a definer is made at, under
    /// the arguments it passes and the `self` the body runs with there. A
    /// site read again is that site under what it passes now.
    pub(super) fn record_location(
        &self,
        c: &mut crate::construction::Construction,
        key: &str,
        arguments: &Arguments,
        file: usize,
        node: &Tree,
    ) {
        if node.kind != "send" {
            return;
        }
        let (line, column) = self.line_column(file, node);
        let site = format!("{}:{line}:{column}", self.files[file].path);
        let arguments = arguments.with_self(c.callee_self(node));
        let mut locations = self.locations.borrow_mut();
        let by_arguments = entry(&mut locations, key);
        for (_, sites) in by_arguments.iter_mut() {
            sites.retain(|known| *known != site);
        }
        by_arguments.retain(|(_, sites)| !sites.is_empty());
        let steep = &mut c.builder.factory.steep;
        match by_arguments
            .iter_mut()
            .find(|(known, _)| known.same(&arguments, steep))
        {
            Some((_, sites)) => sites.push(site),
            None => by_arguments.push((arguments, vec![site])),
        }
    }

    /// `locations.select!`: only methods with a body.
    pub(super) fn keep_defined_locations(&self) {
        let definitions = self.definitions.borrow();
        self.locations
            .borrow_mut()
            .retain(|(key, _)| definitions.iter().any(|(known, _)| known == key));
    }

    /// The file holding `node`, and the node there: a check may hand out a
    /// copy of a node, which is the node of the same kind at the same range.
    fn located(&self, node: *const Tree) -> Option<(usize, *const Tree)> {
        // SAFETY: a node of a source the run keeps, or a copy of one.
        let node = unsafe { &*node };
        let range = node.loc.as_ref()?.expression?;
        self.files.iter().enumerate().find_map(|(file, source)| {
            find_node(source.source.tree, node.kind, range.begin, range.end)
                .map(|found| (file, found as *const Tree))
        })
    }

    /// `Collector.enclosing`: the innermost `def` of `file` holding `node`.
    fn enclosing_def(&self, file: usize, node: &Tree) -> Option<*const Tree> {
        let source = self.files[file].source;
        let range = node.loc.as_ref()?.expression?;
        crate::collector::definitions(source.tree, &source.annotations)
            .into_iter()
            .map(|(_, def_node)| def_node)
            .filter(|&def_node| {
                // SAFETY: a node of a source the run keeps.
                let def_range = unsafe { &*def_node }
                    .loc
                    .as_ref()
                    .and_then(|l| l.expression);
                def_range.is_some_and(|d| d.begin <= range.begin && range.end <= d.end)
            })
            .min_by_key(|&def_node| {
                let def_range = unsafe { &*def_node }
                    .loc
                    .as_ref()
                    .and_then(|l| l.expression);
                def_range.map_or(u32::MAX, |d| d.end - d.begin)
            })
    }

    /// `adopt` and `definers`: the methods `found` become bodies, and the
    /// methods that define methods once they are.
    pub(super) fn adopt_harvested(
        &self,
        found: &Found,
        revealed: &mut Vec<(String, Vec<Arguments>)>,
        steep: &mut Steep,
    ) -> BTreeSet<String> {
        {
            let mut definitions = self.definitions.borrow_mut();
            let known = definitions.len();
            self.harvested.borrow_mut().adopt(
                found,
                &mut definitions,
                revealed,
                &|file, block| self.enclosing_def(file, block),
                steep,
            );
            if definitions.len() > known {
                *self.harvest_kept.borrow_mut() = HarvestKept::default();
            }
        }
        self.publish_bodies();
        let definers = self.definers.borrow().clone();
        let defining = self
            .harvested
            .borrow()
            .definers(&definers, &self.definitions.borrow());
        self.definers.borrow_mut().extend(defining.iter().cloned());
        defining
    }

    /// `harvest_defines` (`HarvestedMethods#harvest`): the methods the call
    /// sites of a definer define there, read by following each call through
    /// the frames it runs. Only what a call site runs for certain defines a
    /// method.
    pub(super) fn harvest_defines(&self, builder: &mut Builder<'a>) -> Res<Found> {
        let definers = self.definers.borrow().clone();
        let defining: Vec<(String, Vec<Arguments>)> = self
            .locations
            .borrow()
            .iter()
            .filter_map(|(key, by_arguments)| {
                let handed: Vec<Arguments> = by_arguments
                    .iter()
                    .filter(|(arguments, _)| !arguments.hands_self(&builder.factory.steep))
                    .map(|(arguments, _)| arguments.clone())
                    .collect();
                (self.definition(key).is_some() && definers.contains(key) && !handed.is_empty())
                    .then(|| (key.clone(), handed))
            })
            .collect();
        let mut found: Found = Vec::new();
        let mut frames: Vec<(String, Vec<(String, Arguments)>)> = Vec::new();
        for active in self.rounds(&defining, &mut builder.factory.steep) {
            for (key, (file, block, writers)) in self.kept_round(builder, &active)? {
                if !found.iter().any(|(known, _)| *known == key) {
                    found.push((key.clone(), (file, block, Vec::new())));
                }
                let list = entry(&mut frames, &key);
                for writer in writers {
                    let steep = &mut builder.factory.steep;
                    if !list.iter().any(|(known, arguments)| {
                        *known == writer.0 && arguments.same(&writer.1, steep)
                    }) {
                        list.push(writer);
                    }
                }
            }
        }
        self.harvested.borrow_mut().set_frames(frames);
        Ok(found)
    }

    /// `@rounds.value`: what the bodies of `active` define, walked again
    /// only where the store answers a question the round's checks asked
    /// differently.
    fn kept_round(&self, builder: &mut Builder<'a>, active: &[(String, Arguments)]) -> Res<Found> {
        let previous = {
            let kept = self.harvest_kept.borrow();
            let steep = &mut builder.factory.steep;
            kept.rounds
                .iter()
                .position(|round| same_active(&round.active, active, steep))
        };
        if let Some(at) = previous {
            let reads = self.harvest_kept.borrow().rounds[at].reads.clone();
            if self.answers_as_kept(builder, 0, &[], &reads)? {
                let kept = self.harvest_kept.borrow();
                let round = &kept.rounds[at];
                self.left_again(&round.left);
                return Ok(round.defined.clone());
            }
        }
        let outer = self
            .harvest_kept
            .borrow_mut()
            .round
            .replace((Reads::default(), ClassExits::default()));
        let defined = self.walk_round(builder, active);
        let (reads, left) =
            std::mem::replace(&mut self.harvest_kept.borrow_mut().round, outer).unwrap_or_default();
        let defined = defined?;
        let round = KeptRound {
            active: active.to_vec(),
            reads: reads.kept(),
            defined: defined.clone(),
            left,
        };
        let mut kept = self.harvest_kept.borrow_mut();
        match previous {
            Some(at) => kept.rounds[at] = round,
            None => kept.rounds.push(round),
        }
        Ok(defined)
    }

    /// `defined_in_round`.
    fn walk_round(&self, builder: &mut Builder<'a>, active: &[(String, Arguments)]) -> Res<Found> {
        let typings = self.kept_definitions(builder, active)?;
        let mut defined: Found = Vec::new();
        for (key, arguments) in active {
            let Some((file, def_node)) = self.definition(key) else {
                continue;
            };
            let Some((_, checked)) = typings.iter().find(|(f, _)| *f == file) else {
                continue;
            };
            let mut chain = vec![(key.clone(), def_node, arguments.clone())];
            self.defined_in(
                builder,
                checked,
                def_node,
                arguments,
                &mut chain,
                &mut defined,
            )?;
        }
        Ok(defined)
    }

    /// `kept_check`: `check_definitions`, checked again only where the
    /// store answers a question the check asked differently. Either way its
    /// questions count as asked by the round being walked.
    pub(super) fn kept_definitions(
        &self,
        builder: &mut Builder<'a>,
        active: &[(String, Arguments)],
    ) -> Res<Typings> {
        let nodes = self.definition_nodes(builder, active);
        let file = nodes.first().map_or(0, |(file, ..)| *file);
        let by_node: Vec<(NodeKey, Arguments)> = nodes
            .into_iter()
            .map(|(_, node_key, with, _)| (node_key, with))
            .collect();
        let previous = {
            let kept = self.harvest_kept.borrow();
            let steep = &mut builder.factory.steep;
            kept.checks
                .iter()
                .position(|check| same_nodes(&check.by_node, &by_node, steep))
        };
        let mut reused = None;
        if let Some(at) = previous {
            let reads = self.harvest_kept.borrow().checks[at].reads.clone();
            if self.answers_as_kept(builder, file, &by_node, &reads)? {
                let typings = self.harvest_kept.borrow().checks[at].typings.clone();
                for (_, checked) in &typings {
                    self.left_again(checked.typing.borrow().class_exits());
                }
                reused = Some((reads, typings));
            }
        }
        let (reads, typings) = match reused {
            Some(reused) => reused,
            None => {
                let (typings, reads) = self.checked_definitions(builder, active)?;
                let reads = reads.kept();
                let check = KeptDefinitions {
                    by_node,
                    reads: reads.clone(),
                    typings: typings.clone(),
                };
                let mut kept = self.harvest_kept.borrow_mut();
                match previous {
                    Some(at) => kept.checks[at] = check,
                    None => kept.checks.push(check),
                }
                (reads, typings)
            }
        };
        if let Some((round_reads, left)) = self.harvest_kept.borrow_mut().round.as_mut() {
            round_reads.merge(&reads);
            for (_, checked) in &typings {
                left.extend(checked.typing.borrow().class_exits().clone());
            }
        }
        Ok(typings)
    }

    /// `Reads#same?` under the run's store with `active` substituted.
    fn answers_as_kept(
        &self,
        builder: &mut Builder<'a>,
        file: usize,
        active: &[(NodeKey, Arguments)],
        reads: &Reads,
    ) -> Res<bool> {
        if reads.is_empty() {
            return Ok(true);
        }
        self.answers_as_before(builder, file, active, reads)
    }

    /// The class exits a kept check or round left, merged again.
    fn left_again(&self, left: &ClassExits) {
        let mut state = self.state.borrow_mut();
        for (name, ivars) in left {
            state.class_exits.insert(name.clone(), ivars.clone());
        }
    }

    /// Each body of `active` with a definition: its file, what the checker
    /// matches it by, and its arguments with and without the defaults.
    fn definition_nodes(
        &self,
        builder: &mut Builder<'a>,
        active: &[(String, Arguments)],
    ) -> Vec<(usize, NodeKey, Arguments, Arguments)> {
        let mut nodes = Vec::new();
        for (key, arguments) in active {
            let Some((file, def_node)) = self.definition(key) else {
                continue;
            };
            // SAFETY: a node of a source the run keeps.
            let def_node = unsafe { &*def_node };
            let node_key = self.node_key(file, def_node, key);
            let with = self.with_defaults(builder, key, arguments, def_node);
            let body = (file, node_key, with, arguments.clone());
            let same_node = |(_, known, ..): &(usize, NodeKey, Arguments, Arguments)| {
                known.path == body.1.path
                    && known.offset == body.1.offset
                    && known.harvested == body.1.harvested
            };
            match nodes.iter_mut().find(|known| same_node(known)) {
                Some(slot) => *slot = body,
                None => nodes.push(body),
            }
        }
        nodes
    }

    /// `check_definitions`: each file holding a body of `active`, checked
    /// with them substituted.
    pub(super) fn check_definitions(
        &self,
        builder: &mut Builder<'a>,
        active: &[(String, Arguments)],
    ) -> Res<Typings> {
        Ok(self.checked_definitions(builder, active)?.0)
    }

    /// `check_definitions`, with the questions every check asked, the ones
    /// that failed included.
    fn checked_definitions(
        &self,
        builder: &mut Builder<'a>,
        active: &[(String, Arguments)],
    ) -> Res<(Typings, Reads)> {
        let nodes = self.definition_nodes(builder, active);
        let mut files: Vec<usize> = Vec::new();
        for (file, ..) in &nodes {
            if !files.contains(file) {
                files.push(*file);
            }
        }
        let nodes: Vec<(NodeKey, Arguments, Arguments)> = nodes
            .into_iter()
            .map(|(_, node_key, with, supplied)| (node_key, with, supplied))
            .collect();
        let mut typings = Vec::new();
        let mut reads = Reads::default();
        for file in files {
            let (checked, read) =
                self.check(builder, file, true, true, nodes.clone(), |c, checked| {
                    self.outcome(c, checked, true).map(|_| ())
                })?;
            reads.merge(&checked.reads.borrow());
            if read.is_some() {
                typings.push((file, Rc::new(checked)));
            }
        }
        Ok((typings, reads))
    }

    /// `Walk#defined_in`: what `def_node`'s body, checked under `arguments`,
    /// defines, and what each frame it enters defines under the arguments
    /// it passes. `chain` is the frames entered, outermost first.
    fn defined_in(
        &self,
        builder: &mut Builder<'a>,
        checked: &Checked,
        def_node: *const Tree,
        arguments: &Arguments,
        chain: &mut Vec<(String, *const Tree, Arguments)>,
        found: &mut Found,
    ) -> Res<()> {
        let entered: Vec<String> = chain.iter().map(|(key, _, _)| key.clone()).collect();
        let definers = self.definers.borrow().clone();
        // SAFETY: a node of a source the run keeps.
        let body = unsafe { &*def_node };
        let steps = self.with_construction(builder, checked, |c| {
            c.effects(body, &definers, true, &mut |c, effect| {
                if !effect.certain {
                    return Ok(None);
                }
                Ok(match &effect.kind {
                    Kind::Define => c
                        .defined_by(effect.node, body, arguments)
                        .map(|(key, block)| Step::Define(key, block)),
                    Kind::Frame(callee) if !entered.contains(callee) => {
                        c.frame_callee(effect.node)?.map(|callee_arguments| {
                            Step::Frame(callee.clone(), Box::new(callee_arguments))
                        })
                    }
                    _ => None,
                })
            })
        })?;
        for step in steps.into_iter().flatten() {
            match step {
                Step::Define(key, block) => {
                    self.record(found, key, block, chain, &mut builder.factory.steep)
                }
                Step::Frame(callee, callee_arguments) => {
                    let callee_arguments = *callee_arguments;
                    let Some((file, callee_node)) = self.definition(&callee) else {
                        continue;
                    };
                    let active = self.harvested.borrow().framed(&callee, &callee_arguments);
                    let typings = self.kept_definitions(builder, &active)?;
                    let Some((_, inner)) = typings.into_iter().find(|(f, _)| *f == file) else {
                        continue;
                    };
                    chain.push((callee, callee_node, callee_arguments.clone()));
                    let result = self.defined_in(
                        builder,
                        &inner,
                        callee_node,
                        &callee_arguments,
                        chain,
                        found,
                    );
                    chain.pop();
                    result?;
                }
            }
        }
        Ok(())
    }

    /// `Walk#record`: the first block found for a method is its body; each
    /// time it is found, the innermost frame whose `def` holds it wrote it.
    fn record(
        &self,
        found: &mut Found,
        key: String,
        block: *const Tree,
        chain: &[(String, *const Tree, Arguments)],
        steep: &mut Steep,
    ) {
        let Some((file, block)) = self.located(block) else {
            return;
        };
        let at = match found.iter().position(|(known, _)| *known == key) {
            Some(at) => at,
            None => {
                found.push((key, (file, block, Vec::new())));
                found.len() - 1
            }
        };
        if !std::ptr::eq(found[at].1 .1, block) {
            return;
        }
        let writer = chain
            .iter()
            .rev()
            .find(|(_, frame_def, _)| self.holds(*frame_def, file, block));
        if let Some((writer, _, arguments)) = writer {
            let writers = &mut found[at].1 .2;
            if !writers
                .iter()
                .any(|(known, other)| known == writer && other.same(arguments, steep))
            {
                writers.push((writer.clone(), arguments.clone()));
            }
        }
    }

    /// `holds?`: the `def` at `frame_def` holds `block`.
    fn holds(&self, frame_def: *const Tree, block_file: usize, block: *const Tree) -> bool {
        if self.located(frame_def).map(|(file, _)| file) != Some(block_file) {
            return false;
        }
        // SAFETY: nodes of sources the run keeps.
        let frame = unsafe { &*frame_def }
            .loc
            .as_ref()
            .and_then(|l| l.expression);
        let block = unsafe { &*block }.loc.as_ref().and_then(|l| l.expression);
        match (frame, block) {
            (Some(frame), Some(block)) => frame.begin <= block.begin && block.end <= frame.end,
            _ => false,
        }
    }
}

impl Runner<'_, '_> {
    /// `@definers`: `Evals.writers(sources, defines: true)`.
    pub(super) fn find_definers(&self) {
        let mut definitions: Vec<(String, &Tree)> = Vec::new();
        for file in &self.files {
            let source = file.source;
            for (key, node) in crate::collector::definitions(source.tree, &source.annotations) {
                // SAFETY: a node of a source the run keeps.
                definitions.push((key, unsafe { &*node }));
            }
        }
        *self.definers.borrow_mut() = crate::evals::writers(&definitions, true);
    }

    /// `HarvestedMethods#signatures` under `declarations`.
    pub(super) fn signatures(
        &self,
        declarations: &[(String, String)],
    ) -> Vec<(String, [String; 3])> {
        self.harvested
            .borrow()
            .signatures(declarations, &|file, block| {
                self.relative_block_site(file, block)
            })
    }
}

/// The node of `kind` spanning `begin..end` in `tree`, scopes included.
fn find_node<'t>(tree: &'t Tree, kind: &str, begin: u32, end: u32) -> Option<&'t Tree> {
    let range = tree.loc.as_ref().and_then(|l| l.expression);
    if range.is_some_and(|r| r.end < begin || r.begin > end) {
        return None;
    }
    if tree.kind == kind && range.is_some_and(|r| r.begin == begin && r.end == end) {
        return Some(tree);
    }
    tree.children.iter().find_map(|child| match child {
        Child::Node(child) => find_node(child, kind, begin, end),
        _ => None,
    })
}
