//! `Steep::LocalReach` (what a method body's string evals can reach) and
//! `Steep::LocalAssignments` (the assignments whose local keeps the literal
//! it is given), read from a file's tree once.

use steep_types::collections::{HashMap, HashSet};

use steep_syntax::{Child, Tree};

pub(crate) const SCOPES: &[&str] = &["def", "defs", "class", "module", "sclass"];
pub(crate) const CLOSURES: &[&str] = &["block", "numblock"];
pub(crate) const REPEATS: &[&str] = &["while", "until", "while_post", "until_post"];
const STRING_EVALS: &[&str] = &["eval", "instance_eval", "class_eval", "module_eval"];
const DISPATCHES: &[&str] = &["send", "__send__", "public_send"];
const METHOD_OBJECTS: &[&str] = &["method", "instance_method"];
const COMPOUND_ASSIGNMENTS: &[&str] = &["op_asgn", "or_asgn", "and_asgn", "masgn"];
const COMPARISONS: &[&str] = &["==", "!=", "!"];

type Id = *const Tree;

pub(crate) fn nodes(node: &Tree) -> impl Iterator<Item = &Tree> {
    node.children.iter().filter_map(|c| match c {
        Child::Node(t) => Some(t),
        _ => None,
    })
}

pub(crate) fn sym(child: Option<&Child>) -> Option<String> {
    match child {
        Some(Child::Sym(name)) => Some(String::from_utf8_lossy(name).into_owned()),
        _ => None,
    }
}

fn str_or_sym(node: &Tree) -> Option<String> {
    match node.children.first() {
        Some(Child::Sym(name)) | Some(Child::Str(name)) => {
            Some(String::from_utf8_lossy(name).into_owned())
        }
        _ => None,
    }
}

/// `LocalReach.each_node`: the node and its descendants, not entering a
/// nested scope.
pub fn each_node<'t>(node: &'t Tree, f: &mut impl FnMut(&'t Tree)) {
    if SCOPES.contains(&node.kind) {
        return;
    }
    f(node);
    for child in nodes(node) {
        each_node(child, f);
    }
}

/// `LocalReach.mentions`: how many `lvar`/`lvasgn` of `name` the node holds.
pub fn mentions(node: &Tree, name: &str) -> usize {
    let mut count = 0;
    each_node(node, &mut |child| {
        if (child.kind == "lvar" || child.kind == "lvasgn")
            && sym(child.children.first()).as_deref() == Some(name)
        {
            count += 1;
        }
    });
    count
}

/// `LocalReach.mentions_after?`: a mention of the local after `mention`
/// ends.
pub fn mentions_after(body: Option<&Tree>, mention: &Tree) -> bool {
    let Some(body) = body else { return false };
    let name = sym(mention.children.first());
    let finish = expression_end(mention).unwrap_or(0);
    let mut found = false;
    each_node(body, &mut |node| {
        if (node.kind == "lvar" || node.kind == "lvasgn")
            && sym(node.children.first()) == name
            && expression_begin(node).is_some_and(|b| b >= finish)
        {
            found = true;
        }
    });
    found
}

/// `LocalReach.argument_values`: the arguments, with keyword arguments'
/// values in place of their `kwargs`.
pub fn argument_values<'t>(arguments: &[&'t Tree]) -> Vec<&'t Tree> {
    let mut out = Vec::new();
    for &argument in arguments {
        if argument.kind == "kwargs" {
            for pair in nodes(argument) {
                if pair.kind == "pair" {
                    out.extend(pair.node(1));
                }
            }
        } else {
            out.push(argument);
        }
    }
    out
}

/// `LocalReach::Reach`.
pub struct Reach {
    pub every: bool,
    pub names: HashSet<String>,
}

impl Reach {
    pub fn includes(&self, name: &str) -> bool {
        self.every || self.names.contains(name)
    }
}

pub(crate) fn expression_end(node: &Tree) -> Option<u32> {
    node.loc.as_ref()?.expression.map(|e| e.end)
}

pub(crate) fn expression_begin(node: &Tree) -> Option<u32> {
    node.loc.as_ref()?.expression.map(|e| e.begin)
}

enum Access {
    Frame,
    String,
}

fn frame_access(name: &str, arguments: &[&Tree]) -> Option<Access> {
    if name == "binding" {
        return Some(Access::Frame);
    }
    if STRING_EVALS.contains(&name) && arguments.iter().any(|a| a.kind != "block_pass") {
        return Some(Access::String);
    }
    let (target, rest) = arguments.split_first()?;
    if !(DISPATCHES.contains(&name) || METHOD_OBJECTS.contains(&name)) {
        return None;
    }
    if target.kind != "sym" && target.kind != "str" {
        return Some(Access::Frame);
    }
    let target_name = str_or_sym(target)?;
    if METHOD_OBJECTS.contains(&name) && STRING_EVALS.contains(&target_name.as_str()) {
        return Some(Access::Frame);
    }
    if DISPATCHES.contains(&name) {
        frame_access(&target_name, rest)
    } else {
        None
    }
}

pub(crate) fn repeats(node: &Tree, index: usize) -> bool {
    if CLOSURES.contains(&node.kind) {
        index > 0
    } else if REPEATS.contains(&node.kind) {
        true
    } else if node.kind == "for" {
        index != 1
    } else {
        false
    }
}

/// `LocalReach.each_call`, stopping at the first `false` the callback gives.
fn each_call<'t>(
    node: &'t Tree,
    ancestors: &mut Vec<&'t Tree>,
    repeated: bool,
    f: &mut impl FnMut(&'t Tree, &[&'t Tree], bool) -> bool,
) -> bool {
    if SCOPES.contains(&node.kind) {
        return true;
    }
    if (node.kind == "send" || node.kind == "csend") && !f(node, ancestors, repeated) {
        return false;
    }
    ancestors.push(node);
    for (index, child) in node.children.iter().enumerate() {
        if let Child::Node(child) = child {
            if !each_call(child, ancestors, repeated || repeats(node, index), f) {
                ancestors.pop();
                return false;
            }
        }
    }
    ancestors.pop();
    true
}

/// `LocalReach.string_evals`: `None` where something reaches the frame.
fn string_evals<'t>(roots: &[&'t Tree]) -> Option<Vec<(&'t Tree, Vec<&'t Tree>)>> {
    let mut evals = Vec::new();
    for &root in roots {
        let mut ok = true;
        each_call(
            root,
            &mut Vec::new(),
            false,
            &mut |call, ancestors, repeated| {
                let name = sym(call.children.get(1)).unwrap_or_default();
                let arguments: Vec<&Tree> = nodes(call)
                    .skip(if call.node(0).is_some() { 1 } else { 0 })
                    .collect();
                match frame_access(&name, &arguments) {
                    Some(Access::Frame) => {
                        ok = false;
                        false
                    }
                    Some(Access::String) => {
                        if repeated || expression_end(call).is_none() {
                            ok = false;
                            return false;
                        }
                        evals.push((call, ancestors.to_vec()));
                        true
                    }
                    None => true,
                }
            },
        );
        if !ok {
            return None;
        }
    }
    Some(evals)
}

fn assigned_by(node: &Tree) -> Vec<String> {
    if node.kind == "lvasgn" {
        return sym(node.children.first()).into_iter().collect();
    }
    if COMPOUND_ASSIGNMENTS.contains(&node.kind) {
        let mut names = Vec::new();
        if let Some(target) = node.node(0) {
            each_node(target, &mut |child| {
                if child.kind == "lvasgn" {
                    names.extend(sym(child.children.first()));
                }
            });
        }
        return names;
    }
    Vec::new()
}

/// `LocalReach.reach`.
pub fn reach(roots: &[&Tree]) -> Reach {
    reach_outliving(roots, &[])
}

/// `LocalReach.reach(*roots, outliving:)`: the locals whose values the caller
/// reads once the body returns are reached by a string run once, too.
pub fn reach_outliving(roots: &[&Tree], outliving: &[String]) -> Reach {
    let every = Reach {
        every: true,
        names: HashSet::default(),
    };
    let Some(evals) = string_evals(roots) else {
        return every;
    };
    if evals.is_empty() {
        return Reach {
            every: false,
            names: HashSet::default(),
        };
    }
    let retries = roots.iter().any(|root| {
        let mut found = false;
        each_node(root, &mut |node| found |= node.kind == "retry");
        found
    });
    if retries {
        return every;
    }
    let mut names: HashSet<String> = outliving.iter().cloned().collect();
    for (call, ancestors) in &evals {
        for ancestor in ancestors {
            names.extend(assigned_by(ancestor));
        }
        let call_end = expression_end(call).unwrap_or(0);
        for root in roots {
            each_node(root, &mut |node| {
                if node.kind == "lvar" || node.kind == "lvasgn" {
                    let after = expression_begin(node).is_none_or(|begin| begin >= call_end);
                    if after {
                        names.extend(sym(node.children.first()));
                    }
                }
            });
        }
    }
    Reach {
        every: false,
        names,
    }
}

/// `LocalAssignments::Analysis`, by node identity.
#[derive(Default)]
pub struct Analysis {
    pub interpolated: HashSet<Id>,
    pub choices: HashSet<Id>,
    pub decided: HashSet<Id>,
}

impl Analysis {
    /// `LocalAssignments.analyze`.
    pub fn analyze(root: &Tree) -> Analysis {
        let mut analysis = Analysis::default();
        each_body(root, &mut |def_node, body| {
            let reach = reach(&[body]);
            for assignment in each_interpolated(def_node, body) {
                let name = sym(assignment.children.first()).unwrap_or_default();
                if reach.includes(&name) {
                    continue;
                }
                analysis.interpolated.insert(assignment as Id);
                if let Some(value) = assignment.node(1) {
                    each_choice(value, &mut |choice| {
                        analysis.choices.insert(choice as Id);
                    });
                }
            }
            for assignment in each_decided(body) {
                let name = sym(assignment.children.first()).unwrap_or_default();
                if !reach.includes(&name) {
                    analysis.decided.insert(assignment as Id);
                }
            }
        });
        analysis
    }
}

fn each_body<'t>(node: &'t Tree, f: &mut impl FnMut(&'t Tree, &'t Tree)) {
    if node.kind == "def" || node.kind == "defs" {
        let body = node.node(if node.kind == "defs" { 3 } else { 2 });
        if let Some(body) = body {
            f(node, body);
        }
    }
    for child in nodes(node) {
        each_body(child, f);
    }
}

fn each_interpolated<'t>(def_node: &'t Tree, body: &'t Tree) -> Vec<&'t Tree> {
    let mut reads: HashMap<String, usize> = HashMap::default();
    let mut interpolations: HashMap<String, usize> = HashMap::default();
    let mut assignments: Vec<&Tree> = Vec::new();
    each_node(body, &mut |node| match node.kind {
        "lvar" => {
            *reads
                .entry(sym(node.children.first()).unwrap_or_default())
                .or_default() += 1
        }
        "lvasgn" => assignments.push(node),
        "dstr" => {
            for part in nodes(node) {
                if part.kind == "begin" && part.children.len() == 1 {
                    if let Some(lvar) = part.node(0).filter(|n| n.kind == "lvar") {
                        *interpolations
                            .entry(sym(lvar.children.first()).unwrap_or_default())
                            .or_default() += 1;
                    }
                }
            }
        }
        _ => {}
    });
    let args = def_node.node(if def_node.kind == "defs" { 2 } else { 1 });
    let params: Vec<String> = args
        .map(|args| {
            nodes(args)
                .filter_map(|arg| sym(arg.children.first()))
                .collect()
        })
        .unwrap_or_default();
    let mut writes: HashMap<String, usize> = HashMap::default();
    for assignment in &assignments {
        *writes
            .entry(sym(assignment.children.first()).unwrap_or_default())
            .or_default() += 1;
    }
    assignments
        .into_iter()
        .filter(|assignment| {
            let name = sym(assignment.children.first()).unwrap_or_default();
            let read = reads.get(&name).copied().unwrap_or(0);
            writes[&name] == 1
                && !params.contains(&name)
                && read != 0
                && read == interpolations.get(&name).copied().unwrap_or(0)
        })
        .collect()
}

fn walk<'t>(
    node: &'t Tree,
    parent: Option<&'t Tree>,
    pinned: bool,
    f: &mut impl FnMut(&'t Tree, Option<&'t Tree>, bool),
) {
    if SCOPES.contains(&node.kind) {
        return;
    }
    f(node, parent, pinned);
    let inner = pinned
        || CLOSURES.contains(&node.kind)
        || node.kind == "lambda"
        || REPEATS.contains(&node.kind)
        || node.kind == "for";
    for child in nodes(node) {
        walk(child, Some(node), inner, f);
    }
}

fn is_condition(node: &Tree, parent: Option<&Tree>) -> bool {
    let Some(parent) = parent else { return false };
    match parent.kind {
        "if" | "while" | "until" => parent.node(0).is_some_and(|c| std::ptr::eq(c, node)),
        "send" => sym(parent.children.get(1)).is_some_and(|m| COMPARISONS.contains(&m.as_str())),
        _ => false,
    }
}

fn each_decided(body: &Tree) -> Vec<&Tree> {
    let mut order: Vec<String> = Vec::new();
    let mut assignments: HashMap<String, Vec<(&Tree, bool)>> = HashMap::default();
    let mut reads: HashMap<String, usize> = HashMap::default();
    let mut conditions: HashMap<String, usize> = HashMap::default();
    walk(
        body,
        None,
        false,
        &mut |node, parent, pinned| match node.kind {
            "lvasgn" => {
                let name = sym(node.children.first()).unwrap_or_default();
                if !assignments.contains_key(&name) {
                    order.push(name.clone());
                }
                assignments.entry(name).or_default().push((node, pinned));
            }
            "lvar" => {
                let name = sym(node.children.first()).unwrap_or_default();
                *reads.entry(name.clone()).or_default() += 1;
                if is_condition(node, parent) {
                    *conditions.entry(name).or_default() += 1;
                }
            }
            _ => {}
        },
    );
    let mut decided = Vec::new();
    for name in order {
        let writes = &assignments[&name];
        let read = reads.get(&name).copied().unwrap_or(0);
        if writes.iter().any(|(_, pinned)| *pinned)
            || read == 0
            || read != conditions.get(&name).copied().unwrap_or(0)
        {
            continue;
        }
        if !writes.iter().all(|(a, _)| {
            a.node(1)
                .is_some_and(|v| v.kind == "true" || v.kind == "false")
        }) {
            continue;
        }
        decided.extend(writes.iter().map(|(a, _)| *a));
    }
    decided
}

fn each_choice<'t>(node: &'t Tree, f: &mut impl FnMut(&'t Tree)) {
    match node.kind {
        "if" => {
            f(node);
            if let Some(then) = node.node(1) {
                each_choice(then, f);
            }
            if let Some(otherwise) = node.node(2) {
                each_choice(otherwise, f);
            }
        }
        "begin" => {
            if let Some(Child::Node(last)) = node.children.last() {
                each_choice(last, f);
            }
        }
        _ => {}
    }
}

/// `LocalReach.names_in`: the locals of `names` that `node` reads or writes.
pub(crate) fn names_in(node: Option<&Tree>, names: &[String]) -> HashSet<String> {
    let mut found = HashSet::default();
    if let Some(node) = node {
        each_node(node, &mut |child| {
            if child.kind == "lvar" || child.kind == "lvasgn" {
                if let Some(name) = sym(child.children.first()).filter(|n| names.contains(n)) {
                    found.insert(name);
                }
            }
        });
    }
    found
}

/// `LocalReach.assigned_value`: what a statement assigns, to a variable or
/// through a setter, or the statement itself.
pub(crate) fn assigned_value(statement: &Tree) -> Option<&Tree> {
    match statement.kind {
        "ivasgn" | "lvasgn" => statement.node(statement.children.len() - 1),
        "send" => {
            let setter = sym(statement.children.get(1)).is_some_and(|n| n.ends_with('='));
            if setter && statement.children.len() == 3 {
                statement.node(2)
            } else {
                Some(statement)
            }
        }
        _ => Some(statement),
    }
}

/// `LocalReach.named_only_before?`: every mention of `name` in `body`
/// outside `lines` comes before them, and no loop around them runs again.
/// `owner` is the `begin` whose children `lines` are, if any.
pub(crate) fn named_only_before(
    body: Option<&Tree>,
    lines: &[&Tree],
    owner: Option<&Tree>,
    name: &str,
) -> bool {
    let Some(first) = lines.first() else {
        return false;
    };
    let start = expression_begin(first).unwrap_or(0);
    let mut inside: HashSet<Id> = HashSet::default();
    for line in lines {
        each_node(line, &mut |node| {
            inside.insert(node);
        });
    }
    let Some(body) = body else { return true };
    let mut before = true;
    each_node(body, &mut |node| {
        if (node.kind == "lvar" || node.kind == "lvasgn")
            && sym(node.children.first()).as_deref() == Some(name)
            && !inside.contains(&(node as Id))
            && expression_end(node).is_some_and(|end| end > start)
        {
            before = false;
        }
    });
    before && !repeated_around(body, owner, false)
}

fn repeated_around(node: &Tree, owner: Option<&Tree>, repeated: bool) -> bool {
    if node.kind == "begin" && owner.is_some_and(|o| std::ptr::eq(o, node)) {
        return repeated;
    }
    let inner = repeated || REPEATS.contains(&node.kind) || node.kind == "for";
    nodes(node).any(|child| repeated_around(child, owner, inner))
}
