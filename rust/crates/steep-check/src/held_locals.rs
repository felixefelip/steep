//! `TypeInference::HeldLocals` (which locals of a method body hold their
//! value from where it is set to where the body leaves), with what it
//! reads: `ArgumentFacts.reassigned_parameters` and
//! `Accumulators::ReturnedValues.each_value`.

use steep_types::collections::{HashMap, HashSet};

use steep_syntax::Tree;

use crate::local_assignments::{
    argument_values, each_node, mentions, mentions_after, nodes, reach, sym,
};

type Id = *const Tree;

const CALLS: &[&str] = &["send", "csend", "super"];
const SCOPES: &[&str] = &["def", "defs", "class", "module", "sclass"];
const CLOSURES: &[&str] = &["block", "numblock"];
const LOOPS: &[&str] = &["while", "until", "while_post", "until_post", "for"];

/// `ArgumentFacts.reassigned_parameters`: every local the body assigns.
pub fn reassigned_parameters(def_node: &Tree) -> HashSet<String> {
    let body = def_node.node(if def_node.kind == "defs" { 3 } else { 2 });
    let mut names = HashSet::default();
    if let Some(body) = body {
        collect_lvasgn(body, &mut names);
    }
    names
}

fn collect_lvasgn(node: &Tree, names: &mut HashSet<String>) {
    match node.kind {
        "lvasgn" => names.extend(sym(node.children.first())),
        "op_asgn" | "or_asgn" | "and_asgn" => {
            if let Some(target) = node.node(0).filter(|t| t.kind == "lvasgn") {
                names.extend(sym(target.children.first()));
            }
        }
        _ => {}
    }
    for child in nodes(node) {
        collect_lvasgn(child, names);
    }
}

/// `ReturnedValues.each_value`: the values `body` leaves with.
pub fn each_value_of<'t>(body: &'t Tree, f: &mut impl FnMut(&'t Tree)) {
    each_value(body, f)
}

fn each_value<'t>(body: &'t Tree, f: &mut impl FnMut(&'t Tree)) {
    each_tail(body, f);
    each_return(body, &mut |returned| each_tail(returned, f));
}

fn each_tail<'t>(node: &'t Tree, f: &mut impl FnMut(&'t Tree)) {
    if SCOPES.contains(&node.kind) {
        return;
    }
    if node.kind == "return" {
        let children: Vec<&Tree> = nodes(node).collect();
        if node.children.len() == 1 {
            if let Some(child) = children.first() {
                each_tail(child, f);
            }
        } else {
            f(node);
        }
        return;
    }
    let children: Vec<&Tree> = match node.kind {
        "begin" | "kwbegin" | "when" | "in_pattern" => match node.children.last() {
            Some(steep_syntax::Child::Node(last)) => vec![last],
            _ => vec![],
        },
        "if" | "case" | "case_match" => node.children[1..]
            .iter()
            .filter_map(|c| match c {
                steep_syntax::Child::Node(t) => Some(t),
                _ => None,
            })
            .collect(),
        _ => vec![],
    };
    if children.is_empty() || matches!(node.kind, "or" | "and") {
        f(node);
    } else {
        for child in children {
            each_tail(child, f);
        }
    }
}

fn each_return<'t>(node: &'t Tree, f: &mut impl FnMut(&'t Tree)) {
    if SCOPES.contains(&node.kind) {
        return;
    }
    if matches!(node.kind, "block" | "numblock" | "itblock")
        && node.node(0).is_some_and(|s| s.kind == "lambda")
    {
        return;
    }
    if node.kind == "return" {
        f(node);
        return;
    }
    for child in nodes(node) {
        each_return(child, f);
    }
}

/// `NodeHelper#explicit_super(zsuper, def_node)` is not `nil`: every
/// parameter is a named `arg`, `optarg`, `restarg`, `kwarg`, `kwoptarg`,
/// `kwrestarg` or `blockarg`.
fn has_explicit_super(def_node: &Tree) -> bool {
    let Some(args) = def_node.node(if def_node.kind == "defs" { 2 } else { 1 }) else {
        return false;
    };
    nodes(args).all(|param| {
        matches!(
            param.kind,
            "arg" | "optarg" | "restarg" | "kwarg" | "kwoptarg" | "kwrestarg" | "blockarg"
        ) && matches!(param.children.first(), Some(steep_syntax::Child::Sym(_)))
    })
}

fn parameters(args: Option<&Tree>) -> Vec<String> {
    let Some(args) = args else { return Vec::new() };
    nodes(args)
        .filter(|p| {
            matches!(
                p.kind,
                "arg" | "procarg0" | "optarg" | "kwarg" | "kwoptarg" | "kwrestarg"
            )
        })
        .filter_map(|p| sym(p.children.first()))
        .collect()
}

fn receiver(call: &Tree, node: &Tree) -> bool {
    call.kind != "super" && call.node(0).is_some_and(|r| std::ptr::eq(r, node))
}

fn arguments_of(call: &Tree) -> Vec<&Tree> {
    if call.kind == "super" {
        nodes(call).collect()
    } else {
        call.children
            .iter()
            .skip(2)
            .filter_map(|c| match c {
                steep_syntax::Child::Node(t) => Some(t),
                _ => None,
            })
            .collect()
    }
}

/// The call among the last three parents, innermost first.
fn enclosing_call<'t>(parents: &[&'t Tree]) -> Option<&'t Tree> {
    parents
        .iter()
        .rev()
        .take(3)
        .copied()
        .find(|p| CALLS.contains(&p.kind))
}

fn each_mention<'t>(
    node: &'t Tree,
    name: &str,
    parent: Option<&'t Tree>,
    f: &mut impl FnMut(&'t Tree, Option<&'t Tree>),
) {
    if SCOPES.contains(&node.kind) {
        return;
    }
    if (node.kind == "lvar" || node.kind == "lvasgn")
        && sym(node.children.first()).as_deref() == Some(name)
    {
        f(node, parent);
    }
    for child in nodes(node) {
        each_mention(child, name, Some(node), f);
    }
}

#[derive(Default)]
pub struct HeldLocals {
    names: HashSet<String>,
    reading: HashSet<String>,
    reads: HashMap<String, Vec<Id>>,
    before_calls_on_it: HashSet<Id>,
    values: HashMap<Id, String>,
    value_kinds: HashMap<Id, &'static str>,
    returned_parameters: HashSet<String>,
    links: indexmap::IndexMap<String, (String, Id)>,
}

struct Walk<'t> {
    held: HeldLocals,
    def_node: &'t Tree,
    assignments: Vec<(String, Vec<&'t Tree>)>,
    escaped: HashSet<String>,
    forwards: bool,
    returned: HashSet<Id>,
    returned_names: HashSet<String>,
    kept: Vec<&'t Tree>,
}

impl HeldLocals {
    /// `HeldLocals.of(def_node, reassigned:)`.
    pub fn of(def_node: &Tree, reassigned: &HashSet<String>) -> HeldLocals {
        let mut walk = Walk {
            held: HeldLocals::default(),
            def_node,
            assignments: Vec::new(),
            escaped: HashSet::default(),
            forwards: false,
            returned: HashSet::default(),
            returned_names: HashSet::default(),
            kept: Vec::new(),
        };
        walk.analyze(reassigned);
        walk.held
    }

    pub fn held(&self, name: &str) -> bool {
        self.names.contains(name)
    }

    pub fn linked_ivar(&self, name: &str) -> Option<&str> {
        self.links.get(name).map(|(ivar, _)| ivar.as_str())
    }

    pub fn linked_local(&self, ivar: &str) -> Option<&str> {
        self.links
            .iter()
            .find(|(_, (linked, _))| linked == ivar)
            .map(|(name, _)| name.as_str())
    }

    /// Whether `node` is the value a linked local is assigned.
    pub fn linked_value(&self, node: &Tree) -> bool {
        self.links
            .values()
            .any(|(_, value)| std::ptr::eq(*value, node))
    }

    pub fn held_value(&self, node: &Tree) -> bool {
        self.values
            .get(&(node as Id))
            .is_some_and(|name| self.names.contains(name))
    }

    pub fn held_name(&self, node: &Tree) -> Option<&str> {
        if !self.held_value(node) {
            return None;
        }
        self.values.get(&(node as Id)).map(String::as_str)
    }

    pub fn held_but_for_calls_on_it(&self, name: &str) -> bool {
        self.reading.contains(name)
    }

    /// `calls_on_it`: the calls the local is read for, by identity.
    pub fn calls_on_it(&self, name: &str) -> Vec<Id> {
        self.reads.get(name).cloned().unwrap_or_default()
    }

    pub fn before_a_call_on_it(&self, call: &Tree) -> bool {
        self.before_calls_on_it.contains(&(call as Id))
    }

    pub fn held_up_to_its_return(&self, name: &str) -> bool {
        self.held(name) || self.returned_parameters.contains(name)
    }

    /// `written_hash?`: the one value the local is assigned is a hash
    /// literal.
    pub fn written_hash(&self, name: &str) -> bool {
        self.values
            .iter()
            .any(|(node, held)| held == name && self.value_kinds.get(node) == Some(&"hash"))
    }
}

impl<'t> Walk<'t> {
    fn analyze(&mut self, reassigned: &HashSet<String>) {
        let (args, body) = if self.def_node.kind == "defs" {
            (self.def_node.node(2), self.def_node.node(3))
        } else {
            (self.def_node.node(1), self.def_node.node(2))
        };
        let roots: Vec<&Tree> = args.into_iter().chain(body).collect();
        let reach = reach(&roots);
        if reach.every {
            return;
        }
        self.escaped = reach.names.clone();
        if let Some(body) = body {
            let mut returned = HashSet::default();
            each_value(body, &mut |node| {
                if node.kind == "lvar" {
                    returned.insert(node as Id);
                }
            });
            self.returned = returned;
        }
        for root in [args, body].into_iter().flatten() {
            self.walk(root, &mut Vec::new(), false);
        }
        let parameters = parameters(args);
        for mention in std::mem::take(&mut self.kept) {
            let name = sym(mention.children.first()).unwrap_or_default();
            if parameters.contains(&name) || mentions_after(body, mention) {
                self.escaped.insert(name);
            }
        }
        let links = std::mem::take(&mut self.held.links);
        self.held.links = links
            .into_iter()
            .filter(|(name, (ivar, _))| body.is_some_and(|b| linkable(b, name, ivar)))
            .collect();
        for name in self.returned_names.clone() {
            if !parameters.contains(&name) {
                self.escaped.insert(name);
            }
        }
        let mut escaped = self.escaped.clone();
        if self.forwards {
            escaped.extend(parameters.iter().cloned());
        }
        for name in &parameters {
            if !reassigned.contains(name) && !escaped.contains(name) {
                self.held.names.insert(name.clone());
            }
        }
        for (name, nodes) in &self.assignments {
            if nodes.len() > 1 || parameters.contains(name) || escaped.contains(name) {
                continue;
            }
            self.held.names.insert(name.clone());
            if let Some(value) = nodes[0].node(1) {
                self.held.values.insert(value as Id, name.clone());
                self.held.value_kinds.insert(value as Id, value.kind);
            }
        }
        let reading: HashSet<String> = self
            .held
            .names
            .iter()
            .filter(|n| self.held.reads.contains_key(*n))
            .cloned()
            .collect();
        self.held.names.retain(|n| !reading.contains(n));
        self.held.reading = reading;
        let returned: HashSet<String> = self
            .held
            .names
            .intersection(&self.returned_names)
            .cloned()
            .collect();
        self.held.names.retain(|n| !returned.contains(n));
        self.held.returned_parameters = returned;
    }

    fn walk(&mut self, node: &'t Tree, parents: &mut Vec<&'t Tree>, detached: bool) {
        if SCOPES.contains(&node.kind) {
            return;
        }
        self.visit(node, parents, detached);
        parents.push(node);
        for (index, child) in node.children.iter().enumerate() {
            if let steep_syntax::Child::Node(child) = child {
                let detaches = detached
                    || if CLOSURES.contains(&node.kind)
                        || node.kind == "rescue"
                        || node.kind == "ensure"
                    {
                        index > 0
                    } else {
                        LOOPS.contains(&node.kind)
                    };
                self.walk(child, parents, detaches);
            }
        }
        parents.pop();
    }

    fn visit(&mut self, node: &'t Tree, parents: &[&'t Tree], detached: bool) {
        match node.kind {
            "lvasgn" => {
                let name = sym(node.children.first()).unwrap_or_default();
                if node.node(1).is_some() && !detached {
                    match self.assignments.iter_mut().find(|(n, _)| *n == name) {
                        Some((_, list)) => list.push(node),
                        None => self.assignments.push((name.clone(), vec![node])),
                    }
                } else {
                    self.escaped.insert(name.clone());
                }
                if !detached {
                    if let Some(parent) = parents.last().filter(|p| p.kind == "ivasgn") {
                        if let (Some(ivar), Some(value)) =
                            (sym(parent.children.first()), node.node(1))
                        {
                            self.held.links.insert(name, (ivar, value as Id));
                        }
                    }
                }
            }
            "lvar" => {
                let name = sym(node.children.first()).unwrap_or_default();
                if !detached && self.handed(node, parents) {
                    return;
                }
                if !detached && self.returned.contains(&(node as Id)) {
                    self.returned_names.insert(name);
                    return;
                }
                if !detached && parents.last().is_some_and(|p| p.kind == "ivasgn") {
                    self.kept.push(node);
                    return;
                }
                let reads = if detached {
                    None
                } else {
                    self.reads_in_arguments(node, parents)
                };
                match reads {
                    Some(reads) => self.held.reads.entry(name).or_default().extend(reads),
                    None => {
                        self.escaped.insert(name);
                    }
                }
            }
            "zsuper" => self.hand_on_parameters(parents, detached),
            _ => {}
        }
    }

    fn hand_on_parameters(&mut self, parents: &[&'t Tree], detached: bool) {
        if detached || !has_explicit_super(self.def_node) {
            self.forwards = true;
            return;
        }
        let Some(call) = enclosing_call(parents) else {
            return;
        };
        let args = self
            .def_node
            .node(if self.def_node.kind == "defs" { 2 } else { 1 });
        for name in parameters(args) {
            if mentions(call, &name) > 0 {
                self.escaped.insert(name);
            }
        }
    }

    fn handed(&self, node: &Tree, parents: &[&'t Tree]) -> bool {
        let Some(call) = enclosing_call(parents) else {
            return false;
        };
        let handed = receiver(call, node)
            || argument_values(&arguments_of(call))
                .iter()
                .any(|v| std::ptr::eq(*v, node));
        let name = sym(node.children.first()).unwrap_or_default();
        handed && mentions(call, &name) == 1
    }

    fn reads_in_arguments(&mut self, node: &'t Tree, parents: &[&'t Tree]) -> Option<Vec<Id>> {
        let call = enclosing_call(parents)?;
        let in_arguments = argument_values(&arguments_of(call))
            .iter()
            .any(|v| std::ptr::eq(*v, node));
        if !receiver(call, node) && !in_arguments {
            return None;
        }
        let name = sym(node.children.first()).unwrap_or_default();
        let mut reads = Vec::new();
        let mut ok = true;
        for argument in arguments_of(call) {
            each_mention(argument, &name, None, &mut |mention, parent| {
                if std::ptr::eq(mention, node) || !ok {
                    return;
                }
                match parent {
                    Some(parent)
                        if mention.kind == "lvar"
                            && CALLS.contains(&parent.kind)
                            && receiver(parent, mention) =>
                    {
                        reads.push(parent as Id)
                    }
                    _ => ok = false,
                }
            });
            if !ok {
                return None;
            }
        }
        if reads.is_empty() {
            return None;
        }
        if receiver(call, node) {
            self.held.before_calls_on_it.extend(reads.iter().copied());
        }
        Some(reads)
    }
}

/// `linkable?`: the ivar is set once, and the local is assigned once and
/// otherwise only called on.
fn linkable(body: &Tree, name: &str, ivar: &str) -> bool {
    let mut sets = 0;
    each_node(body, &mut |node| {
        if node.kind == "ivasgn" && sym(node.children.first()).as_deref() == Some(ivar) {
            sets += 1;
        }
    });
    if sets != 1 {
        return false;
    }
    let mut assignments = 0;
    let mut all = true;
    each_mention(body, name, None, &mut |mention, parent| {
        if mention.kind == "lvasgn" {
            assignments += 1;
        } else if !parent.is_some_and(|p| CALLS.contains(&p.kind) && receiver(p, mention)) {
            all = false;
        }
    });
    assignments == 1 && all
}
