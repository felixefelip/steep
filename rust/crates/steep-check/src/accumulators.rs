//! `Steep::Accumulators`: the locals that hold an array built by `<<` whose
//! contents a body can be read to know, read off a file's tree once. What the
//! checker makes of the entries is `Accumulators::Contents`'.

use std::rc::Rc;
use steep_types::collections::{HashMap, HashSet};

use steep_syntax::Tree;

use crate::collection_readers as readers;
use crate::collection_readers::{arguments, lvar_name, method_name};
use crate::local_assignments::{
    argument_values, assigned_value, each_node, expression_begin, expression_end, mentions,
    named_only_before, names_in, nodes, reach, reach_outliving, sym, Reach, CLOSURES, REPEATS,
    SCOPES,
};

type Id = *const Tree;

pub(crate) const BLOCK_READS: &[&str] = &["each", "map", "collect", "filter_map", "flat_map"];
pub(crate) const SCALAR_READS: &[&str] = &[
    "join",
    "size",
    "length",
    "empty?",
    "count",
    "include?",
    "intersect?",
];
const JUMPS: &[&str] = &["break", "next", "redo", "retry", "return"];
const ASSIGNMENTS: &[&str] = &["ivasgn", "gvasgn", "cvasgn", "casgn"];
const LAMBDA_BODIES: &[&str] = &["block", "numblock", "itblock"];

/// What one entry of an accumulator's contents stands for.
#[derive(Debug)]
pub enum Entry<'t> {
    /// A pushed value.
    Value(&'t Tree),
    /// The pushes one `each` makes on every pass.
    Loop {
        block: &'t Tree,
        values: Entries<'t>,
    },
    /// The pushes under one `if`, arm by arm.
    Branch {
        node: &'t Tree,
        then_values: Entries<'t>,
        else_values: Entries<'t>,
    },
    /// What a parameter holds on entry.
    Arrived { def_node: &'t Tree, name: String },
    /// The array a call evaluates to, with the noise run since.
    Built {
        node: &'t Tree,
        exposed: Vec<&'t Tree>,
    },
    /// The elements of an array copied in by `key`.
    Spliced { node: &'t Tree, key: &'static str },
    /// Where an arm takes the local away.
    Taken { node: &'t Tree },
    /// What `elements` become once `key` ran over them in place.
    Reshaped {
        key: String,
        fold_key: &'static str,
        elements: Entries<'t>,
    },
    /// What `elements` become once a `map!` stored what its block handed back.
    Mapped {
        block: &'t Tree,
        elements: Entries<'t>,
    },
    /// Values put in front of everything the local holds so far.
    Prepended { values: Entries<'t> },
}

pub type Entries<'t> = Vec<Rc<Entry<'t>>>;

fn value(node: &Tree) -> Rc<Entry<'_>> {
    Rc::new(Entry::Value(node))
}

/// A Ruby `Hash[Symbol, Array?]` in insertion order: a key whose value is
/// `None` is a local this walk no longer reads.
#[derive(Clone, Default)]
pub struct Found<'t>(Vec<(String, Option<Entries<'t>>)>);

impl<'t> Found<'t> {
    pub fn get(&self, name: &str) -> Option<&Entries<'t>> {
        self.0
            .iter()
            .find(|(k, _)| k == name)
            .and_then(|(_, v)| v.as_ref())
    }

    fn has_key(&self, name: &str) -> bool {
        self.0.iter().any(|(k, _)| k == name)
    }

    fn set(&mut self, name: &str, entries: Option<Entries<'t>>) {
        match self.0.iter_mut().find(|(k, _)| k == name) {
            Some(slot) => slot.1 = entries,
            None => self.0.push((name.to_string(), entries)),
        }
    }

    fn strike(&mut self, name: &str) {
        if self.has_key(name) {
            self.set(name, None);
        }
    }

    fn remove(&mut self, name: &str) {
        self.0.retain(|(k, _)| k != name);
    }

    fn keys(&self) -> Vec<String> {
        self.0.iter().map(|(k, _)| k.clone()).collect()
    }

    /// The names whose contents are still read.
    fn watched(&self) -> Vec<String> {
        self.0
            .iter()
            .filter(|(_, v)| v.is_some())
            .map(|(k, _)| k.clone())
            .collect()
    }

    fn fetch(&self, name: &str) -> Entries<'t> {
        self.get(name)
            .cloned()
            .unwrap_or_else(|| panic!("no contents for `{name}`"))
    }

    fn appended(&self, name: &str, more: Entries<'t>) -> Entries<'t> {
        let mut entries = self.fetch(name);
        entries.extend(more);
        entries
    }
}

/// An ordered `{ name => end }`, the readable locals and where each stops.
type Ends = Vec<(String, Option<usize>)>;

fn end_of(ends: &Ends, name: &str) -> Option<Option<usize>> {
    ends.iter().find(|(k, _)| k == name).map(|&(_, e)| e)
}

/// A list of statements, with the `begin` it is the children of.
#[derive(Clone, Copy)]
struct Lines<'a, 't> {
    items: &'a [&'t Tree],
    owner: Option<&'t Tree>,
}

/// What one walk of a whole source says, by node identity.
#[derive(Default)]
pub struct Analysis<'t> {
    pub at_reads: HashMap<Id, Entries<'t>>,
    pub final_: HashMap<Id, Vec<(String, Entries<'t>)>>,
    pub returned: HashSet<Id>,
    pub loops: HashMap<Id, Entries<'t>>,
    pub branches: HashSet<Id>,
    pub at_args: HashMap<Id, Entries<'t>>,
    pub kept: HashSet<Id>,
}

/// What a body appends to each positional parameter.
type Summary<'t> = Vec<Option<Entries<'t>>>;
type Builders<'t> = HashMap<String, Summary<'t>>;
type Table<'t> = HashMap<Option<Id>, Vec<((bool, String), Option<Summary<'t>>)>>;

pub fn body_of(def_node: &Tree) -> Option<&Tree> {
    def_node.node(if def_node.kind == "defs" { 3 } else { 2 })
}

fn args_of(def_node: &Tree) -> Option<&Tree> {
    def_node.node(if def_node.kind == "defs" { 2 } else { 1 })
}

fn statements(body: Option<&Tree>) -> Vec<&Tree> {
    match body {
        Some(body) if body.kind == "begin" || body.kind == "kwbegin" => nodes(body).collect(),
        Some(body) => vec![body],
        None => vec![],
    }
}

fn statements_owner(body: Option<&Tree>) -> Option<&Tree> {
    body.filter(|b| b.kind == "begin" || b.kind == "kwbegin")
}

fn name_of(node: &Tree) -> Option<String> {
    sym(node.children.first())
}

/// `each_entry`: every entry, however deeply nested.
pub fn each_entry<'t>(entries: &Entries<'t>, f: &mut impl FnMut(&Rc<Entry<'t>>)) {
    for entry in entries {
        f(entry);
        match &**entry {
            Entry::Branch {
                then_values,
                else_values,
                ..
            } => {
                each_entry(then_values, f);
                each_entry(else_values, f);
            }
            Entry::Loop { values, .. } | Entry::Prepended { values } => each_entry(values, f),
            Entry::Reshaped { elements, .. } | Entry::Mapped { elements, .. } => {
                each_entry(elements, f)
            }
            _ => {}
        }
    }
}

// ------------------------------------------------------------------ births ----

mod births {
    use super::*;

    pub(super) fn array_literal(node: Option<&Tree>) -> bool {
        node.is_some_and(|n| n.kind == "array" && nodes(n).all(|c| c.kind != "splat"))
    }

    fn built_call(node: &Tree) -> bool {
        node.kind == "send"
            || (node.kind == "block" && node.node(0).is_some_and(|c| c.kind == "send"))
    }

    fn seed_of<'t>(name: String, value: Option<&'t Tree>) -> Option<(String, Entries<'t>)> {
        let value = value?;
        if array_literal(Some(value)) {
            return Some((name, nodes(value).map(super::value).collect()));
        }
        built_call(value).then(|| {
            (
                name,
                vec![Rc::new(Entry::Built {
                    node: value,
                    exposed: Vec::new(),
                })],
            )
        })
    }

    /// `Births.seeds`.
    pub(super) fn seeds(statement: &Tree) -> Vec<(String, Entries<'_>)> {
        match statement.kind {
            "lvasgn" => name_of(statement)
                .and_then(|name| seed_of(name, statement.node(1)))
                .into_iter()
                .collect(),
            "masgn" => {
                let (Some(targets), Some(value)) = (statement.node(0), statement.node(1)) else {
                    return vec![];
                };
                let targets: Vec<&Tree> = nodes(targets).collect();
                let values: Vec<&Tree> = nodes(value).collect();
                if !array_literal(Some(value))
                    || targets.len() != values.len()
                    || !targets.iter().all(|t| t.kind == "lvasgn")
                {
                    return vec![];
                }
                targets
                    .iter()
                    .zip(values)
                    .filter_map(|(target, element)| seed_of(name_of(target)?, Some(element)))
                    .collect()
            }
            _ => vec![],
        }
    }

    /// `Births.born_first?`.
    pub(super) fn born_first(lines: &[&Tree], name: &str) -> bool {
        let Some(birth) = lines
            .iter()
            .position(|line| seeds(line).iter().any(|(seeded, _)| seeded == name))
        else {
            return false;
        };
        lines[..birth].iter().all(|line| mentions(line, name) == 0)
    }
}

// ----------------------------------------------------------------- appends ----

mod appends {
    use super::*;

    const RESHAPES: &[(&str, &str)] = &[("uniq!", "::Array#uniq"), ("compact!", "::Array#compact")];
    const MAPS: &[&str] = &["map!", "collect!"];

    fn appended_values(node: Option<&Tree>) -> Option<Entries<'_>> {
        let node = node.filter(|n| n.kind == "send")?;
        let args = arguments(node);
        if args.iter().any(|a| a.kind == "block_pass") {
            return None;
        }
        match method_name(node)?.as_str() {
            "<<" => (args.len() == 1).then(|| args.into_iter().map(value).collect()),
            "push" | "append" => Some(
                args.into_iter()
                    .map(|a| match (a.kind, a.node(0)) {
                        ("splat", Some(inner)) => Rc::new(Entry::Spliced {
                            node: inner,
                            key: "::Array#push",
                        }),
                        _ => value(a),
                    })
                    .collect(),
            ),
            "concat" => (!args.iter().any(|a| a.kind == "splat")).then(|| {
                args.into_iter()
                    .map(|a| {
                        Rc::new(Entry::Spliced {
                            node: a,
                            key: "::Array#concat",
                        })
                    })
                    .collect()
            }),
            "unshift" | "prepend" => (!args.is_empty() && !args.iter().any(|a| a.kind == "splat"))
                .then(|| {
                    vec![Rc::new(Entry::Prepended {
                        values: args.into_iter().map(value).collect(),
                    })]
                }),
            _ => None,
        }
    }

    fn added_onto<'t>(statement: &'t Tree, found: &Found<'t>) -> Option<(String, Entries<'t>)> {
        let target = statement.node(0)?;
        if target.kind != "lvasgn" || sym(statement.children.get(1)).as_deref() != Some("+") {
            return None;
        }
        let name = name_of(target)?;
        found.get(&name)?;
        let spliced = Rc::new(Entry::Spliced {
            node: statement.node(2)?,
            key: "::Array#+",
        });
        Some((name, vec![spliced]))
    }

    /// `Appends.push_onto`.
    pub(super) fn push_onto<'t>(
        statement: &'t Tree,
        found: &Found<'t>,
    ) -> Option<(String, Entries<'t>)> {
        if statement.kind == "op_asgn" {
            return added_onto(statement, found);
        }
        let mut values: Entries<'t> = Vec::new();
        let mut node = Some(statement);
        while let Some(appended) = appended_values(node) {
            values.splice(0..0, appended);
            node = node.and_then(|n| n.node(0));
        }
        if values.is_empty() {
            return None;
        }
        let name = lvar_name(node)?;
        found.get(&name)?;
        Some((name, values))
    }

    /// `Appends.changed`.
    pub(super) fn changed<'t>(
        statement: &'t Tree,
        found: &Found<'t>,
    ) -> Option<(String, Entries<'t>)> {
        if let Some((name, values)) = push_onto(statement, found) {
            let entries = found.appended(&name, values);
            return Some((name, entries));
        }
        if let Some((name, method, fold_key)) = reshaped_local(statement, found) {
            let reshaped = Entry::Reshaped {
                key: format!("::Array#{method}"),
                fold_key,
                elements: found.fetch(&name),
            };
            return Some((name, vec![Rc::new(reshaped)]));
        }
        let name = mapped_local(statement, found)?;
        let mapped = Entry::Mapped {
            block: statement,
            elements: found.fetch(&name),
        };
        Some((name, vec![Rc::new(mapped)]))
    }

    fn reshaped_local(statement: &Tree, found: &Found) -> Option<(String, String, &'static str)> {
        if statement.kind != "send" || !arguments(statement).is_empty() {
            return None;
        }
        let method = method_name(statement)?;
        let &(_, fold_key) = RESHAPES.iter().find(|(m, _)| *m == method)?;
        let name = lvar_name(statement.node(0))?;
        found.get(&name)?;
        Some((name, method, fold_key))
    }

    fn mapped_local(statement: &Tree, found: &Found) -> Option<String> {
        if !LAMBDA_BODIES.contains(&statement.kind) {
            return None;
        }
        let call = statement.node(0)?;
        if call.kind != "send"
            || !arguments(call).is_empty()
            || !method_name(call).is_some_and(|m| MAPS.contains(&m.as_str()))
        {
            return None;
        }
        let name = lvar_name(call.node(0))?;
        found.get(&name)?;
        let body = statement.node(2);
        let quiet = found
            .keys()
            .iter()
            .all(|local| body.is_none_or(|b| mentions(b, local) == 0));
        quiet.then_some(name)
    }
}

// ----------------------------------------------------------------- strikes ----

/// `Strikes.strike_held_element`.
fn strike_held_element(value: Option<&Tree>, found: &mut Found) {
    if !readers::element_read(value) {
        return;
    }
    if let Some(name) = value.and_then(|v| lvar_name(v.node(0))) {
        found.strike(&name);
    }
}

/// `Strikes.strike`: every local `node` names stops being readable, except
/// as the receiver of a call that only reads it.
fn strike(node: Option<&Tree>, found: &mut Found, closure: bool) {
    let Some(node) = node else { return };
    if SCOPES.contains(&node.kind) {
        return;
    }
    if CLOSURES.contains(&node.kind) {
        for child in nodes(node) {
            strike(Some(child), found, true);
        }
        return;
    }
    if node.kind == "lvasgn" {
        if let Some(name) = name_of(node) {
            found.strike(&name);
        }
        strike_held_element(node.node(1), found);
        strike(node.node(1), found, closure);
        return;
    }
    if ASSIGNMENTS.contains(&node.kind) {
        let last = node
            .children
            .len()
            .checked_sub(1)
            .and_then(|i| node.node(i));
        strike_held_element(last, found);
    }
    if !closure && readers::scalar_mapped_read(node) {
        for argument in arguments(node) {
            if readers::binary(node) && argument.kind == "lvar" {
                continue;
            }
            strike(Some(argument), found, closure);
        }
        return;
    }
    if !closure && readers::reads_arguments(node) {
        strike(node.node(0), found, closure);
        for argument in arguments(node) {
            if argument.kind != "lvar" {
                strike(Some(argument), found, closure);
            }
        }
        return;
    }
    if !closure
        && node.kind == "send"
        && readers::read(node)
        && node.node(0).is_some_and(|r| r.kind == "lvar")
    {
        for argument in arguments(node) {
            if readers::binary(node) && argument.kind == "lvar" {
                continue;
            }
            strike(Some(argument), found, closure);
        }
        return;
    }
    if node.kind == "send" && readers::element_read(node.node(0)) {
        let query =
            method_name(node).is_some_and(|m| readers::ELEMENT_QUERIES.contains(&m.as_str()));
        if !query && !readers::scalar_read_of_slice(node) {
            strike(node.node(0).and_then(|r| r.node(0)), found, closure);
        }
        for child in nodes(node).skip(usize::from(node.node(0).is_some())) {
            strike(Some(child), found, closure);
        }
        return;
    }
    if node.kind == "lvar" {
        if let Some(name) = name_of(node) {
            found.strike(&name);
        }
        return;
    }
    for child in nodes(node) {
        if !(!closure && readers::operand(node, child)) {
            strike(Some(child), found, closure);
        }
    }
}

// ------------------------------------------------------------------- noise ----

mod noise {
    use super::*;

    const LITERALS: &[&str] = &[
        "int", "float", "str", "sym", "nil", "true", "false", "rational", "complex",
    ];
    const QUIET: &[&str] = &[
        "self", "lvar", "lvasgn", "array", "begin", "and", "or", "if", "irange", "erange", "splat",
        "const",
    ];
    const AFTER_CHILDREN: &[&str] = &[
        "send", "csend", "yield", "super", "zsuper", "ivasgn", "gvasgn", "cvasgn", "casgn", "dstr",
        "dsym", "xstr",
    ];

    fn held(node: Option<&Tree>, locals: &[String]) -> bool {
        let Some(node) = node else { return false };
        match node.kind {
            "lvar" => name_of(node).is_some_and(|n| locals.contains(&n)),
            kind if LITERALS.contains(&kind) => true,
            "begin" => node.children.len() == 1 && held(node.node(0), locals),
            "send" | "csend" => held(node.node(0), locals),
            _ => false,
        }
    }

    fn quiet(node: &Tree, locals: &[String]) -> bool {
        if LITERALS.contains(&node.kind) || QUIET.contains(&node.kind) {
            return true;
        }
        matches!(node.kind, "send" | "csend") && held(node.node(0), locals)
    }

    pub(super) fn points<'t>(node: &'t Tree, locals: &[String], found: &mut Vec<&'t Tree>) {
        if !quiet(node, locals) {
            found.push(node);
        }
        for child in nodes(node) {
            points(child, locals, found);
        }
    }

    fn contains(outer: &Tree, inner: &Tree) -> bool {
        std::ptr::eq(outer, inner) || nodes(outer).any(|child| contains(child, inner))
    }

    fn before<'t>(statement: &'t Tree, site: &Tree, locals: &[String]) -> Vec<&'t Tree> {
        let start = expression_begin(site);
        let mut all = Vec::new();
        points(statement, locals, &mut all);
        all.into_iter()
            .filter(|point| {
                let end = expression_end(point);
                match (start, end) {
                    (Some(start), Some(end)) => {
                        end <= start
                            || (contains(point, site) && !AFTER_CHILDREN.contains(&point.kind))
                    }
                    _ => true,
                }
            })
            .collect()
    }

    pub(super) fn expose<'t>(elements: &Entries<'t>, noise: &[&'t Tree]) -> Entries<'t> {
        if noise.is_empty() {
            return elements.clone();
        }
        elements
            .iter()
            .map(|element| match &**element {
                Entry::Built { node, exposed } => {
                    let mut exposed = exposed.clone();
                    exposed.extend_from_slice(noise);
                    Rc::new(Entry::Built { node, exposed })
                }
                Entry::Reshaped {
                    key,
                    fold_key,
                    elements,
                } => Rc::new(Entry::Reshaped {
                    key: key.clone(),
                    fold_key,
                    elements: expose(elements, noise),
                }),
                Entry::Mapped { block, elements } => Rc::new(Entry::Mapped {
                    block,
                    elements: expose(elements, noise),
                }),
                _ => element.clone(),
            })
            .collect()
    }

    /// `Noise.heard`.
    pub(super) fn heard<'t>(
        statement: &'t Tree,
        site: &Tree,
        contents: &Found<'t>,
        elements: &Entries<'t>,
    ) -> Entries<'t> {
        expose(elements, &before(statement, site, &contents.keys()))
    }

    pub(super) fn expose_names<'t>(contents: &mut Found<'t>, names: &[String], noise: &[&'t Tree]) {
        for name in names {
            let exposed = expose(&contents.fetch(name), noise);
            contents.set(name, Some(exposed));
        }
    }
}

// --------------------------------------------------------- returned values ----

mod returned_values {
    use super::*;

    fn value_children(node: &Tree) -> Vec<&Tree> {
        match node.kind {
            "begin" | "kwbegin" | "when" | "in_pattern" => node
                .children
                .len()
                .checked_sub(1)
                .and_then(|i| node.node(i))
                .into_iter()
                .collect(),
            "if" | "case" | "case_match" => node
                .children
                .iter()
                .skip(1)
                .filter_map(|c| match c {
                    steep_syntax::Child::Node(t) => Some(t),
                    _ => None,
                })
                .collect(),
            _ => vec![],
        }
    }

    fn each_tail<'t>(node: Option<&'t Tree>, f: &mut impl FnMut(&'t Tree)) {
        let Some(node) = node else { return };
        if SCOPES.contains(&node.kind) {
            return;
        }
        if node.kind == "return" {
            if node.children.len() == 1 {
                each_tail(node.node(0), f);
            } else {
                f(node);
            }
            return;
        }
        let children = value_children(node);
        if children.is_empty() || node.kind == "or" || node.kind == "and" {
            f(node);
        } else {
            for child in children {
                each_tail(Some(child), f);
            }
        }
    }

    fn each_return<'t>(node: &'t Tree, f: &mut impl FnMut(&'t Tree)) {
        if SCOPES.contains(&node.kind) {
            return;
        }
        if LAMBDA_BODIES.contains(&node.kind) && node.node(0).is_some_and(|c| c.kind == "lambda") {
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

    /// `ReturnedValues.each_value`, without `logic:`.
    pub(super) fn each_value<'t>(body: &'t Tree, f: &mut impl FnMut(&'t Tree)) {
        each_tail(Some(body), f);
        let mut returns = Vec::new();
        each_return(body, &mut |r| returns.push(r));
        for returned in returns {
            each_tail(Some(returned), f);
        }
    }
}

// ------------------------------------------------------------ the analysis ----

fn entry_params(def_node: &Tree) -> Vec<String> {
    let Some(args) = args_of(def_node) else {
        return vec![];
    };
    nodes(args)
        .filter(|arg| {
            matches!(
                arg.kind,
                "restarg" | "arg" | "optarg" | "kwarg" | "kwoptarg"
            )
        })
        .filter_map(name_of)
        .collect()
}

fn positionals_of(def_node: &Tree) -> Option<Vec<String>> {
    let args = args_of(def_node)?;
    if !nodes(args).all(|a| a.kind == "arg") {
        return None;
    }
    nodes(args).map(name_of).collect()
}

fn returned_local(statement: Option<&Tree>) -> Option<String> {
    let statement = statement?;
    let node = if statement.kind == "return" {
        statement.node(0)
    } else {
        Some(statement)
    };
    lvar_name(node)
}

fn jumps(node: &Tree) -> bool {
    let mut found = false;
    each_node(node, &mut |child| found |= JUMPS.contains(&child.kind));
    found
}

fn jumps_back(node: &Tree) -> bool {
    let mut found = false;
    each_node(node, &mut |child| found |= child.kind == "retry");
    found
}

fn each_call_in<'t>(node: Option<&'t Tree>, f: &mut impl FnMut(&'t Tree)) {
    let Some(node) = node else { return };
    if SCOPES.contains(&node.kind) || REPEATS.contains(&node.kind) {
        return;
    }
    if CLOSURES.contains(&node.kind) {
        return each_call_in(node.node(0), f);
    }
    if node.kind == "for" {
        return each_call_in(node.node(1), f);
    }
    if node.kind == "send" {
        f(node);
    }
    for child in nodes(node) {
        each_call_in(Some(child), f);
    }
}

/// `handed_arguments`: the locals this statement hands to a call made once,
/// and names nowhere else.
fn handed_arguments<'t>(statement: &'t Tree, found: &Found<'t>) -> Vec<&'t Tree> {
    let mut candidates: Vec<&'t Tree> = Vec::new();
    if !jumps_back(statement) {
        each_call_in(Some(statement), &mut |child| {
            if readers::reads_arguments(child) {
                return;
            }
            for argument in argument_values(&arguments(child)) {
                if lvar_name(Some(argument)).is_some_and(|n| found.get(&n).is_some()) {
                    candidates.push(argument);
                }
            }
        });
    }
    if statement.kind == "ivasgn" {
        if let Some(value) = statement.node(1) {
            if lvar_name(Some(value)).is_some_and(|n| found.get(&n).is_some()) {
                candidates.push(value);
            }
        }
    }
    candidates
        .into_iter()
        .filter(|a| name_of(a).is_some_and(|n| mentions(statement, &n) == 1))
        .collect()
}

fn each_collection(statement: &Tree) -> Option<&Tree> {
    if statement.kind != "block" {
        return None;
    }
    let call = statement.node(0)?;
    let shape = (method_name(call)?, call.children.len());
    let iterates =
        call.kind == "send" && matches!((shape.0.as_str(), shape.1), ("each", 2) | ("scan", 3));
    if iterates {
        call.node(0)
    } else {
        None
    }
}

fn looped_local(statement: &Tree, found: &Found) -> Option<String> {
    let collection = each_collection(statement)?;
    let each = statement
        .node(0)
        .and_then(method_name)
        .is_some_and(|m| m == "each");
    let name = lvar_name(Some(collection)).filter(|_| each)?;
    found.get(&name).map(|_| name)
}

fn block_param(args: Option<&Tree>) -> Option<String> {
    let args = args.filter(|a| a.kind == "args" && a.children.len() == 1)?;
    let mut param = args.node(0)?;
    if param.kind == "procarg0" && param.children.len() == 1 {
        if let Some(inner) = param.node(0) {
            param = inner;
        }
    }
    match param.kind {
        "arg" | "procarg0" => name_of(param),
        _ => None,
    }
}

type Counted<'t> = (Vec<(String, Rc<Entry<'t>>)>, HashSet<String>);

/// `pushes_in`: the pushes a straight line of a body this walk reads but
/// does not own makes, and the watched locals it names otherwise.
fn pushes_in<'t>(
    lines: &[&'t Tree],
    found: &Found<'t>,
    watched: &[String],
) -> (Vec<(String, Entries<'t>)>, HashSet<String>) {
    let mut pushes: Vec<(String, Entries<'t>)> = Vec::new();
    let mut mentioned = HashSet::default();
    let push =
        |pushes: &mut Vec<(String, Entries<'t>)>, name: String, more: Entries<'t>| match pushes
            .iter_mut()
            .find(|(k, _)| *k == name)
        {
            Some(slot) => slot.1.extend(more),
            None => pushes.push((name, more)),
        };
    for &line in lines {
        if let Some((name, values)) = appends::push_onto(line, found) {
            for value in &values {
                let flat: Vec<&Tree> = match &**value {
                    Entry::Prepended { values } => values
                        .iter()
                        .filter_map(|v| match &**v {
                            Entry::Value(node) => Some(*node),
                            _ => None,
                        })
                        .collect(),
                    Entry::Spliced { node, .. } | Entry::Value(node) => vec![*node],
                    _ => vec![],
                };
                for node in flat {
                    mentioned.extend(readers::names_beyond_copies(node, watched));
                }
            }
            push(&mut pushes, name, values);
        } else if let Some((entries, inner)) =
            branch_in(line, found, watched).or_else(|| loop_onto(line, found))
        {
            mentioned.extend(inner);
            for (name, entry) in entries {
                push(&mut pushes, name, vec![entry]);
            }
        } else {
            mentioned.extend(readers::names_beyond_copies(line, watched));
        }
    }
    (pushes, mentioned)
}

/// `loop_onto`: an `each` whose body pushes onto watched locals in a
/// straight line of its own.
fn loop_onto<'t>(statement: &'t Tree, found: &Found<'t>) -> Option<Counted<'t>> {
    each_collection(statement)?;
    let call = statement.node(0)?;
    let args = statement.node(1);
    let body = statement.node(2);
    let param = block_param(args);
    let watched = found.watched();
    let has_args = args.is_some_and(|a| !a.children.is_empty());
    if (param.is_none() && has_args) || param.as_ref().is_some_and(|p| watched.contains(p)) {
        return None;
    }
    let over = looped_local(statement, found);
    let lines = statements(body);
    if lines.is_empty() || lines.iter().any(|line| jumps(line)) {
        return None;
    }
    let (pushes, mut mentioned) = pushes_in(&lines, found, &watched);
    if pushes.is_empty() && over.is_none() {
        return None;
    }
    if over.is_none() {
        mentioned.extend(names_in(Some(call), &watched));
    }
    if over
        .as_ref()
        .is_some_and(|o| pushes.iter().any(|(k, _)| k == o))
    {
        return None;
    }
    let loops = pushes
        .into_iter()
        .filter(|(name, _)| !mentioned.contains(name))
        .map(|(name, values)| {
            (
                name,
                Rc::new(Entry::Loop {
                    block: statement,
                    values,
                }),
            )
        })
        .collect();
    Some((loops, mentioned))
}

fn branch_onto<'t>(statement: &'t Tree, found: &Found<'t>) -> Option<Counted<'t>> {
    branch_in(statement, found, &found.watched())
}

fn branch_in<'t>(
    statement: &'t Tree,
    found: &Found<'t>,
    watched: &[String],
) -> Option<Counted<'t>> {
    if statement.kind != "if" || jumps(statement) {
        return None;
    }
    let mut mentioned = names_in(statement.node(0), watched);
    let mut arms = Vec::new();
    for clause in [statement.node(1), statement.node(2)] {
        let (pushes, inner) = pushes_in(&statements(clause), found, watched);
        mentioned.extend(inner);
        arms.push(pushes);
    }
    let mut names: Vec<String> = Vec::new();
    for (name, _) in arms.iter().flatten() {
        if !names.contains(name) && !mentioned.contains(name) {
            names.push(name.clone());
        }
    }
    if names.is_empty() {
        return None;
    }
    let arm = |index: usize, name: &str| -> Entries<'t> {
        arms[index]
            .iter()
            .find(|(k, _)| k == name)
            .map(|(_, v)| v.clone())
            .unwrap_or_default()
    };
    let branches = names
        .iter()
        .map(|name| {
            (
                name.clone(),
                Rc::new(Entry::Branch {
                    node: statement,
                    then_values: arm(0, name),
                    else_values: arm(1, name),
                }),
            )
        })
        .collect();
    Some((branches, mentioned))
}

/// `taken_in_arm`: an `if` whose condition leaves watched locals readable
/// and whose arms take them away.
fn taken_in_arm<'t>(
    statement: &'t Tree,
    found: &Found<'t>,
) -> Option<Vec<(String, Rc<Entry<'t>>)>> {
    if statement.kind != "if" || jumps(statement) {
        return None;
    }
    let watched = found.watched();
    if watched.is_empty() {
        return None;
    }
    let mut kept = Found::default();
    for name in &watched {
        kept.set(name, Some(Vec::new()));
    }
    strike(statement.node(0), &mut kept, false);
    let clauses: Vec<Option<&Tree>> = (1..statement.children.len())
        .map(|i| statement.node(i))
        .collect();
    let arms: Vec<Found> = clauses
        .iter()
        .map(|&clause| {
            let mut probe = kept.clone();
            strike(clause, &mut probe, false);
            for name in clause.map(|c| last_reads(c, &kept)).unwrap_or_default() {
                if kept.has_key(&name) {
                    let held = kept.get(&name).cloned();
                    probe.set(&name, held);
                }
            }
            probe
        })
        .collect();
    let taken: Vec<(String, Rc<Entry<'t>>)> = kept
        .0
        .iter()
        .filter(|(name, elements)| {
            elements.is_some() && arms.iter().any(|arm| arm.get(name).is_none())
        })
        .map(|(name, _)| {
            let values: Vec<Entries<'t>> = arms
                .iter()
                .map(|arm| {
                    if arm.get(name).is_some() {
                        vec![]
                    } else {
                        vec![Rc::new(Entry::Taken { node: statement })]
                    }
                })
                .collect();
            let mut values = values.into_iter();
            let branch = Entry::Branch {
                node: statement,
                then_values: values.next().unwrap_or_default(),
                else_values: values.next().unwrap_or_default(),
            };
            (name.clone(), Rc::new(branch))
        })
        .collect();
    (!taken.is_empty()).then_some(taken)
}

fn contains(node: &Tree, target: &Tree) -> bool {
    std::ptr::eq(node, target) || nodes(node).any(|child| contains(child, target))
}

fn modifier(node: &Tree) -> bool {
    if !matches!(
        node.kind,
        "if" | "while" | "until" | "while_post" | "until_post"
    ) {
        return false;
    }
    let Some(loc) = node.loc.as_ref() else {
        return false;
    };
    match (loc.get("keyword"), loc.expression) {
        (Some(keyword), Some(expression)) => keyword.begin > expression.begin,
        _ => false,
    }
}

fn under_modifier(node: &Tree, target: &Tree) -> bool {
    if std::ptr::eq(node, target) {
        return false;
    }
    nodes(node)
        .any(|child| contains(child, target) && (modifier(node) || under_modifier(child, target)))
}

fn block_reads_in<'t>(node: &'t Tree, found: &Found, reads: &mut Vec<&'t Tree>) {
    if SCOPES.contains(&node.kind) || REPEATS.contains(&node.kind) {
        return;
    }
    if CLOSURES.contains(&node.kind) {
        let Some(call) = node.node(0) else { return };
        if node.kind == "block"
            && call.kind == "send"
            && call.children.len() == 2
            && readers::block_read(call, found)
        {
            reads.push(call);
        }
        return block_reads_in(call, found, reads);
    }
    if readers::symbol_block_read(node, found) {
        reads.push(node);
    }
    for child in nodes(node) {
        block_reads_in(child, found, reads);
    }
}

fn mention_nodes<'t>(node: &'t Tree, name: &str) -> Vec<&'t Tree> {
    let mut found = Vec::new();
    each_node(node, &mut |child| {
        if (child.kind == "lvar" || child.kind == "lvasgn")
            && name_of(child).as_deref() == Some(name)
        {
            found.push(child);
        }
    });
    found
}

/// `last_reads`: the watched locals whose block read in `node` is the last
/// read of them there.
fn last_reads(node: &Tree, found: &Found) -> Vec<String> {
    let mut reads = Vec::new();
    block_reads_in(node, found, &mut reads);
    let mut by_name: Vec<(String, Vec<&Tree>)> = Vec::new();
    for call in reads {
        let Some(name) = lvar_name(call.node(0)) else {
            continue;
        };
        match by_name.iter_mut().find(|(k, _)| *k == name) {
            Some(slot) => slot.1.push(call),
            None => by_name.push((name, vec![call])),
        }
    }
    by_name
        .into_iter()
        .filter_map(|(name, calls)| {
            let [call] = calls[..] else { return None };
            if under_modifier(node, call) {
                return None;
            }
            let start = expression_begin(call)?;
            let receiver = call.node(0);
            let others = mention_nodes(node, &name)
                .into_iter()
                .filter(|m| !receiver.is_some_and(|r| std::ptr::eq(r, *m)));
            let all = others.into_iter().all(|mention| {
                expression_end(mention).is_some_and(|end| end <= start)
                    && readers::mapped_read_of(node, mention, false)
            });
            all.then_some(name)
        })
        .collect()
}

/// `consume`: strikes what `node` names but a local whose block read in it
/// is its last read.
fn consume(node: &Tree, found: &mut Found, handed: Option<&mut Vec<String>>) {
    let names = if handed.is_some() {
        last_reads(node, found)
    } else {
        vec![]
    };
    let kept: Vec<(String, Option<Entries>)> = names
        .iter()
        .map(|name| (name.clone(), found.get(name).cloned()))
        .collect();
    strike(Some(node), found, false);
    for (name, elements) in kept {
        found.set(&name, elements);
    }
    if let Some(handed) = handed {
        for name in names {
            if !handed.contains(&name) {
                handed.push(name);
            }
        }
    }
}

/// `builds_onto`: a call to a body this walk has, handing it locals it only
/// appends to.
fn builds_onto<'t>(
    statement: &'t Tree,
    found: &Found<'t>,
    builders: &Builders<'t>,
) -> Option<Vec<(String, Entries<'t>)>> {
    if statement.kind != "send" || statement.node(0).is_some() {
        return None;
    }
    let summary = builders.get(&method_name(statement)?)?;
    let args = arguments(statement);
    if args.len() != summary.len()
        || args
            .iter()
            .any(|a| a.kind == "splat" || a.kind == "block_pass")
    {
        return None;
    }
    let mut built: Vec<(String, Entries<'t>)> = Vec::new();
    for (index, argument) in args.iter().enumerate() {
        let Some(elements) = &summary[index] else {
            continue;
        };
        let Some(name) = lvar_name(Some(argument)) else {
            continue;
        };
        if found.get(&name).is_none() {
            continue;
        }
        if built.iter().any(|(k, _)| *k == name) {
            return None;
        }
        built.push((name, elements.clone()));
    }
    (!built.is_empty()).then_some(built)
}

/// `read`: one statement of the straight line. It seeds a local, pushes
/// onto one, or only takes locals away.
fn read<'t>(
    statement: &'t Tree,
    found: &mut Found<'t>,
    builders: &Builders<'t>,
    mut handed: Option<&mut Vec<String>>,
) {
    if let Some(handed) = handed.as_deref() {
        for name in handed {
            if found.get(name).is_some()
                && !names_in(Some(statement), std::slice::from_ref(name)).is_empty()
            {
                found.set(name, None);
            }
        }
    }

    let seeds = births::seeds(statement);
    if !seeds.is_empty() {
        strike_held_element(statement.node(1), found);
        if let Some(value) = statement.node(1) {
            consume(value, found, handed.as_deref_mut());
        }
        for (name, elements) in seeds {
            let struck = found.has_key(&name) && found.get(&name).is_none();
            found.set(&name, if struck { None } else { Some(elements) });
        }
        return;
    }

    if let Some((name, entries)) = appends::changed(statement, found) {
        found.set(&name, Some(entries));
        return;
    }

    if let Some((entries, mentioned)) =
        loop_onto(statement, found).or_else(|| branch_onto(statement, found))
    {
        for name in &mentioned {
            found.strike(name);
        }
        for (name, entry) in entries {
            if found.get(&name).is_some() {
                let more = found.appended(&name, vec![entry]);
                found.set(&name, Some(more));
            }
        }
        return;
    }

    if let Some(taken) = taken_in_arm(statement, found) {
        let held: Vec<(String, Entries<'t>)> = taken
            .into_iter()
            .map(|(name, branch)| {
                let more = found.appended(&name, vec![branch]);
                (name, more)
            })
            .collect();
        consume(statement, found, handed.as_deref_mut());
        for (name, entries) in held {
            found.set(&name, Some(entries));
        }
        return;
    }

    if let Some(built) = builds_onto(statement, found, builders) {
        for (name, elements) in &built {
            let more = found.appended(name, elements.clone());
            found.set(name, Some(more));
        }
        for argument in arguments(statement) {
            let onto =
                lvar_name(Some(argument)).is_some_and(|n| built.iter().any(|(k, _)| *k == n));
            if !onto {
                strike(Some(argument), found, false);
            }
        }
        return;
    }

    if let Some(handed) = handed.as_deref_mut() {
        let handed_now = handed_arguments(statement, found);
        if !handed_now.is_empty() {
            let names: Vec<String> = handed_now.iter().filter_map(|a| name_of(a)).collect();
            let kept: Vec<(String, Option<Entries<'t>>)> = names
                .iter()
                .map(|name| (name.clone(), found.get(name).cloned()))
                .collect();
            consume(statement, found, Some(handed));
            for (name, elements) in kept {
                found.set(&name, elements);
            }
            for name in names {
                if !handed.contains(&name) {
                    handed.push(name);
                }
            }
            return;
        }
    }

    consume(statement, found, handed);
}

/// `read_lines`: where each local stops being readable.
fn read_lines<'t>(
    lines: &[&'t Tree],
    found: &mut Found<'t>,
    builders: &Builders<'t>,
    mut handed: Option<&mut Vec<String>>,
) -> Vec<(String, usize)> {
    let mut ends: Vec<(String, usize)> = Vec::new();
    for (index, &statement) in lines.iter().enumerate() {
        let live = found.watched();
        read(statement, found, builders, handed.as_deref_mut());
        for name in live {
            if found.get(&name).is_none() && !ends.iter().any(|(k, _)| *k == name) {
                ends.push((name, index));
            }
        }
    }
    ends
}

fn ends_lookup(ends: &[(String, usize)], name: &str) -> Option<usize> {
    ends.iter().find(|(k, _)| k == name).map(|&(_, e)| e)
}

/// `in_body`: every local of the method's own straight line whose contents
/// this can read, up to the statement that takes them away.
fn in_body<'t>(def_node: &'t Tree, builders: &Builders<'t>) -> Ends {
    let Some(body) = body_of(def_node) else {
        return vec![];
    };
    let mut found = Found::default();
    for name in entry_params(def_node) {
        found.set(
            &name,
            Some(vec![Rc::new(Entry::Arrived {
                def_node,
                name: name.clone(),
            })]),
        );
    }
    let mut handed: Vec<String> = Vec::new();
    let lines = statements(Some(body));
    let returned = returned_local(lines.last().copied());
    let read_up_to = if returned.is_some() {
        &lines[..lines.len() - 1]
    } else {
        &lines[..]
    };
    let mut ends = read_lines(read_up_to, &mut found, builders, Some(&mut handed));
    if let Some(returned) = &returned {
        if handed.contains(returned)
            && found.get(returned).is_some()
            && ends_lookup(&ends, returned).is_none()
        {
            ends.push((returned.clone(), lines.len() - 1));
        }
    }
    found
        .0
        .iter()
        .filter_map(|(name, pushes)| {
            let end = ends_lookup(&ends, name);
            (pushes.is_some() || end.is_some()).then(|| (name.clone(), end))
        })
        .collect()
}

/// `local_to?`: what `name` holds in `lines` is theirs alone.
fn local_to(def_node: &Tree, lines: Lines, name: &str) -> bool {
    let parameter = args_of(def_node)
        .is_some_and(|args| nodes(args).any(|arg| name_of(arg).as_deref() == Some(name)));
    let body = body_of(def_node);
    let in_lines: usize = lines.items.iter().map(|line| mentions(line, name)).sum();
    if !parameter && body.map_or(0, |b| mentions(b, name)) == in_lines {
        return true;
    }
    births::born_first(lines.items, name) && named_only_before(body, lines.items, lines.owner, name)
}

/// `in_lines`: the locals born in one nested list of statements that this
/// can read, named nowhere else in the method.
fn in_lines<'t>(def_node: &'t Tree, lines: Lines<'_, 't>, builders: &Builders<'t>) -> Ends {
    let mut found = Found::default();
    let mut handed = Vec::new();
    let ends = read_lines(lines.items, &mut found, builders, Some(&mut handed));
    found
        .0
        .iter()
        .filter_map(|(name, pushes)| {
            let end = ends_lookup(&ends, name);
            ((pushes.is_some() || end.is_some()) && local_to(def_node, lines, name))
                .then(|| (name.clone(), end))
        })
        .collect()
}

/// `appends_in`: what one body appends to each of its parameters.
fn appends_in(def_node: &Tree) -> Option<Summary<'_>> {
    let body = body_of(def_node)?;
    let names = positionals_of(def_node)?;
    if names.is_empty() {
        return None;
    }
    let reach = reach_outliving(&[body], &names);
    if names.iter().any(|name| reach.includes(name)) {
        return None;
    }
    let mut found = Found::default();
    for name in &names {
        found.set(name, Some(Vec::new()));
    }
    let lines = statements(Some(body));
    let returned = returned_local(lines.last().copied());
    for (index, &statement) in lines.iter().enumerate() {
        if index == lines.len() - 1 && returned.is_some() {
            continue;
        }
        read(statement, &mut found, &HashMap::default(), None);
    }
    let mut counted = false;
    for (_, pushes) in &found.0 {
        if let Some(pushes) = pushes {
            each_entry(pushes, &mut |entry| {
                counted |= matches!(
                    &**entry,
                    Entry::Loop { .. }
                        | Entry::Branch { .. }
                        | Entry::Spliced { .. }
                        | Entry::Prepended { .. }
                );
            });
        }
    }
    if counted {
        return None;
    }
    let summary: Summary = names
        .iter()
        .map(|name| found.get(name).filter(|p| !p.is_empty()).cloned())
        .collect();
    summary.iter().any(Option::is_some).then_some(summary)
}

fn builders_in<'t>(node: &'t Tree, owner: Option<Id>, table: &mut Table<'t>) {
    if node.kind == "def" || node.kind == "defs" {
        let singleton = node.kind == "defs";
        let name = sym(node.children.get(if singleton { 1 } else { 0 })).unwrap_or_default();
        let key = (singleton, name);
        let methods = table.entry(owner).or_default();
        match methods.iter_mut().find(|(k, _)| *k == key) {
            Some(slot) => slot.1 = None,
            None => methods.push((key, appends_in(node))),
        }
        return;
    }
    let inner = if SCOPES.contains(&node.kind) {
        Some(node as Id)
    } else {
        owner
    };
    for child in nodes(node) {
        builders_in(child, inner, table);
    }
}

fn builders_for<'t>(table: &Table<'t>, owner: Option<Id>, def_node: &Tree) -> Builders<'t> {
    let singleton = def_node.kind == "defs";
    let mut found = HashMap::default();
    if let Some(methods) = table.get(&owner) {
        for ((kind, name), summary) in methods {
            if *kind == singleton {
                if let Some(summary) = summary {
                    found.insert(name.clone(), summary.clone());
                }
            }
        }
    }
    found
}

fn each_def_with_owner<'t>(
    node: &'t Tree,
    owner: Option<Id>,
    f: &mut impl FnMut(&'t Tree, Option<Id>),
) {
    if node.kind == "def" || node.kind == "defs" {
        f(node, owner);
        if let Some(body) = body_of(node) {
            each_def_with_owner(body, owner, f);
        }
        return;
    }
    let inner = if SCOPES.contains(&node.kind) {
        Some(node as Id)
    } else {
        owner
    };
    for child in nodes(node) {
        each_def_with_owner(child, inner, f);
    }
}

/// `each_line_list`: the method's own straight line, then every nested one.
fn each_line_list(def_node: &Tree) -> Vec<(Vec<&Tree>, Option<&Tree>, bool)> {
    let Some(body) = body_of(def_node) else {
        return vec![];
    };
    let mut lists = vec![(statements(Some(body)), statements_owner(Some(body)), true)];
    each_node(body, &mut |node| {
        if (node.kind == "begin" || node.kind == "kwbegin") && !std::ptr::eq(node, body) {
            lists.push((nodes(node).collect(), Some(node), false));
        }
    });
    lists
}

/// `unstruck_condition`: the condition of an `if` statement, or of one a
/// statement assigns, where an arm took `names` away and the condition only
/// reads them.
fn unstruck_condition<'t>(statement: &'t Tree, names: &[String]) -> Option<&'t Tree> {
    if names.is_empty() {
        return None;
    }
    let value = assigned_value(statement)?;
    if value.kind != "if" {
        return None;
    }
    let condition = value.node(0)?;
    let mut probe = Found::default();
    for name in names {
        probe.set(name, Some(Vec::new()));
    }
    strike(Some(condition), &mut probe, false);
    probe
        .0
        .iter()
        .all(|(_, v)| v.is_some())
        .then_some(condition)
}

/// What `replay` hands its caller for each statement.
struct Step<'t> {
    statement: &'t Tree,
    pushed: Vec<String>,
    contents: Found<'t>,
}

/// `replay`: one body's statements, each with the names it pushes onto and
/// the contents of every readable local after it. `None` where this vouches
/// for no local.
fn replay<'t>(
    def_node: &'t Tree,
    lines: Lines<'_, 't>,
    top: bool,
    builders: &Builders<'t>,
    reach: &Reach,
    steps: &mut Vec<Step<'t>>,
) -> Option<Ends> {
    let readable: Ends = if top {
        in_body(def_node, builders)
    } else {
        in_lines(def_node, lines, builders)
    }
    .into_iter()
    .filter(|(name, _)| !reach.includes(name))
    .collect();
    if readable.is_empty() {
        return None;
    }
    let mut contents = Found::default();
    if top {
        for name in entry_params(def_node) {
            if end_of(&readable, &name).is_some() {
                contents.set(
                    &name,
                    Some(vec![Rc::new(Entry::Arrived {
                        def_node,
                        name: name.clone(),
                    })]),
                );
            }
        }
    }
    let mut ended: Vec<String> = Vec::new();
    for (index, &statement) in lines.items.iter().enumerate() {
        let ending: Vec<String> = readable
            .iter()
            .filter(|(_, end)| *end == Some(index))
            .map(|(name, _)| name.clone())
            .collect();
        if let Some(condition) = unstruck_condition(statement, &ending) {
            steps.push(Step {
                statement: condition,
                pushed: vec![],
                contents: contents.clone(),
            });
        }
        for name in ending {
            if !ended.contains(&name) {
                ended.push(name);
            }
        }
        for name in &ended {
            contents.remove(name);
        }

        let seeds: Vec<(String, Entries<'t>)> = births::seeds(statement)
            .into_iter()
            .filter(|(name, _)| end_of(&readable, name).is_some() && !ended.contains(name))
            .collect();
        if !seeds.is_empty() {
            around(statement, &mut contents, &[], steps);
            for (name, elements) in seeds {
                contents.set(&name, Some(elements));
            }
            continue;
        }

        let mut pushed: Vec<String> = Vec::new();
        if let Some(built) = builds_onto(statement, &contents, builders) {
            for (name, elements) in built {
                let more = contents.appended(&name, elements);
                contents.set(&name, Some(more));
                pushed.push(name);
            }
        } else if let Some((entries, mentioned)) =
            loop_onto(statement, &contents).or_else(|| branch_onto(statement, &contents))
        {
            for (name, entry) in entries {
                if mentioned.contains(&name) {
                    continue;
                }
                let more = contents.appended(&name, vec![entry]);
                contents.set(&name, Some(more));
                pushed.push(name);
            }
        } else if let Some((name, entries)) = appends::changed(statement, &contents) {
            contents.set(&name, Some(entries));
            pushed.push(name);
        } else if let Some(taken) = taken_in_arm(statement, &contents) {
            if let Some(predicate) = statement.node(0) {
                steps.push(Step {
                    statement: predicate,
                    pushed: vec![],
                    contents: contents.clone(),
                });
            }
            for (name, branch) in taken {
                let more = contents.appended(&name, vec![branch]);
                contents.set(&name, Some(more));
                pushed.push(name);
            }
        }
        around(statement, &mut contents, &pushed, steps);
    }
    Some(readable)
}

/// `Noise.around`: the step for `statement`, with the pushed locals exposed
/// to its noise before and every local after.
fn around<'t>(
    statement: &'t Tree,
    contents: &mut Found<'t>,
    pushed: &[String],
    steps: &mut Vec<Step<'t>>,
) {
    let mut noise = Vec::new();
    noise::points(statement, &contents.keys(), &mut noise);
    noise::expose_names(contents, pushed, &noise);
    steps.push(Step {
        statement,
        pushed: pushed.to_vec(),
        contents: contents.clone(),
    });
    let names = contents.keys();
    noise::expose_names(contents, &names, &noise);
}

impl<'t> Analysis<'t> {
    /// `Accumulators.analyze`.
    pub fn analyze(root: &'t Tree) -> Analysis<'t> {
        let mut analysis = Analysis::default();
        let mut table: Table<'t> = HashMap::default();
        builders_in(root, None, &mut table);

        let mut defs = Vec::new();
        each_def_with_owner(root, None, &mut |def_node, owner| {
            defs.push((def_node, owner))
        });
        for (def_node, owner) in defs {
            if let Some(body) = body_of(def_node) {
                returned_values::each_value(body, &mut |node| {
                    if births::array_literal(Some(node)) && !node.children.is_empty() {
                        analysis.returned.insert(node);
                    }
                });
            }
            let reach = reach(&body_of(def_node).into_iter().collect::<Vec<_>>());
            if reach.every {
                continue;
            }
            let methods = builders_for(&table, owner, def_node);
            for (items, list_owner, top) in each_line_list(def_node) {
                let lines = Lines {
                    items: &items,
                    owner: list_owner,
                };
                let mut steps = Vec::new();
                let ends = replay(def_node, lines, top, &methods, &reach, &mut steps);
                let mut last: Vec<(String, &'t Tree, Entries<'t>)> = Vec::new();
                for step in steps {
                    analysis.step(step, &mut last);
                }
                for (name, statement, elements) in last {
                    let ended = ends
                        .as_ref()
                        .and_then(|ends| end_of(ends, &name))
                        .flatten()
                        .is_some();
                    if ended {
                        continue;
                    }
                    for element in &elements {
                        if let Entry::Value(node) = &**element {
                            analysis.kept.insert(*node);
                        }
                    }
                    let at = analysis.final_.entry(statement).or_default();
                    match at.iter_mut().find(|(k, _)| *k == name) {
                        Some(slot) => slot.1 = elements,
                        None => at.push((name, elements)),
                    }
                }
            }
        }
        analysis
    }

    fn step(&mut self, step: Step<'t>, last: &mut Vec<(String, &'t Tree, Entries<'t>)>) {
        let Step {
            statement,
            pushed,
            contents,
        } = step;
        if let Some(over) = looped_local(statement, &contents) {
            if let Some(call) = statement.node(0) {
                let heard = noise::heard(statement, call, &contents, &contents.fetch(&over));
                self.at_reads.insert(call, heard);
            }
        }
        for (site, elements) in readers::contents_read(statement, &contents, &pushed) {
            let heard = noise::heard(statement, site, &contents, &elements);
            self.at_reads.insert(site, heard);
        }
        if !pushed.is_empty() {
            for name in pushed {
                let elements = contents.fetch(&name);
                match last.iter_mut().find(|(k, _, _)| *k == name) {
                    Some(slot) => {
                        slot.1 = statement;
                        slot.2 = elements.clone();
                    }
                    None => last.push((name.clone(), statement, elements.clone())),
                }
                let Some(entry) = elements.last() else {
                    continue;
                };
                match &**entry {
                    Entry::Loop { block, values } => {
                        if !std::ptr::eq(*block, statement) {
                            continue;
                        }
                        self.loops
                            .entry(*block)
                            .or_default()
                            .extend(values.iter().cloned());
                    }
                    Entry::Branch { node, .. } => {
                        if !std::ptr::eq(*node, statement) {
                            continue;
                        }
                    }
                    Entry::Mapped { block, elements } => {
                        if let Some(call) = block.node(0) {
                            self.at_reads.insert(call, elements.clone());
                        }
                        continue;
                    }
                    _ => continue,
                }
                each_entry(&vec![entry.clone()], &mut |nested| match &**nested {
                    Entry::Branch { node, .. } => {
                        self.branches.insert(*node);
                    }
                    Entry::Loop { block, values } => {
                        self.loops.entry(*block).or_insert_with(|| values.clone());
                    }
                    _ => {}
                });
            }
            return;
        }
        for argument in handed_arguments(statement, &contents) {
            let Some(name) = name_of(argument) else {
                continue;
            };
            let heard = noise::heard(statement, argument, &contents, &contents.fetch(&name));
            self.at_args.insert(argument, heard);
        }
    }
}
