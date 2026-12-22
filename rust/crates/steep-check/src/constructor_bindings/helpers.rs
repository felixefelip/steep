//! What `ConstructorBindingAnalyzer` reads off a body with the fork's
//! smaller walkers: `BodyCode`, `Empties`, `HandedBack`, `SelfReturns`,
//! `OutsideReads`, `KeyParams`, `LiteralWrites`, `ClassVariableWrites`,
//! `ObjectStates::Inherited`, `LocalReach`, `DefinedMethods.literal` and
//! `Specializations::Collector.default_type`.

use std::collections::{BTreeMap, BTreeSet};
use steep_types::collections::HashSet;

use steep_syntax::{Child, Tree};

use super::canon::Sym;
use super::DefaultType;
use crate::local_assignments::SCOPES;
use crate::returned_values::{self, LAMBDA_BODIES};

// ------------------------------------------------------------ the tree ----

/// The children of `node` that are nodes.
pub fn kids(node: &Tree) -> impl Iterator<Item = &Tree> {
    node.children.iter().filter_map(|child| match child {
        Child::Node(tree) => Some(tree),
        _ => None,
    })
}

/// The symbol at `index`.
pub fn sym_at(node: &Tree, index: usize) -> Option<Sym> {
    match node.children.get(index) {
        Some(Child::Sym(name)) => Some(Sym::new(String::from_utf8_lossy(name))),
        _ => None,
    }
}

/// A `sym` or `str` node's text, as `children[0].to_s`.
pub fn literal_text(node: &Tree) -> Option<String> {
    if !matches!(node.kind, "sym" | "str") {
        return None;
    }
    match node.children.first() {
        Some(Child::Sym(text) | Child::Str(text)) => {
            Some(String::from_utf8_lossy(text).into_owned())
        }
        _ => None,
    }
}

/// `node.children[0]` of a `send`: its receiver, `None` for none.
pub fn receiver(send: &Tree) -> Option<&Tree> {
    send.node(0)
}

/// The arguments of a `send`: every child past the method name.
pub fn arguments(send: &Tree) -> Vec<&Tree> {
    send.children
        .iter()
        .skip(2)
        .filter_map(|child| match child {
            Child::Node(tree) => Some(tree),
            _ => None,
        })
        .collect()
}

pub fn is_send(node: &Tree) -> bool {
    matches!(node.kind, "send" | "csend")
}

/// `ObjectStates.on_self?`.
pub fn on_self(node: &Tree) -> bool {
    is_send(node) && receiver(node).is_none_or(|r| r.kind == "self")
}

/// `each_node`: every node, preorder.
pub fn each_node<'t>(node: &'t Tree, f: &mut impl FnMut(&'t Tree)) {
    f(node);
    for child in kids(node) {
        each_node(child, f);
    }
}

pub fn contains(node: Option<&Tree>, kind: &str) -> bool {
    let mut found = false;
    if let Some(node) = node {
        each_node(node, &mut |child| found |= child.kind == kind);
    }
    found
}

// ------------------------------------------------------------ BodyCode ----

/// `BodyCode.each_stmt`.
pub fn each_stmt(body: Option<&Tree>) -> Vec<&Tree> {
    match body {
        Some(body) if matches!(body.kind, "begin" | "kwbegin") => kids(body).collect(),
        Some(body) => vec![body],
        None => Vec::new(),
    }
}

/// `BodyCode.const_to_name`.
pub fn const_to_name(node: Option<&Tree>) -> Option<String> {
    let node = node.filter(|node| node.kind == "const")?;
    let name = sym_at(node, 1)?.0;
    match node.node(0) {
        None => Some(name),
        Some(scope) if scope.kind == "cbase" => Some(name),
        Some(scope) if scope.kind == "const" => Some(match const_to_name(Some(scope)) {
            Some(prefix) => format!("{prefix}::{name}"),
            None => name,
        }),
        Some(_) => None,
    }
}

/// What `BodyCode.code` finds: code that runs, or the constants mixed in.
#[derive(Debug, PartialEq)]
pub enum Code {
    Runs,
    Mixins(Vec<String>),
}

/// `BodyCode.code`: `Runs` for a body that runs code but method and module
/// definitions and mixing in constants, else the names those constants may
/// resolve to, `None` for none.
pub fn code(
    body: Option<&Tree>,
    nesting: &[String],
    mixed: &dyn Fn(&Tree, &[String]) -> Vec<String>,
) -> Option<Code> {
    let mut mixins = Vec::new();
    for stmt in each_stmt(body) {
        if matches!(stmt.kind, "def" | "defs") {
            continue;
        }
        let names = match nested_code(stmt, nesting, mixed) {
            Some(names) => names,
            None => match mixed_names(stmt, nesting, mixed) {
                Some(names) => names,
                None => return Some(Code::Runs),
            },
        };
        mixins.extend(names);
    }
    (!mixins.is_empty()).then_some(Code::Mixins(mixins))
}

fn nested_code(
    stmt: &Tree,
    nesting: &[String],
    mixed: &dyn Fn(&Tree, &[String]) -> Vec<String>,
) -> Option<Vec<String>> {
    if !(stmt.kind == "module" || (stmt.kind == "class" && stmt.node(1).is_none())) {
        return None;
    }
    let name = const_to_name(stmt.node(0))?;
    let mut inner = nesting.to_vec();
    inner.push(name);
    let last = match stmt.children.last() {
        Some(Child::Node(body)) => Some(body),
        _ => None,
    };
    match code(last, &inner, mixed) {
        Some(Code::Runs) => None,
        Some(Code::Mixins(names)) => Some(names),
        None => Some(Vec::new()),
    }
}

fn mixed_names(
    stmt: &Tree,
    nesting: &[String],
    mixed: &dyn Fn(&Tree, &[String]) -> Vec<String>,
) -> Option<Vec<String>> {
    if stmt.kind != "send" || !receiver(stmt).is_none_or(|r| r.kind == "self") {
        return None;
    }
    let name = sym_at(stmt, 1)?;
    if !matches!(name.as_str(), "include" | "extend" | "prepend") {
        return None;
    }
    let arguments = arguments(stmt);
    if arguments.is_empty() || arguments.iter().any(|argument| argument.kind != "const") {
        return None;
    }
    Some(
        arguments
            .iter()
            .flat_map(|argument| mixed(argument, nesting))
            .collect(),
    )
}

// ------------------------------------------------------------ Empties ----

/// `Empties.of`: the ivars a statement sets to `[]`, alone or in a parallel
/// assignment.
pub fn empties(body: Option<&Tree>) -> BTreeSet<Sym> {
    let mut found = BTreeSet::new();
    for stmt in each_stmt(body) {
        for (target, value) in assignments(stmt) {
            if target.kind == "ivasgn"
                && value.is_some_and(|v| v.kind == "array" && v.children.is_empty())
            {
                if let Some(ivar) = sym_at(target, 0) {
                    found.insert(ivar);
                }
            }
        }
    }
    found
}

fn assignments(stmt: &Tree) -> Vec<(&Tree, Option<&Tree>)> {
    if stmt.kind != "masgn" {
        return vec![(stmt, stmt.node(1))];
    }
    let (Some(targets), Some(values)) = (stmt.node(0), stmt.node(1)) else {
        return Vec::new();
    };
    let values_list: Vec<&Tree> = kids(values).collect();
    let targets_list: Vec<&Tree> = kids(targets).collect();
    if values.kind != "array"
        || values_list.len() != targets_list.len()
        || values_list.iter().any(|v| v.kind == "splat")
    {
        return Vec::new();
    }
    targets_list
        .into_iter()
        .zip(values_list.into_iter().map(Some))
        .collect()
}

// ------------------------------------------------------------ HandedBack ----

fn memo_target_read(kind: &str) -> Option<&'static str> {
    match kind {
        "ivasgn" => Some("ivar"),
        "cvasgn" => Some("cvar"),
        _ => None,
    }
}

fn is_memo_assignment(stmt: &Tree) -> bool {
    stmt.kind == "or_asgn"
        && stmt
            .node(0)
            .is_some_and(|t| memo_target_read(t.kind).is_some())
}

/// `HandedBack.memo_assignment`.
pub fn memo_assignment(body: Option<&Tree>) -> Option<&Tree> {
    let body = body?;
    if is_memo_assignment(body) {
        return Some(body);
    }
    if body.kind != "begin" {
        return None;
    }
    let stmts: Vec<&Tree> = kids(body).collect();
    let set = stmts[..stmts.len().saturating_sub(1)]
        .iter()
        .copied()
        .find(|s| is_memo_assignment(s))?;
    let target = set.node(0)?;
    let mut any_return = false;
    returned_values::each_return(body, &mut |_| any_return = true);
    if any_return {
        return None;
    }
    for value in returned_values::values(body, false) {
        if !(memo_read(value, target) || fallback(value, target).is_some()) {
            return None;
        }
    }
    let name = sym_at(target, 0)?;
    (assignment_count(Some(body), target.kind, &name) == 1).then_some(set)
}

/// `HandedBack.fallbacks`.
pub fn fallbacks(body: Option<&Tree>) -> Vec<&Tree> {
    let Some(set) = memo_assignment(body) else {
        return Vec::new();
    };
    let Some(body) = body.filter(|b| b.kind == "begin") else {
        return Vec::new();
    };
    let Some(target) = set.node(0) else {
        return Vec::new();
    };
    returned_values::values(body, false)
        .into_iter()
        .filter_map(|value| fallback(value, target))
        .collect()
}

fn memo_read(node: &Tree, target: &Tree) -> bool {
    memo_target_read(target.kind).is_some_and(|kind| node.kind == kind)
        && sym_at(node, 0) == sym_at(target, 0)
}

fn fallback<'t>(node: &'t Tree, target: &Tree) -> Option<&'t Tree> {
    if node.kind != "or" {
        return None;
    }
    let (first, second) = (node.node(0)?, node.node(1)?);
    (memo_read(second, target) && outside_the_body(Some(first))).then_some(first)
}

const BODY_READS: &[&str] = &[
    "self",
    "ivar",
    "cvar",
    "gvar",
    "lvar",
    "yield",
    "super",
    "zsuper",
    "block",
    "numblock",
    "block_pass",
    "nth_ref",
    "back_ref",
];

fn outside_the_body(node: Option<&Tree>) -> bool {
    let Some(node) = node else { return true };
    if BODY_READS.contains(&node.kind) || (is_send(node) && receiver(node).is_none()) {
        return false;
    }
    node.children.iter().all(|child| match child {
        Child::Node(tree) => outside_the_body(Some(tree)),
        _ => true,
    })
}

fn assignment_count(node: Option<&Tree>, kind: &str, name: &Sym) -> usize {
    let Some(node) = node else { return 0 };
    let own = usize::from(node.kind == kind && sym_at(node, 0).as_ref() == Some(name));
    own + kids(node)
        .map(|child| assignment_count(Some(child), kind, name))
        .sum::<usize>()
}

/// `HandedBack.calls`.
pub fn hands_back(body: Option<&Tree>) -> Option<BTreeSet<Sym>> {
    let body = body?;
    let mut names = BTreeSet::new();
    for value in returned_values::values(body, false) {
        if value.kind == "yield" {
            continue;
        }
        if !(value.kind == "send" && on_self(value) && value.children.len() == 2) {
            return None;
        }
        names.insert(sym_at(value, 1)?);
    }
    (!names.is_empty()).then_some(names)
}

/// `HandedBack.positional_params`.
pub fn positional_params(args: &Tree) -> Option<Vec<&Tree>> {
    let params: Vec<&Tree> = kids(args)
        .take_while(|p| matches!(p.kind, "arg" | "optarg"))
        .collect();
    if let Some(first_optional) = params.iter().position(|p| p.kind == "optarg") {
        if params[first_optional..].iter().any(|p| p.kind == "arg") {
            return None;
        }
    }
    Some(params)
}

/// `HandedBack.element`.
pub fn hands_back_element(
    args: Option<&Tree>,
    body: Option<&Tree>,
) -> Option<super::HandsBackElement> {
    let params = positional_params(args?)?;
    let positional: Vec<Option<Sym>> = params.iter().map(|p| sym_at(p, 0)).collect();
    let mut found: Vec<(Sym, usize)> = Vec::new();
    let mut builds = true;
    let mut by_self = false;
    for node in returned_values::values(body?, false) {
        let read = if node.kind == "or_asgn" {
            node.node(0)?
        } else {
            node
        };
        let method = sym_at(read, 1);
        if !(read.kind == "send"
            && method.as_ref().is_some_and(|m| m.as_str() == "[]")
            && read.children.len() == 3)
        {
            return None;
        }
        let key = read.node(2)?;
        if key.kind != "lvar" {
            return None;
        }
        let name = memo_name(read.node(0))?;
        let key_name = sym_at(key, 0);
        let index = positional.iter().position(|p| *p == key_name)?;
        if !found.contains(&(name.clone(), index)) {
            found.push((name, index));
        }
        builds = builds && node.kind == "or_asgn" && node.node(1).is_some_and(fresh_object);
        by_self = by_self || (builds && node.node(1).is_some_and(built_by_self));
    }
    if found.len() != 1 {
        return None;
    }
    let (memo, index) = found.pop()?;
    let builds = match (builds, by_self) {
        (false, _) => super::Builds::No,
        (true, true) => super::Builds::BySelf,
        (true, false) => super::Builds::Yes,
    };
    let param = params[index];
    let omitted = (param.kind == "optarg")
        .then(|| default_type(param.node(1), &BTreeMap::new()))
        .flatten();
    Some(super::HandsBackElement {
        memo,
        index,
        builds,
        omitted,
    })
}

/// `HandedBack.stored_element`.
pub fn stored_element(args: Option<&Tree>, body: Option<&Tree>) -> Option<(Sym, usize, usize)> {
    let mut body = body;
    while let Some(b) = body.filter(|b| b.kind == "begin" && b.children.len() == 1) {
        body = b.node(0);
    }
    let body = body.filter(|b| b.kind == "send" && b.children.len() == 4)?;
    let (memo, key, value) = (body.node(0)?, body.node(2)?, body.node(3)?);
    if !(memo.kind == "ivar"
        && sym_at(body, 1)?.as_str() == "[]="
        && key.kind == "lvar"
        && value.kind == "lvar")
    {
        return None;
    }
    let positional: Vec<Option<Sym>> = positional_params(args?)?
        .iter()
        .map(|p| sym_at(p, 0))
        .collect();
    let key_index = positional.iter().position(|p| *p == sym_at(key, 0))?;
    let value_index = positional.iter().position(|p| *p == sym_at(value, 0))?;
    Some((sym_at(memo, 0)?, key_index, value_index))
}

/// `HandedBack.block_super`.
pub fn block_super(body: Option<&Tree>) -> Option<(Sym, Sym)> {
    let body = body.filter(|b| b.kind == "block")?;
    if !(body.node(2).is_some_and(|b| b.kind == "zsuper")
        && body.node(1).is_some_and(|a| a.children.is_empty()))
    {
        return None;
    }
    let send = body.node(0)?;
    let receiver = send.node(0).filter(|r| r.kind == "ivar")?;
    (send.children.len() == 2).then_some(())?;
    Some((sym_at(receiver, 0)?, sym_at(send, 1)?))
}

/// `HandedBack.elements`.
pub fn hands_back_elements(body: Option<&Tree>) -> Option<(Option<Sym>, BTreeSet<Sym>)> {
    let mut memos: Vec<Sym> = Vec::new();
    let mut calls = BTreeSet::new();
    for node in returned_values::values(body?, true) {
        let read = if node.kind == "or_asgn" {
            node.node(0)?
        } else {
            node
        };
        if read.kind != "send" {
            return None;
        }
        let method = sym_at(read, 1)?;
        if method.as_str() == "[]" {
            let memo = (arguments(read).len() == 1)
                .then(|| memo_name(read.node(0)))
                .flatten();
            let memo = memo?;
            if !memos.contains(&memo) {
                memos.push(memo);
            }
        } else if on_self(read) {
            calls.insert(method);
        } else {
            return None;
        }
    }
    if memos.len() <= 1 && !(memos.is_empty() && calls.is_empty()) {
        Some((memos.first().cloned(), calls))
    } else {
        None
    }
}

fn memo_name(node: Option<&Tree>) -> Option<Sym> {
    let node = node?;
    if node.kind == "ivar" {
        return sym_at(node, 0);
    }
    (node.kind == "send" && on_self(node) && node.children.len() == 2)
        .then(|| sym_at(node, 1))
        .flatten()
}

/// `HandedBack.keyed_memo`: `[read, value]`.
pub fn keyed_memo<'t>(args: Option<&Tree>, body: Option<&'t Tree>) -> Option<(&'t Tree, &'t Tree)> {
    let key = args
        .and_then(|a| kids(a).next())
        .filter(|k| k.kind == "arg")?;
    let key_name = sym_at(key, 0)?;
    let body = body?;
    let stmts: Vec<&Tree> = if body.kind == "begin" {
        kids(body).collect()
    } else {
        vec![body]
    };
    let (tail, before) = stmts.split_last()?;
    if tail.kind != "or" {
        return None;
    }
    let (read, stored) = (tail.node(0)?, tail.node(1)?);
    let stored_key = stored.node(2)?;
    let value = stored.node(3)?;
    if !(stored.kind == "send"
        && on_self(stored)
        && sym_at(stored, 1)?.as_str() == "store"
        && stored.children.len() == 4)
    {
        return None;
    }
    if !(stored_key.kind == "lvar"
        && sym_at(stored_key, 0)? == key_name
        && entry_read(read, &key_name))
    {
        return None;
    }
    let any_store = before.iter().copied().chain([read, value]).any(stores);
    (!any_store).then_some((read, value))
}

fn entry_read(node: &Tree, key: &Sym) -> bool {
    if node.kind == "zsuper" {
        return true;
    }
    node.kind == "send"
        && on_self(node)
        && sym_at(node, 1).is_some_and(|m| m.as_str() == "[]")
        && node.children.len() == 3
        && node.node(2).is_some_and(|arg| {
            arg.kind == "lvar" && arg.children.len() == 1 && sym_at(arg, 0).as_ref() == Some(key)
        })
}

fn stores(node: &Tree) -> bool {
    if node.kind == "send"
        && on_self(node)
        && sym_at(node, 1).is_some_and(|m| m.as_str() == "store")
    {
        return true;
    }
    kids(node).any(stores)
}

/// `HandedBack.fresh_object?`: `Klass.new` handed nothing.
pub fn fresh_object(node: &Tree) -> bool {
    node.kind == "send"
        && sym_at(node, 1).is_some_and(|m| m.as_str() == "new")
        && node.children.len() == 2
        && receiver(node).is_none_or(|r| matches!(r.kind, "const" | "self"))
}

/// `HandedBack.built_by_self?`.
pub fn built_by_self(node: &Tree) -> bool {
    (fresh_object(node) || allocated(node)) && receiver(node).is_none_or(|r| r.kind == "self")
}

/// `HandedBack.allocated?`.
pub fn allocated(node: &Tree) -> bool {
    node.kind == "send"
        && sym_at(node, 1).is_some_and(|m| m.as_str() == "allocate")
        && node.children.len() == 2
        && receiver(node).is_none_or(|r| matches!(r.kind, "const" | "self"))
}

// ------------------------------------------------------------ SelfReturns ----

/// `ConstructorBindingAnalyzer.self_exposures`.
pub fn self_exposures<'t>(
    node: Option<&'t Tree>,
    parent: Option<&Tree>,
    found: &mut Vec<&'t Tree>,
) {
    let Some(node) = node else { return };
    if matches!(node.kind, "block" | "numblock") {
        found.push(node);
        return;
    }
    if node.kind == "self"
        && !parent.is_some_and(|p| is_send(p) && p.node(0).is_some_and(|r| std::ptr::eq(r, node)))
    {
        found.push(node);
        return;
    }
    for child in kids(node) {
        self_exposures(Some(child), Some(node), found);
    }
}

/// `SelfReturns.facts`: `exposes_self_besides_return`, `returns_self`,
/// `returned_sends`.
pub fn self_returns(body: Option<&Tree>) -> (bool, bool, BTreeSet<Sym>) {
    let returned: Vec<&Tree> = body
        .map(|b| returned_values::values(b, true))
        .unwrap_or_default();
    let sends = returned
        .iter()
        .filter(|node| on_self(node))
        .filter_map(|node| sym_at(node, 1))
        .collect();
    let mut exposures = Vec::new();
    self_exposures(body, None, &mut exposures);
    let besides = exposures.iter().any(|node| {
        node.kind != "self" || !returned.iter().any(|value| std::ptr::eq(*value, *node))
    });
    let returns_self = returned.iter().any(|node| {
        matches!(
            node.kind,
            "self" | "super" | "zsuper" | "block" | "numblock"
        )
    });
    (besides, returns_self, sends)
}

// ------------------------------------------------------------ OutsideReads ----

/// `OutsideReads.of`.
#[derive(Default)]
pub struct OutsideReads {
    pub outside_state: bool,
    pub own_class_sends: BTreeSet<Sym>,
    pub cvars: BTreeSet<Sym>,
    pub cvar_writes: BTreeSet<Sym>,
    pub cvar_memos: BTreeSet<Sym>,
    pub const_reads: Vec<Vec<String>>,
    pub const_sends: Vec<(Vec<String>, Sym)>,
    called_classes: HashSet<*const Tree>,
    memoized: HashSet<*const Tree>,
}

fn own_class(node: &Tree) -> bool {
    node.kind == "send"
        && sym_at(node, 1).is_some_and(|m| m.as_str() == "class")
        && node.node(0).is_some_and(|r| r.kind == "self")
}

impl OutsideReads {
    pub fn of(body: Option<&Tree>, names: &dyn Fn(&Tree) -> Vec<String>) -> OutsideReads {
        let mut reads = OutsideReads::default();
        if let Some(body) = body {
            reads.visit(body, names);
        }
        reads
    }

    fn visit(&mut self, node: &Tree, names: &dyn Fn(&Tree) -> Vec<String>) {
        self.record(node, names);
        for child in kids(node) {
            self.visit(child, names);
        }
    }

    fn record(&mut self, node: &Tree, names: &dyn Fn(&Tree) -> Vec<String>) {
        self.outside_state = self.outside_state
            || matches!(node.kind, "gvar" | "nth_ref" | "back_ref")
            || (own_class(node) && !self.called_classes.contains(&(node as *const Tree)));
        match node.kind {
            "or_asgn" => {
                if let Some(target) = node.node(0).filter(|t| t.kind == "cvasgn") {
                    self.memoized.insert(target as *const Tree);
                    if let Some(name) = sym_at(target, 0) {
                        self.cvars.insert(name.clone());
                        self.cvar_memos.insert(name);
                    }
                }
            }
            "cvar" => {
                if let Some(name) = sym_at(node, 0) {
                    self.cvars.insert(name);
                }
            }
            "cvasgn" => {
                if !self.memoized.contains(&(node as *const Tree)) {
                    if let Some(name) = sym_at(node, 0) {
                        self.cvar_writes.insert(name);
                    }
                }
            }
            "const" => self.const_reads.push(names(node)),
            "send" | "csend" => {
                let method = sym_at(node, 1).unwrap_or_default();
                if let Some(receiver) = node.node(0) {
                    if receiver.kind == "const" {
                        self.const_sends.push((names(receiver), method.clone()));
                    }
                    if own_class(receiver) {
                        self.called_classes.insert(receiver as *const Tree);
                        self.own_class_sends.insert(method);
                    }
                }
            }
            _ => {}
        }
    }
}

impl Default for Sym {
    fn default() -> Sym {
        Sym::new("")
    }
}

// ------------------------------------------------------------ LiteralWrites ----

fn collection(node: Option<&Tree>) -> bool {
    node.is_some_and(|n| matches!(n.kind, "hash" | "array"))
}

/// `LiteralWrites.of`: the ivars of `writes` every assignment sets to a
/// hash or array literal.
pub fn literal_writes(body: Option<&Tree>, writes: &BTreeSet<Sym>) -> BTreeSet<Sym> {
    let mut literal: HashSet<*const Tree> = HashSet::default();
    let mut writes = writes.clone();
    if let Some(body) = body {
        each_node(body, &mut |node| {
            let target = node.node(0);
            let value = node.node(1);
            if matches!(node.kind, "or_asgn" | "and_asgn") && collection(value) {
                if let Some(target) = target {
                    literal.insert(target as *const Tree);
                }
            }
            if node.kind == "ivasgn" && collection(node.node(1)) {
                literal.insert(node as *const Tree);
            }
        });
        each_node(body, &mut |node| {
            if node.kind == "ivasgn" && !literal.contains(&(node as *const Tree)) {
                if let Some(name) = sym_at(node, 0) {
                    writes.remove(&name);
                }
            }
        });
    }
    writes
}

/// `LiteralWrites.record_class_body`.
pub fn record_class_ivars(
    index: &mut BTreeMap<String, BTreeMap<Sym, bool>>,
    names: &[String],
    body: Option<&Tree>,
) {
    let mut written = BTreeMap::new();
    if let Some(body) = body {
        class_body_ivars(body, &mut written);
    }
    if written.is_empty() {
        return;
    }
    for name in names {
        let entry = index.entry(name.clone()).or_default();
        for (ivar, literal) in &written {
            let kept = entry.get(ivar).copied();
            entry.insert(ivar.clone(), kept.map_or(*literal, |kept| kept && *literal));
        }
    }
}

fn class_body_ivars(node: &Tree, written: &mut BTreeMap<Sym, bool>) {
    if matches!(node.kind, "def" | "defs" | "class" | "module" | "sclass") {
        return;
    }
    let (target, value) = if matches!(node.kind, "or_asgn" | "and_asgn") {
        (node.node(0), node.node(1))
    } else {
        (Some(node), node.node(1))
    };
    if let Some(target) = target.filter(|t| t.kind == "ivasgn") {
        if let Some(name) = sym_at(target, 0) {
            let before = written.get(&name).copied().unwrap_or(true);
            written.insert(name, before && collection(value));
        }
    }
    if target.is_some_and(|t| std::ptr::eq(t, node)) {
        for child in kids(node) {
            class_body_ivars(child, written);
        }
    } else if let Some(value) = value {
        class_body_ivars(value, written);
    }
}

// ------------------------------------------------------------ ClassVariableWrites ----

/// `ClassVariableWrites.record_class_body`.
pub fn record_class_cvars(
    index: &mut BTreeMap<String, BTreeSet<Sym>>,
    names: &[String],
    body: Option<&Tree>,
) {
    let mut written = BTreeSet::new();
    if let Some(body) = body {
        class_body_cvars(body, &mut written);
    }
    if written.is_empty() {
        return;
    }
    for name in names {
        index
            .entry(name.clone())
            .or_default()
            .extend(written.iter().cloned());
    }
}

fn class_body_cvars(node: &Tree, written: &mut BTreeSet<Sym>) {
    if matches!(node.kind, "def" | "defs" | "class" | "module") {
        return;
    }
    if node.kind == "cvasgn" && !node.node(1).is_some_and(|v| v.kind == "nil") {
        if let Some(name) = sym_at(node, 0) {
            written.insert(name);
        }
    }
    for child in kids(node) {
        class_body_cvars(child, written);
    }
}

// ------------------------------------------------------------ LocalReach ----

/// `LocalReach.each_node`: preorder, stopping at a body of its own.
pub fn reach_each_node<'t>(node: Option<&'t Tree>, f: &mut impl FnMut(&'t Tree)) {
    let Some(node) = node else { return };
    if SCOPES.contains(&node.kind) {
        return;
    }
    f(node);
    for child in kids(node) {
        reach_each_node(Some(child), f);
    }
}

// ------------------------------------------------------------ Inherited ----

fn first_arg(args: Option<&Tree>) -> Option<Sym> {
    let param = args
        .and_then(|a| kids(a).next())
        .filter(|p| p.kind == "arg")?;
    sym_at(param, 0)
}

/// `Inherited.param_births`.
pub fn param_births(args: Option<&Tree>, body: Option<&Tree>) -> BTreeMap<Sym, Sym> {
    let mut born = BTreeMap::new();
    let Some(param) = first_arg(args) else {
        return born;
    };
    reach_each_node(body, &mut |node| {
        if node.kind != "send"
            || sym_at(node, 1).is_none_or(|m| m.as_str() != "instance_variable_set")
        {
            return;
        }
        let receiver_named = node
            .node(0)
            .is_some_and(|r| r.kind == "lvar" && sym_at(r, 0).as_ref() == Some(&param));
        if !receiver_named || node.children.len() != 4 {
            return;
        }
        let (Some(ivar), Some(value)) = (node.node(2).filter(|i| i.kind == "sym"), node.node(3))
        else {
            return;
        };
        let kind = if value.kind == "hash" && value.children.is_empty() {
            Some("hash")
        } else if fresh_object(value) {
            Some("object")
        } else {
            None
        };
        if let (Some(kind), Some(name)) = (kind, sym_at(ivar, 0)) {
            born.insert(name, Sym::new(kind));
        }
    });
    born
}

/// `Inherited.param_sends`.
pub fn param_sends(args: Option<&Tree>, body: Option<&Tree>) -> BTreeSet<Sym> {
    let mut sends = BTreeSet::new();
    let Some(param) = first_arg(args) else {
        return sends;
    };
    reach_each_node(body, &mut |node| {
        let receiver = (node.kind == "send").then(|| node.node(0)).flatten();
        if receiver.is_some_and(|r| r.kind == "lvar" && sym_at(r, 0).as_ref() == Some(&param)) {
            if let Some(method) = sym_at(node, 1) {
                sends.insert(method);
            }
        }
    });
    sends
}

/// `Inherited.hash_births`.
pub fn hash_births(body: Option<&Tree>) -> BTreeSet<Sym> {
    let mut born = BTreeSet::new();
    reach_each_node(body, &mut |node| {
        if node.kind != "ivasgn" {
            return;
        }
        let mut value = node.node(1);
        while let Some(v) = value.filter(|v| v.kind == "lvasgn") {
            value = v.node(1);
        }
        if value.is_some_and(|v| v.kind == "hash" && v.children.is_empty()) {
            if let Some(name) = sym_at(node, 0) {
                born.insert(name);
            }
        }
    });
    born
}

// ------------------------------------------------------------ DefinedMethods ----

/// `DefinedMethods.singleton_receiver`: `Some(false)` for `self` or none,
/// `Some(true)` for `singleton_class`, `None` for anything else.
fn singleton_receiver(receiver: Option<&Tree>) -> Option<bool> {
    let Some(receiver) = receiver.filter(|r| r.kind != "self") else {
        return Some(false);
    };
    if !(receiver.kind == "send"
        && sym_at(receiver, 1).is_some_and(|m| m.as_str() == "singleton_class")
        && receiver.children.len() == 2)
    {
        return None;
    }
    receiver
        .node(0)
        .is_none_or(|inner| inner.kind == "self")
        .then_some(true)
}

fn plain_param(param: &Tree) -> bool {
    if param.kind == "procarg0" {
        return param.children.len() == 1 && matches!(param.children[0], Child::Sym(_));
    }
    matches!(
        param.kind,
        "arg" | "optarg" | "restarg" | "kwarg" | "kwoptarg" | "kwrestarg" | "blockarg"
    )
}

fn locals(node: Option<&Tree>, own: &mut HashSet<Sym>, read: &mut HashSet<Sym>) {
    let Some(node) = node else { return };
    match node.kind {
        "def" | "defs" | "class" | "module" | "sclass" => return,
        "lvar" => {
            if let Some(name) = sym_at(node, 0) {
                read.insert(name);
            }
        }
        "procarg0" => {
            for child in &node.children {
                if let Child::Sym(name) = child {
                    own.insert(Sym::new(String::from_utf8_lossy(name)));
                }
            }
        }
        "lvasgn" | "arg" | "optarg" | "restarg" | "kwarg" | "kwoptarg" | "kwrestarg"
        | "blockarg" | "shadowarg" => {
            if let Some(name) = sym_at(node, 0) {
                own.insert(name);
            }
        }
        _ => {}
    }
    for child in kids(node) {
        locals(Some(child), own, read);
    }
}

/// `DefinedMethods.literal`: `define_method(:name) { … }` on `self` or its
/// singleton class, closed over nothing: the name and whether it is
/// defined on the singleton.
pub fn defined_literal(node: &Tree) -> Option<(Sym, bool)> {
    if node.kind != "block" {
        return None;
    }
    let (send, params) = (node.node(0)?, node.node(1)?);
    let body = node.node(2);
    if send.kind != "send" || sym_at(send, 1)?.as_str() != "define_method" {
        return None;
    }
    let singleton = singleton_receiver(send.node(0))?;
    let arguments = arguments(send);
    let [name] = arguments.as_slice() else {
        return None;
    };
    let name = literal_text(name)?;
    if !kids(params).all(plain_param) {
        return None;
    }
    let (mut own, mut read) = (HashSet::default(), HashSet::default());
    locals(Some(params), &mut own, &mut read);
    locals(body, &mut own, &mut read);
    read.is_subset(&own).then_some((Sym::new(name), singleton))
}

/// `DefinedMethods.def_parts`: `[name, args, body]`.
pub fn def_parts(node: &Tree, singleton: bool) -> Option<(Sym, Option<&Tree>, Option<&Tree>)> {
    if node.kind == "def" && !singleton {
        return Some((sym_at(node, 0)?, node.node(1), node.node(2)));
    }
    let (name, on_singleton) = defined_literal(node)?;
    (on_singleton == singleton).then_some((name, node.node(1), node.node(2)))
}

// ------------------------------------------------------------ default_type ----

/// `Specializations::Collector.default_type`.
pub fn default_type(
    node: Option<&Tree>,
    earlier: &BTreeMap<Sym, DefaultType>,
) -> Option<DefaultType> {
    let node = node?;
    match node.kind {
        "true" => Some(DefaultType::Literal("b:true".to_string())),
        "false" => Some(DefaultType::Literal("b:false".to_string())),
        "nil" => Some(DefaultType::Nil),
        "sym" | "str" | "int" => crate::construction::literal_atom(node).map(DefaultType::Literal),
        "lvar" => earlier.get(&sym_at(node, 0)?).cloned(),
        "array" => {
            let elements: Option<Vec<DefaultType>> = kids(node)
                .map(|child| default_type(Some(child), &BTreeMap::new()))
                .collect();
            elements.map(DefaultType::Tuple)
        }
        _ => None,
    }
}

// ------------------------------------------------------------ KeyParams ----

/// `KeyParams.local`: the local a key read is keyed by, outside any block.
pub fn key_local(call: &Tree, parents: &dyn Fn(&Tree) -> Option<*const Tree>) -> Option<Sym> {
    let key = call.node(2)?;
    if call.children.len() != 3 || key.kind != "lvar" {
        return None;
    }
    let mut node = parents(call);
    while let Some(current) = node {
        // SAFETY: parents point into the tree being walked, alive for the walk.
        let current = unsafe { &*current };
        if matches!(current.kind, "def" | "defs" | "block" | "numblock") {
            if matches!(current.kind, "block" | "numblock") {
                return None;
            }
            break;
        }
        node = parents(current);
    }
    sym_at(key, 0)
}

/// `KeyParams.assigns?`.
pub fn assigns(node: Option<&Tree>, name: &Sym) -> bool {
    let Some(node) = node else { return false };
    if node.kind == "lvasgn" && sym_at(node, 0).as_ref() == Some(name) {
        return true;
    }
    kids(node).any(|child| assigns(Some(child), name))
}

/// `KeyParams.placed`.
pub fn place_keys(
    uses: &mut BTreeMap<Sym, Vec<super::Use>>,
    args: Option<&Tree>,
    body: Option<&Tree>,
) {
    let positional: Vec<Option<Sym>> = args
        .map(|a| {
            kids(a)
                .take_while(|p| matches!(p.kind, "arg" | "optarg"))
                .map(|p| sym_at(p, 0))
                .collect()
        })
        .unwrap_or_default();
    for list in uses.values_mut() {
        for each in list.iter_mut() {
            let Some(local) = each.key_local.clone() else {
                continue;
            };
            if let Some(index) = positional.iter().position(|p| p.as_ref() == Some(&local)) {
                if !assigns(body, &local) {
                    each.key_param = Some(index);
                }
            }
        }
    }
}

/// `LAMBDA_BODIES` as the analyzer reads it.
pub fn lambda_body(node: &Tree) -> bool {
    LAMBDA_BODIES.contains(&node.kind)
}
