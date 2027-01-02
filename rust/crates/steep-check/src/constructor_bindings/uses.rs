//! `TypeInference::ClassMemoAnalyzer`, as `uses` reads a node: each mention
//! of one of `names` (an ivar, a method) and what is done with it.

use std::collections::{BTreeMap, BTreeSet};
use steep_types::collections::{HashMap, HashSet};

use steep_syntax::{Child, Tree};

use super::helpers::{
    arguments, fresh_object, key_local, kids, lambda_body, literal_text, receiver, sym_at,
};
use super::Sym;
use super::{MethodOf, SourceText, Use};
use crate::returned_values;

const KEY_READS: &[&str] = &["[]"];
const REFLECTIVE: &[&str] = &[
    "send",
    "__send__",
    "public_send",
    "method",
    "public_method",
    "singleton_method",
    "define_singleton_method",
    "alias_method",
    "instance_variable_get",
    "instance_variable_set",
    "instance_variable_defined?",
    "remove_instance_variable",
];
const STRING_EVALS: &[&str] = &[
    "eval",
    "instance_eval",
    "class_eval",
    "module_eval",
    "class_exec",
];
const SENDS_BY_NAME: &[&str] = &["send", "__send__", "public_send"];
const METHOD_OBJECTS: &[&str] = &["method", "public_method"];
const OP_ASSIGNS: &[&str] = &["op_asgn", "or_asgn", "and_asgn"];
const LOCAL_SCOPES: &[&str] = &["def", "defs", "class", "module", "sclass"];
/// `CollectionReaders::ITERATIONS`.
const ITERATIONS: &[&str] = &["each", "map", "collect", "filter_map", "any?"];

type Id = *const Tree;

/// The method names `ElementReads` answers for: `NAMES`, and
/// `RECEIVER_NAMES`, those an element may be the receiver of.
#[derive(Clone, Debug, Default)]
pub struct ElementNames {
    pub names: HashSet<String>,
    pub receiver_names: HashSet<String>,
}

/// `ClassMemoAnalyzer.element_calls_in` for the block `block`: the methods
/// its body hands the elements it is given to, `None` where it does more
/// with them than read.
pub fn block_element_calls(
    source: &SourceText<'_>,
    elements: &ElementNames,
    block: &Tree,
) -> Option<BTreeSet<Sym>> {
    let empty = crate::evals_folds::Assumed::default();
    let mut analyzer = Analyzer::new(HashSet::default(), &empty, Mode::Uses, source, elements);
    let mut names = HashSet::default();
    match block.children.get(1) {
        Some(Child::Int(count)) => {
            let count: usize = count.parse().unwrap_or(0);
            names.extend((1..=count).map(|index| Sym::new(format!("_{index}"))));
        }
        Some(Child::Node(params)) => each_param(params, &mut names),
        _ => {}
    }
    analyzer.element_calls_in(&names, block.node(2))
}

/// What `ClassMemoAnalyzer` looks for: the uses of names given as values
/// (`uses`), of an instance's ivars read in its instance methods
/// (`instance:`), or the calls of methods (`calls`).
#[derive(Clone, Copy, PartialEq)]
pub enum Mode {
    Uses,
    InstanceUses,
    Calls,
}

pub struct Analyzer<'a, 't> {
    names: HashSet<Sym>,
    folded_evals: &'a crate::evals_folds::Assumed,
    instance: bool,
    calls: bool,
    source: &'a SourceText<'a>,
    elements: &'a ElementNames,
    uses: BTreeMap<Sym, Vec<Use>>,
    parents: HashMap<Id, Option<&'t Tree>>,
    returned: HashMap<Id, HashSet<Id>>,
    statements: HashSet<Id>,
}

fn id(node: &Tree) -> Id {
    node as Id
}

fn is_send(node: &Tree) -> bool {
    matches!(node.kind, "send" | "csend")
}

fn method_name(node: &Tree) -> Option<Sym> {
    sym_at(node, 1)
}

impl<'a, 't> Analyzer<'a, 't> {
    pub fn new(
        names: HashSet<Sym>,
        folded_evals: &'a crate::evals_folds::Assumed,
        mode: Mode,
        source: &'a SourceText<'a>,
        elements: &'a ElementNames,
    ) -> Analyzer<'a, 't> {
        Analyzer {
            names,
            folded_evals,
            instance: mode == Mode::InstanceUses,
            calls: mode == Mode::Calls,
            source,
            elements,
            uses: BTreeMap::new(),
            parents: HashMap::default(),
            returned: HashMap::default(),
            statements: HashSet::default(),
        }
    }

    /// `uses`.
    pub fn uses(mut self, node: Option<&'t Tree>) -> BTreeMap<Sym, Vec<Use>> {
        if let Some(node) = node {
            self.walk(node, None, false, false, true, false);
        }
        self.uses
    }

    fn parent(&self, node: &Tree) -> Option<&'t Tree> {
        self.parents.get(&id(node)).copied().flatten()
    }

    fn push(&mut self, name: Sym, uses: Vec<Use>) {
        self.uses.entry(name).or_default().extend(uses);
    }

    fn walk(
        &mut self,
        node: &'t Tree,
        parent: Option<&'t Tree>,
        statement: bool,
        in_statement: bool,
        on_class: bool,
        singleton_defs: bool,
    ) {
        self.parents.insert(id(node), parent);
        if statement {
            self.statements.insert(id(node));
        }
        match node.kind {
            "class" | "module" | "sclass" => return self.walk_body(node),
            "def" | "block" | "numblock" => {
                return self.walk_children(node, false, node.kind != "def" || singleton_defs);
            }
            "send" | "csend" if self.calls => self.record_call(node, statement),
            "send" | "csend" => self.record_send(node, parent, in_statement),
            "ivar" if self.calls => {}
            "ivar" => {
                let reached = if self.instance {
                    self.in_instance_method(parent)
                } else {
                    on_class
                };
                if reached {
                    if let Some(name) = sym_at(node, 0) {
                        self.record(name, node, parent, in_statement);
                    }
                }
            }
            "alias" => {
                for name in kids(node) {
                    if self.named(name) {
                        let called = Sym::new(literal_text(name).unwrap_or_default());
                        let alias = self.alias_use(node, called.clone(), node.node(0));
                        self.push(called, vec![alias]);
                    }
                }
            }
            _ => {}
        }
        self.walk_children(node, statement, on_class);
    }

    fn walk_body(&mut self, node: &'t Tree) {
        let singleton = node.kind == "sclass";
        let body = match node.children.last() {
            Some(Child::Node(body)) => Some(body),
            _ => None,
        };
        let Some(body) = body else { return };
        let stmts: Vec<&'t Tree> = if body.kind == "begin" {
            kids(body).collect()
        } else {
            vec![body]
        };
        for child in stmts {
            self.walk(child, Some(node), !singleton, false, true, singleton);
        }
    }

    fn walk_children(&mut self, node: &'t Tree, statement: bool, on_class: bool) {
        for child in kids(node) {
            self.walk(child, Some(node), false, statement, on_class, false);
        }
    }

    /// `record_call`.
    fn record_call(&mut self, node: &'t Tree, statement: bool) {
        let Some(name) = method_name(node) else {
            return;
        };
        let rest = self.sent_by_name(node, &name, arguments(node), statement);
        self.record_named(node, &name, &rest);
        self.record_called(node, name.clone(), statement);
        if self.op_assigned(node) {
            self.record_called(node, Sym::new(format!("{}=", name.as_str())), statement);
        }
    }

    fn sent_by_name(
        &mut self,
        node: &'t Tree,
        name: &Sym,
        arguments: Vec<&'t Tree>,
        statement: bool,
    ) -> Vec<&'t Tree> {
        let first = arguments
            .first()
            .copied()
            .filter(|f| matches!(f.kind, "sym" | "str"));
        let Some(first) = first.filter(|_| SENDS_BY_NAME.contains(&name.as_str())) else {
            return arguments;
        };
        self.record_called(
            node,
            Sym::new(literal_text(first).unwrap_or_default()),
            statement,
        );
        arguments[1..].to_vec()
    }

    fn record_called(&mut self, node: &'t Tree, name: Sym, statement: bool) {
        if !self.names.contains(&name) {
            return;
        }
        let receiver = receiver(node);
        let on_self = receiver.is_none_or(|r| r.kind == "self");
        let in_class_body = statement || self.in_class_statement(node);
        let kind = if in_class_body && on_self {
            "statement"
        } else {
            "call"
        };
        let site = self.source.site(node);
        let defined = self.defined_in(node);
        let mut found = Use {
            within: if on_self {
                self.class_method_of(node)
            } else {
                None
            },
            at: if on_self { None } else { site.clone() },
            enclosing: defined.as_ref().map(|(name, _)| name.clone()),
            singleton: defined.as_ref().map(|(_, singleton)| *singleton),
            owner: Some(self.owner_of(node)),
            in_class_body: Some(in_class_body || self.at_top_level(node)),
            on_self: Some(on_self),
            self_at: if on_self { site } else { None },
            on_ivar: receiver
                .filter(|r| r.kind == "ivar")
                .and_then(|r| sym_at(r, 0)),
            hands_self: Some(arguments(node).iter().any(|a| a.kind == "self")),
            ..Use::new(kind, Some(name.clone()))
        };
        if found.enclosing.is_none() {
            found.blocks = self.blocks_to_method(node);
        }
        if let Some(local) = receiver
            .filter(|r| r.kind == "lvar")
            .and_then(|r| sym_at(r, 0))
        {
            if found.enclosing.is_some() {
                found.on_param = self.parameter_index(node, &local);
            }
        }
        self.push(name, vec![found]);
    }

    /// `LocalReach.parameter_index`: the position of the plain parameter
    /// `name` of the method around `node`, which its body never reassigns.
    fn parameter_index(&self, node: &'t Tree, name: &Sym) -> Option<usize> {
        let mut def = node;
        while !matches!(def.kind, "def" | "defs") {
            def = self.parent(def)?;
        }
        let args = def.node(if def.kind == "def" { 1 } else { 2 })?;
        let index = kids(args)
            .position(|arg| arg.kind == "arg" && sym_at(arg, 0).as_ref() == Some(name))?;
        let body = match def.children.last() {
            Some(Child::Node(body)) => Some(body),
            _ => None,
        };
        let mut reassigned = false;
        super::helpers::reach_each_node(body, &mut |each| {
            reassigned |= each.kind == "lvasgn" && sym_at(each, 0).as_ref() == Some(name);
        });
        (!reassigned).then_some(index)
    }

    fn at_top_level(&self, node: &Tree) -> bool {
        let mut child = node;
        let mut current = self.parent(node);
        while let Some(up) = current {
            if LOCAL_SCOPES.contains(&up.kind)
                || (lambda_body(up) && !up.node(0).is_some_and(|s| std::ptr::eq(s, child)))
            {
                return false;
            }
            child = up;
            current = self.parent(up);
        }
        true
    }

    /// `parameter_uses`: what the body of `def_node` does with its
    /// positional parameter `index`; `None` where the parameters do not say
    /// which one it is.
    pub fn parameter_uses(mut self, def_node: &'t Tree, index: usize) -> Option<Vec<Use>> {
        let params = def_node.node(if def_node.kind == "def" { 1 } else { 2 })?;
        let positional: Vec<&Tree> = kids(params)
            .take_while(|p| matches!(p.kind, "arg" | "optarg"))
            .collect();
        let name = sym_at(positional.get(index)?, 0)?;
        self.walk(def_node, None, false, false, false, false);
        let body = match def_node.children.last() {
            Some(Child::Node(body)) => body,
            _ => return Some(Vec::new()),
        };
        let names = [name].into_iter().collect::<HashSet<_>>();
        let mut found = Vec::new();
        self.each_mention(body, Some(def_node), &names, &mut found);
        let mut out = Vec::new();
        for (mention, parent) in found {
            if mention.kind == "lvasgn" {
                return Some(vec![Use::escape()]);
            }
            let in_statement = parent.is_some_and(|p| self.statements.contains(&id(p)));
            out.extend(
                self.value_uses(mention, parent, in_statement)
                    .unwrap_or_else(|| vec![Use::escape()]),
            );
        }
        Some(out)
    }

    fn record_send(&mut self, node: &'t Tree, parent: Option<&'t Tree>, in_statement: bool) {
        let Some(name) = method_name(node) else {
            return;
        };
        self.record(name.clone(), node, parent, in_statement);
        let all = arguments(node);
        let rest = if SENDS_BY_NAME.contains(&name.as_str()) {
            self.record_sent(node, parent, in_statement, all)
        } else {
            all
        };
        self.record_named(node, &name, &rest);
    }

    fn record_named(&mut self, node: &'t Tree, name: &Sym, arguments: &[&'t Tree]) {
        if REFLECTIVE.contains(&name.as_str()) {
            if name.as_str() == "instance_variable_set"
                && arguments.get(1).is_some_and(|v| fresh_value(v))
            {
                if let Some(ivar) = arguments.first() {
                    self.record_fresh_set(node, ivar);
                }
                return;
            }
            let aliased = name.as_str() == "alias_method" && self.memo_on_self(node);
            for argument in arguments {
                if !self.named(argument) {
                    continue;
                }
                let called = Sym::new(literal_text(argument).unwrap_or_default());
                let found = if METHOD_OBJECTS.contains(&name.as_str()) {
                    self.method_object_use(node, &called)
                } else if aliased {
                    self.alias_use(node, called.clone(), arguments.first().copied())
                } else {
                    Use::escape()
                };
                self.push(called, vec![found]);
            }
        } else if STRING_EVALS.contains(&name.as_str()) {
            let site = self.source.eval_site(node);
            for argument in arguments {
                let mut texts = Vec::new();
                each_string(argument, &mut texts);
                for text in texts {
                    self.escape_mentioned(&text, &site);
                }
            }
        }
    }

    fn record_fresh_set(&mut self, node: &'t Tree, ivar: &Tree) {
        if !self.named(ivar) {
            return;
        }
        let parent = self.parent(node);
        let in_statement = parent.is_some_and(|p| self.statements.contains(&id(p)));
        let uses = self
            .value_uses(node, parent, in_statement)
            .unwrap_or_else(|| vec![Use::escape()]);
        self.push(Sym::new(literal_text(ivar).unwrap_or_default()), uses);
    }

    fn record_sent(
        &mut self,
        node: &'t Tree,
        parent: Option<&'t Tree>,
        in_statement: bool,
        arguments: Vec<&'t Tree>,
    ) -> Vec<&'t Tree> {
        let Some(first) = arguments
            .first()
            .filter(|f| matches!(f.kind, "sym" | "str"))
        else {
            return arguments;
        };
        self.record(
            Sym::new(literal_text(first).unwrap_or_default()),
            node,
            parent,
            in_statement,
        );
        arguments[1..].to_vec()
    }

    fn alias_use(&self, node: &Tree, name: Sym, alias: Option<&Tree>) -> Use {
        if !(self.statements.contains(&id(node)) || self.in_class_statement(node)) {
            return Use::escape();
        }
        let alias = alias.and_then(literal_text).map(Sym::new);
        Use {
            owner: Some(self.owner_of(node)),
            aliased: alias.zip(self.on_class_object(node)),
            ..Use::new("escape", Some(name))
        }
    }

    /// Whether a statement of a class body is made on the class object, by a
    /// `class << self`; `None` in the `class <<` of anything else.
    fn on_class_object(&self, node: &Tree) -> Option<bool> {
        let mut current = self.parent(node);
        while let Some(up) = current {
            match up.kind {
                "class" | "module" => return Some(false),
                "sclass" => {
                    return up
                        .node(0)
                        .is_some_and(|on| on.kind == "self")
                        .then_some(true)
                }
                _ => current = self.parent(up),
            }
        }
        Some(false)
    }

    fn record(&mut self, name: Sym, node: &'t Tree, parent: Option<&'t Tree>, in_statement: bool) {
        if !self.names.contains(&name) {
            return;
        }
        let uses = self
            .value_uses(node, parent, in_statement)
            .unwrap_or_else(|| vec![Use::escape()]);
        let owner = self.owner_of(node);
        let uses = uses.into_iter().map(|each| {
            if each.is("escape") || each.owner.is_some() {
                each
            } else {
                Use {
                    owner: Some(owner.clone()),
                    ..each
                }
            }
        });
        let site = if is_send(node) {
            self.source.site(node)
        } else {
            None
        };
        let uses: Vec<Use> = match site {
            Some(site) => {
                let on_self = receiver(node).is_none_or(|r| r.kind == "self");
                uses.map(|mut each| {
                    if on_self {
                        each.self_at = Some(site.clone());
                    } else {
                        each.at = Some(site.clone());
                    }
                    each
                })
                .collect()
            }
            None => uses.collect(),
        };
        self.push(name, uses);
    }

    fn value_uses(
        &mut self,
        node: &'t Tree,
        parent: Option<&'t Tree>,
        in_statement: bool,
    ) -> Option<Vec<Use>> {
        if let Some(parent) = parent.filter(|p| p.kind == "yield" && p.children.len() == 1) {
            if node.kind == "send"
                && (self.memo_on_self(node) || receiver(node).is_some_and(|r| r.kind == "const"))
            {
                if let Some(method) = self.enclosing_method(parent) {
                    return Some(vec![Use::new("yielded", Some(method))]);
                }
            }
        }
        if let Some(parent) =
            parent.filter(|p| is_send(p) && p.node(0).is_some_and(|r| std::ptr::eq(r, node)))
        {
            return self.receiver_uses(node, parent, in_statement, true);
        }
        if let Some(parent) = parent.filter(|p| p.kind == "lvasgn") {
            return self.local_uses(parent);
        }
        if let Some(method) = self.returning_method(node) {
            return Some(vec![Use {
                forwarded_by: Some(method),
                ..Use::new("escape", None)
            }]);
        }
        if let Some(parent) =
            parent.filter(|p| p.kind == "block" && p.node(0).is_some_and(|s| std::ptr::eq(s, node)))
        {
            let grand = self.parent(parent);
            return self.value_uses(parent, grand, in_statement);
        }
        if self.discarded(node, parent) {
            return Some(Vec::new());
        }
        if let Some(parent) = parent.filter(|p| passed_on(node, p)) {
            let grand = self.parent(parent);
            let in_statement = grand.is_some_and(|g| self.statements.contains(&id(g)));
            return self.value_uses(parent, grand, in_statement);
        }
        if parent.is_some_and(|p| p.kind == "splat") {
            return Some(vec![Use::new("receiver", Some(Sym::new("*")))]);
        }
        handed_use(node, parent).map(|handed| vec![handed])
    }

    fn discarded(&self, node: &Tree, parent: Option<&Tree>) -> bool {
        match parent.map(|p| p.kind) {
            Some("class" | "module" | "sclass") => true,
            Some("begin") => {
                let parent = parent.unwrap_or(node);
                let last = match parent.children.last() {
                    Some(Child::Node(last)) => !std::ptr::eq(last, node),
                    _ => true,
                };
                last || self
                    .parent(parent)
                    .is_some_and(|g| matches!(g.kind, "class" | "module" | "sclass"))
            }
            _ => false,
        }
    }

    fn receiver_uses(
        &mut self,
        node: &'t Tree,
        call: &'t Tree,
        in_statement: bool,
        direct: bool,
    ) -> Option<Vec<Use>> {
        let called = method_name(call)?;
        let element_calls = if ITERATIONS.contains(&called.as_str()) {
            self.element_calls(call)?
        } else {
            BTreeSet::new()
        };
        let on_self = self.memo_on_self(node);
        let within = if on_self {
            self.class_method_of(call)
        } else {
            None
        };
        let op_assigned = self.op_assigned(call);
        let direct = direct && !op_assigned && self.parent(call).is_none_or(|p| p.kind != "mlhs");
        let key = call
            .node(2)
            .filter(|k| k.kind == "sym")
            .and_then(|k| sym_at(k, 0));
        let kind = if in_statement && on_self {
            "statement"
        } else {
            "receiver"
        };
        let mut use_ = Use {
            element_calls,
            within: within.clone(),
            direct: Some(direct),
            key: key.clone(),
            ..Use::new(kind, Some(called.clone()))
        };
        let parents = &self.parents;
        use_.key_local = key_local(call, &|n| parents.get(&id(n)).copied().flatten().map(id));
        if KEY_READS.contains(&called.as_str()) {
            let read = if op_assigned {
                self.parent(call).unwrap_or(call)
            } else {
                call
            };
            use_.value = Some(self.element_uses(read));
        }
        if on_self && within.is_none() {
            use_.blocks = self.blocks_to_method(call).filter(|(method, _)| method.1);
        }
        if op_assigned {
            let assigned = Use {
                within,
                key,
                blocks: use_.blocks.clone(),
                ..Use::new(kind, Some(Sym::new(format!("{}=", called.as_str()))))
            };
            Some(vec![assigned, use_])
        } else {
            Some(vec![use_])
        }
    }

    /// `on_self?`: an ivar, or a call on `self` (or on what `[]` reads off
    /// it).
    fn memo_on_self(&self, node: &Tree) -> bool {
        match node.kind {
            "ivar" => true,
            "send" => match receiver(node) {
                None => true,
                Some(r) if r.kind == "self" => true,
                Some(r) => {
                    method_name(node).is_some_and(|m| KEY_READS.contains(&m.as_str()))
                        && self.memo_on_self(r)
                }
            },
            _ => false,
        }
    }

    fn element_uses(&mut self, read: &'t Tree) -> Vec<Use> {
        let parent = self.parent(read);
        let in_statement = parent.is_some_and(|p| self.statements.contains(&id(p)));
        self.value_uses(read, parent, in_statement)
            .unwrap_or_else(|| vec![Use::escape()])
    }

    fn local_uses(&mut self, assignment: &'t Tree) -> Option<Vec<Use>> {
        let mut scope = assignment;
        while let Some(up) = self.parent(scope) {
            if LOCAL_SCOPES.contains(&scope.kind) {
                break;
            }
            scope = up;
        }
        let name = sym_at(assignment, 0)?;
        let scope_parent = self.parent(scope);
        let mut names = HashSet::default();
        names.insert(name);
        let mut found = Vec::new();
        self.each_mention(scope, scope_parent, &names, &mut found);
        let mut out = Vec::new();
        for (mention, parent) in found {
            if std::ptr::eq(mention, assignment) {
                continue;
            }
            match parent {
                Some(parent)
                    if is_send(parent)
                        && parent.node(0).is_some_and(|r| std::ptr::eq(r, mention)) =>
                {
                    out.extend(self.receiver_uses(mention, parent, false, false)?);
                }
                _ => out.push(handed_use(mention, parent)?),
            }
        }
        Some(out)
    }

    fn returning_method(&mut self, node: &'t Tree) -> Option<Sym> {
        let mut scope = self.parent(node);
        while let Some(current) = scope {
            if LOCAL_SCOPES.contains(&current.kind) || is_lambda(current) {
                break;
            }
            scope = self.parent(current);
        }
        let scope = scope.filter(|s| matches!(s.kind, "def" | "defs"))?;
        let returned = self.returned.entry(id(scope)).or_insert_with(|| {
            let mut nodes = HashSet::default();
            if let Some(Child::Node(body)) = scope.children.last() {
                returned_values::each_value(body, false, &mut |value| {
                    nodes.insert(id(value));
                });
            }
            nodes
        });
        if !returned.contains(&id(node)) {
            return None;
        }
        sym_at(scope, if scope.kind == "def" { 0 } else { 1 })
    }

    fn op_assigned(&self, call: &Tree) -> bool {
        self.parent(call).is_some_and(|a| {
            OP_ASSIGNS.contains(&a.kind) && a.node(0).is_some_and(|t| std::ptr::eq(t, call))
        })
    }

    fn element_calls(&mut self, call: &'t Tree) -> Option<BTreeSet<Sym>> {
        let block = self.parent(call).filter(|b| {
            matches!(b.kind, "block" | "numblock")
                && b.node(0).is_some_and(|s| std::ptr::eq(s, call))
        })?;
        let body = block.node(2);
        let mut names = HashSet::default();
        match block.children.get(1) {
            Some(Child::Int(count)) => {
                let count: usize = count.parse().unwrap_or(0);
                names.extend((1..=count).map(|index| Sym::new(format!("_{index}"))));
            }
            Some(Child::Node(params)) => each_param(params, &mut names),
            _ => {}
        }
        self.element_calls_in(&names, body)
    }

    /// `element_calls_in`.
    fn element_calls_in(
        &mut self,
        names: &HashSet<Sym>,
        body: Option<&'t Tree>,
    ) -> Option<BTreeSet<Sym>> {
        let mut found = Vec::new();
        if let Some(body) = body {
            self.each_mention(body, None, names, &mut found);
        }
        let mut calls = BTreeSet::new();
        for (mention, parent) in found {
            match self.element_read(mention, parent)? {
                ElementRead::Call(name) => {
                    calls.insert(name);
                }
                ElementRead::Interpolated => {}
            }
        }
        Some(calls)
    }

    fn element_read(&self, mention: &Tree, parent: Option<&Tree>) -> Option<ElementRead> {
        let parent = parent.filter(|_| mention.kind == "lvar")?;
        match parent.kind {
            "send" | "csend" => {
                let name = method_name(parent)?;
                if self.elements.receiver_names.contains(name.as_str())
                    && parent.node(0).is_some_and(|r| std::ptr::eq(r, mention))
                {
                    return Some(ElementRead::Call(name));
                }
                (self.elements.names.contains(name.as_str())
                    && arguments(parent).iter().any(|a| std::ptr::eq(*a, mention)))
                .then_some(ElementRead::Call(name))
            }
            "begin" => self
                .parent(parent)
                .is_some_and(|g| g.kind == "dstr")
                .then_some(ElementRead::Interpolated),
            _ => None,
        }
    }

    fn each_mention(
        &mut self,
        node: &'t Tree,
        parent: Option<&'t Tree>,
        names: &HashSet<Sym>,
        found: &mut Vec<(&'t Tree, Option<&'t Tree>)>,
    ) {
        let slot = self.parents.entry(id(node)).or_insert(None);
        if slot.is_none() {
            *slot = parent;
        }
        if matches!(node.kind, "lvar" | "lvasgn")
            && sym_at(node, 0).is_some_and(|n| names.contains(&n))
        {
            found.push((node, parent));
        }
        for child in kids(node) {
            self.each_mention(child, Some(node), names, found);
        }
    }

    fn enclosing_method(&self, node: &'t Tree) -> Option<Sym> {
        let mut child: Option<&Tree> = None;
        let mut node = Some(node);
        while let Some(current) = node {
            if matches!(current.kind, "def" | "defs") {
                break;
            }
            if lambda_body(current)
                && !current
                    .node(0)
                    .zip(child)
                    .is_some_and(|(s, c)| std::ptr::eq(s, c))
            {
                break;
            }
            child = Some(current);
            node = self.parent(current);
        }
        match node.map(|n| n.kind) {
            Some("def") => sym_at(node?, 0),
            Some("defs") => sym_at(node?, 1),
            _ => None,
        }
    }

    fn owner_of(&self, node: &Tree) -> String {
        let mut names = Vec::new();
        let mut current = self.parent(node);
        while let Some(up) = current {
            if matches!(up.kind, "class" | "module") {
                if let Some(constant) = up.node(0) {
                    names.insert(0, self.source.text_of(constant));
                }
            }
            current = self.parent(up);
        }
        names.join("::")
    }

    fn in_class_statement(&self, node: &Tree) -> bool {
        let mut child = node;
        let mut current = self.parent(node);
        while let Some(up) = current {
            if LOCAL_SCOPES.contains(&up.kind) {
                return false;
            }
            if lambda_body(up) && !up.node(0).is_some_and(|s| std::ptr::eq(s, child)) {
                return false;
            }
            if self.statements.contains(&id(up)) {
                return true;
            }
            child = up;
            current = self.parent(up);
        }
        false
    }

    fn class_method_of(&self, node: &'t Tree) -> Option<Sym> {
        let (name, singleton) = self.defined_in(node)?;
        singleton.then_some(name)
    }

    fn defined_in(&self, node: &'t Tree) -> Option<MethodOf> {
        self.enclosing_method(node)?;
        let mut current = node;
        while !matches!(current.kind, "def" | "defs") {
            current = self.parent(current)?;
        }
        self.method_of_def(current)
    }

    fn blocks_to_method(&self, node: &'t Tree) -> Option<(MethodOf, Vec<(String, Sym)>)> {
        let mut blocks = Vec::new();
        let mut child = node;
        let mut current = self.parent(node);
        while let Some(up) = current {
            if matches!(up.kind, "def" | "defs") {
                break;
            }
            if matches!(up.kind, "class" | "module" | "sclass") {
                return None;
            }
            if lambda_body(up) && !up.node(0).is_some_and(|s| std::ptr::eq(s, child)) {
                let send = up.node(0)?;
                let site = if is_send(send) {
                    self.source.site(send)
                } else {
                    None
                }?;
                blocks.push((site, method_name(send)?));
            }
            child = up;
            current = self.parent(up);
        }
        let method = self.method_of_def(current?)?;
        (!blocks.is_empty()).then_some((method, blocks))
    }

    fn in_instance_method(&self, parent: Option<&'t Tree>) -> bool {
        let mut node = parent;
        while let Some(current) = node {
            if matches!(current.kind, "def" | "defs") {
                break;
            }
            node = self.parent(current);
        }
        match node {
            Some(def) => self
                .method_of_def(def)
                .is_some_and(|(name, singleton)| !singleton && Some(name) == sym_at(def, 0)),
            None => false,
        }
    }

    fn method_of_def(&self, node: &Tree) -> Option<MethodOf> {
        let name = sym_at(node, if node.kind == "def" { 0 } else { 1 })?;
        if node.kind == "defs" {
            return node
                .node(0)
                .is_some_and(|r| r.kind == "self")
                .then_some((name, true));
        }
        let mut parent = self.parent(node);
        if parent.is_some_and(|p| p.kind == "begin") {
            parent = parent.and_then(|p| self.parent(p));
        }
        match parent {
            Some(sclass) if sclass.kind == "sclass" => sclass
                .node(0)
                .is_some_and(|r| r.kind == "self")
                .then_some((name, true)),
            _ => Some((name, false)),
        }
    }

    fn method_object_use(&self, node: &Tree, called: &Sym) -> Use {
        let on_self = receiver(node).is_none_or(|r| r.kind == "self");
        let site = self.source.site(node);
        Use {
            at: if on_self { None } else { site.clone() },
            self_at: if on_self { site } else { None },
            owner: Some(self.owner_of(node)),
            ..Use::new("escape", Some(called.clone()))
        }
    }

    fn named(&self, node: &Tree) -> bool {
        literal_text(node).is_some_and(|text| self.names.contains(&Sym::new(text)))
    }

    fn escape_mentioned(&mut self, text: &str, site: &str) {
        let mut mentioned: Vec<Sym> = self
            .names
            .iter()
            .filter(|name| mentions(text, name.as_str()))
            .cloned()
            .collect();
        if mentioned.is_empty() || self.folded_evals.contains(site) {
            return;
        }
        mentioned.sort();
        for name in mentioned {
            self.push(name, vec![Use::escape()]);
        }
    }
}

enum ElementRead {
    Call(Sym),
    Interpolated,
}

fn is_lambda(node: &Tree) -> bool {
    lambda_body(node) && node.node(0).is_some_and(|s| s.kind == "lambda")
}

fn fresh_value(value: &Tree) -> bool {
    (value.kind == "hash" && value.children.is_empty()) || fresh_object(value)
}

/// `handed_use`: an argument of a call, by its position.
fn handed_use(node: &Tree, parent: Option<&Tree>) -> Option<Use> {
    let parent = parent.filter(|p| is_send(p))?;
    let arguments = arguments(parent);
    let index = arguments.iter().position(|a| std::ptr::eq(*a, node))?;
    if arguments[..=index]
        .iter()
        .any(|a| matches!(a.kind, "splat" | "block_pass" | "hash"))
    {
        return None;
    }
    Some(Use {
        handed_to: Some((method_name(parent)?, index)),
        ..Use::escape()
    })
}

fn passed_on(node: &Tree, parent: &Tree) -> bool {
    returned_values::value_children(parent)
        .into_iter()
        .flatten()
        .any(|child| std::ptr::eq(child, node))
}

fn each_param(node: &Tree, names: &mut HashSet<Sym>) {
    match node.kind {
        "arg" | "procarg0" | "optarg" | "restarg" | "blockarg" | "shadowarg" => {
            match sym_at(node, 0) {
                Some(name) => {
                    names.insert(name);
                }
                None => {
                    for child in kids(node) {
                        each_param(child, names);
                    }
                }
            }
        }
        _ => {
            for child in kids(node) {
                each_param(child, names);
            }
        }
    }
}

fn each_string(node: &Tree, out: &mut Vec<String>) {
    if node.kind == "str" {
        if let Some(Child::Str(text)) = node.children.first() {
            out.push(String::from_utf8_lossy(text).into_owned());
        }
    }
    for child in kids(node) {
        each_string(child, out);
    }
}

fn word(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/// `text.match?(/(?<![\w@])name(?!\w)/)`.
fn mentions(text: &str, name: &str) -> bool {
    if name.is_empty() {
        return true;
    }
    let mut start = 0;
    while let Some(found) = text[start..].find(name) {
        let at = start + found;
        let before = text[..at].chars().next_back();
        let after = text[at + name.len()..].chars().next();
        if !before.is_some_and(|c| word(c) || c == '@') && !after.is_some_and(word) {
            return true;
        }
        start = at + text[at..].chars().next().map_or(1, char::len_utf8);
    }
    false
}
