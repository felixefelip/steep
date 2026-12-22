//! `Contracts::Inferrer` and `Contracts::Runner`: the preconditions each
//! method body proves it needs, closed over the self-call graph together
//! with whether their call sites enforce them, and `Contracts::Writer`.

use steep_types::collections::HashMap;

use steep_syntax::{Child, Tree};
use steep_types::Types;

use crate::construction::Typing;
use crate::contracts::{self, AttrAliases, Expr, LocalAliases, MethodContract, Predicate, Store};
use crate::registries::ReturnAliases;
use crate::yaml_emit::{self, Value};

/// `Contracts::MethodContract` before enforcement is decided.
#[derive(Clone, Debug)]
pub struct Contract {
    pub key: String,
    pub requires: Vec<Predicate>,
}

fn kids(node: &Tree) -> impl Iterator<Item = &Tree> {
    node.children.iter().filter_map(|child| match child {
        Child::Node(tree) => Some(tree),
        _ => None,
    })
}

fn node_at(node: &Tree, index: usize) -> Option<&Tree> {
    match node.children.get(index) {
        Some(Child::Node(child)) => Some(child),
        _ => None,
    }
}

fn sym_at(node: &Tree, index: usize) -> Option<String> {
    crate::construction::sym(node.children.get(index))
}

fn range(node: &Tree) -> Option<(u32, u32)> {
    let range = node.loc.as_ref()?.expression?;
    Some((range.begin, range.end))
}

/// `Inferrer.infer`.
pub fn infer(root: &Tree, typing: &Typing, return_aliases: &ReturnAliases) -> Vec<Contract> {
    let mut originals: HashMap<(&'static str, u32, u32), &Tree> = HashMap::default();
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        if let Some((begin, end)) = range(node) {
            originals.entry((node.kind, begin, end)).or_insert(node);
        }
        let mut children: Vec<&Tree> = kids(node).collect();
        children.reverse();
        stack.extend(children);
    }
    let inferrer = Inferrer {
        errors: typing
            .errors()
            .into_iter()
            .filter_map(|(class, node)| {
                // SAFETY: every error node is a node of the checked tree or
                // one the typing keeps.
                let node = unsafe { &*node? };
                let (begin, end) = range(node)?;
                let original = originals
                    .get(&(node.kind, begin, end))
                    .copied()
                    .unwrap_or(node);
                Some((class, original))
            })
            .collect(),
        return_aliases,
    };
    let mut results: Vec<(String, Vec<Predicate>)> = Vec::new();
    inferrer.walk_classes(Some(root), &[], &mut |def, class_name| {
        let obligations = inferrer.collect_obligations(def, class_name);
        if obligations.is_empty() && !inferrer.self_rooted_argument_mismatch(def) {
            return;
        }
        let key = format!("{class_name}#{}", sym_at(def, 0).unwrap_or_default());
        let slot = match results.iter().position(|(k, _)| *k == key) {
            Some(i) => i,
            None => {
                results.push((key, Vec::new()));
                results.len() - 1
            }
        };
        for predicate in obligations {
            if !results[slot].1.contains(&predicate) {
                results[slot].1.push(predicate);
            }
        }
    });
    results
        .into_iter()
        .map(|(key, requires)| Contract { key, requires })
        .collect()
}

struct Inferrer<'t, 'r> {
    errors: Vec<(&'static str, &'t Tree)>,
    return_aliases: &'r ReturnAliases,
}

impl<'t> Inferrer<'t, '_> {
    fn walk_classes(
        &self,
        node: Option<&'t Tree>,
        nesting: &[String],
        f: &mut impl FnMut(&'t Tree, &str),
    ) {
        let Some(node) = node else {
            return;
        };
        let nested = || -> Vec<String> {
            let mut inner = nesting.to_vec();
            inner.extend(node_at(node, 0).and_then(const_name));
            inner
        };
        match node.kind {
            "class" => self.walk_classes(node_at(node, 2), &nested(), f),
            "module" => self.walk_classes(node_at(node, 1), &nested(), f),
            "def" => {
                if !nesting.is_empty() {
                    f(node, &nesting.join("::"));
                }
            }
            "sclass" => self.walk_classes(node_at(node, 1), nesting, f),
            _ => {
                for child in kids(node) {
                    self.walk_classes(Some(child), nesting, f);
                }
            }
        }
    }

    fn within(&self, def: &Tree, class: &str) -> Vec<&'t Tree> {
        let Some((begin, end)) = range(def) else {
            return Vec::new();
        };
        self.errors
            .iter()
            .filter(|(c, node)| {
                *c == class && range(node).is_some_and(|(b, _)| begin <= b && b <= end)
            })
            .map(|(_, node)| *node)
            .collect()
    }

    fn collect_obligations(&self, def: &'t Tree, class_name: &str) -> Vec<Predicate> {
        let Some(body) = node_at(def, 2) else {
            return Vec::new();
        };
        let aliases = contracts::local_attr_aliases(Some(body), class_name, self.return_aliases);
        let locals = contracts::local_aliases(Some(body));
        let mut parents: HashMap<*const Tree, &Tree> = HashMap::default();
        let mut stack = vec![body];
        while let Some(node) = stack.pop() {
            if node.kind == "send" {
                if let Some(receiver) = node_at(node, 0).filter(|r| r.kind == "send") {
                    parents.insert(receiver as *const Tree, node);
                }
            }
            stack.extend(kids(node));
        }
        let mut obligations = Vec::new();
        for call in self.within(def, "Ruby::NoMethod") {
            if let Some(expr) =
                node_at(call, 0).and_then(|r| self_path_to_expr(r, &aliases, &locals))
            {
                obligations.push(Predicate::NotNil(expr));
            }
            let mut node = call;
            while let Some(parent) = parents.get(&(node as *const Tree)) {
                if let Some(expr) = self_path_to_expr(node, &aliases, &locals) {
                    obligations.push(Predicate::NotNil(expr));
                }
                node = parent;
            }
        }
        obligations
    }

    fn self_rooted_argument_mismatch(&self, def: &Tree) -> bool {
        if node_at(def, 2).is_none() {
            return false;
        }
        self.within(def, "Ruby::ArgumentTypeMismatch")
            .iter()
            .any(|node| self_path_to_expr(node, &Vec::new(), &Vec::new()).is_some())
    }
}

fn const_name(node: &Tree) -> Option<String> {
    if node.kind != "const" {
        return None;
    }
    let name = sym_at(node, 1)?;
    match node_at(node, 0).and_then(const_name) {
        Some(parent) => Some(format!("{parent}::{name}")),
        None => Some(name),
    }
}

/// `Inferrer#self_path_to_expr`.
fn self_path_to_expr(node: &Tree, aliases: &AttrAliases, locals: &LocalAliases) -> Option<Expr> {
    if let Some(path) = contracts::local_path(node, locals) {
        return Some(Expr::self_path(path));
    }
    if node.kind != "send" {
        return None;
    }
    let mut methods: Vec<String> = Vec::new();
    let mut current = Some(node);
    while let Some(send) = current.filter(|n| n.kind == "send") {
        if send.children.len() != 2 {
            return None;
        }
        let method = sym_at(send, 1)?;
        let receiver = node_at(send, 0);
        if let Some(local) = receiver
            .filter(|r| r.kind == "lvar")
            .and_then(|r| sym_at(r, 0))
        {
            if let Some((_, path)) = aliases
                .iter()
                .find(|((l, attr), _)| *l == local && *attr == method)
            {
                let mut full = path.clone();
                full.extend(methods);
                return Some(Expr::self_path(&full));
            }
        }
        methods.insert(0, method);
        current = receiver;
    }
    if let Some(path) = current.and_then(|c| contracts::local_path(c, locals)) {
        let mut full = path.to_vec();
        full.extend(methods);
        return Some(Expr::self_path(&full));
    }
    if current.is_some_and(|c| c.kind != "self") {
        return None;
    }
    Some(Expr::self_path(&methods))
}

/// What one `Enforcement` pass observed over the whole program.
#[derive(Default)]
pub struct Observations {
    pub call_sites: Vec<(String, bool)>,
    pub obligations: Vec<(String, Expr)>,
    pub receivers: Vec<(String, String)>,
}

impl Observations {
    pub fn add(&mut self, typing: &Typing) {
        let (call_sites, obligations, receivers) = typing.contract_records();
        self.call_sites.extend(call_sites);
        self.obligations.extend(obligations);
        self.receivers.extend(receivers);
    }
}

/// `Runner#merge`.
pub fn merge(contracts: Vec<Contract>) -> Vec<Contract> {
    let mut by_key: Vec<Contract> = Vec::new();
    for contract in contracts {
        match by_key.iter_mut().find(|c| c.key == contract.key) {
            Some(existing) => {
                for predicate in contract.requires {
                    if !existing.requires.contains(&predicate) {
                        existing.requires.push(predicate);
                    }
                }
            }
            None => by_key.push(contract),
        }
    }
    by_key
}

const MAX_PASSES: usize = 20;

/// `Runner#close_and_enforce`: each contract with its `enforced` flag.
/// `analyze` checks the whole program against a store.
pub fn close_and_enforce(
    contracts: Vec<Contract>,
    mut analyze: impl FnMut(&Store) -> Observations,
) -> Vec<(Contract, bool)> {
    if contracts.is_empty() {
        return Vec::new();
    }
    let mut by_key = contracts;
    let mut enforced: HashMap<String, bool> = HashMap::default();
    for _ in 0..MAX_PASSES {
        let store = Store::new(
            by_key
                .iter()
                .map(|c| MethodContract {
                    key: c.key.clone(),
                    requires: c.requires.clone(),
                    enforced: enforced.get(&c.key).copied().unwrap_or(false),
                })
                .collect(),
        );
        let observations = analyze(&store);

        let mut seen: HashMap<&str, (usize, usize)> = HashMap::default();
        for (key, satisfied) in &observations.call_sites {
            let bucket = seen.entry(key.as_str()).or_default();
            bucket.0 += 1;
            if !satisfied {
                bucket.1 += 1;
            }
        }
        let result: HashMap<String, bool> = by_key
            .iter()
            .map(|c| {
                let (count, unsatisfied) = seen.get(c.key.as_str()).copied().unwrap_or_default();
                (c.key.clone(), count > 0 && unsatisfied == 0)
            })
            .collect();

        let obligations_changed = apply_obligations(&mut by_key, &observations.obligations);
        let self_types_changed =
            apply_self_types(&mut by_key, &agreed_self_types(&observations.receivers));
        let enforced_changed = result != enforced;
        enforced = result;
        if !(obligations_changed || self_types_changed || enforced_changed) {
            break;
        }
    }
    by_key
        .into_iter()
        .filter(|c| !c.requires.is_empty())
        .map(|c| {
            let flag = enforced.get(&c.key).copied().unwrap_or(false);
            (c, flag)
        })
        .collect()
}

fn agreed_self_types(receivers: &[(String, String)]) -> HashMap<String, String> {
    let mut by_key: Vec<(&str, Vec<&str>)> = Vec::new();
    for (key, ty) in receivers {
        match by_key.iter_mut().find(|(k, _)| k == key) {
            Some((_, types)) => {
                if !types.contains(&ty.as_str()) {
                    types.push(ty);
                }
            }
            None => by_key.push((key, vec![ty])),
        }
    }
    by_key
        .into_iter()
        .filter_map(|(key, types)| {
            let types: Vec<&str> = types.into_iter().filter(|t| *t != "untyped").collect();
            (types.len() == 1).then(|| (key.to_string(), types[0].to_string()))
        })
        .collect()
}

fn apply_obligations(by_key: &mut Vec<Contract>, obligations: &[(String, Expr)]) -> bool {
    let mut changed = false;
    for (key, expr) in obligations {
        let predicate = Predicate::NotNil(expr.clone());
        let index = match by_key.iter().position(|c| c.key == *key) {
            Some(i) => i,
            None => {
                by_key.push(Contract {
                    key: key.clone(),
                    requires: Vec::new(),
                });
                by_key.len() - 1
            }
        };
        if by_key[index].requires.contains(&predicate) {
            continue;
        }
        by_key[index].requires.push(predicate);
        changed = true;
    }
    changed
}

fn apply_self_types(by_key: &mut [Contract], self_types: &HashMap<String, String>) -> bool {
    let mut changed = false;
    for contract in by_key.iter_mut() {
        let observed = self_types.get(&contract.key);
        if observed.is_some_and(|t| !refining_type(t)) {
            continue;
        }
        let current = contract.requires.iter().find_map(|r| match r {
            Predicate::SelfType(t) => Some(t),
            _ => None,
        });
        if current == observed {
            continue;
        }
        contract
            .requires
            .retain(|r| !matches!(r, Predicate::SelfType(_)));
        if let Some(observed) = observed {
            contract
                .requires
                .push(Predicate::SelfType(observed.clone()));
        }
        changed = true;
    }
    changed
}

/// `Runner#refining_type?`: an intersection that RBS reads back.
fn refining_type(text: &str) -> bool {
    let mut types = Types::new();
    match steep_rbs::fragment::parse_type(text, false, &mut types) {
        Ok(Some(parsed)) => types.text(types.node(parsed.ty).kind) == "Intersection",
        _ => false,
    }
}

fn expr_value(expr: &Expr) -> Value {
    match expr {
        Expr::SelfRef => Value::Map(vec![("kind".into(), "self".into())]),
        Expr::Send {
            receiver,
            method,
            chain,
        } => {
            let mut payload = vec![
                ("kind".into(), "send".into()),
                ("receiver".into(), expr_value(receiver)),
                ("method".into(), Value::from(method.as_str())),
            ];
            if !chain.is_empty() {
                payload.push((
                    "chain".into(),
                    Value::Seq(chain.iter().map(|m| Value::from(m.as_str())).collect()),
                ));
            }
            Value::Map(payload)
        }
    }
}

/// `Writer#dump`, or `None` where `Runner#write` deletes the sidecar.
pub fn dump(contracts: &[(Contract, bool)]) -> Option<String> {
    if contracts.is_empty() {
        return None;
    }
    let split = |key: &str| -> (String, bool, String) {
        let at = key.find(['#', '.']).unwrap_or(key.len());
        let method = key.get(at + 1..).unwrap_or("").to_string();
        (key[..at].to_string(), key[at..].starts_with('.'), method)
    };
    let mut sorted: Vec<&(Contract, bool)> = contracts.iter().collect();
    sorted.sort_by_key(|(c, _)| split(&c.key));
    let methods = sorted
        .into_iter()
        .map(|(contract, enforced)| {
            let requires = contract
                .requires
                .iter()
                .map(|predicate| match predicate {
                    Predicate::NotNil(expr) => Value::Map(vec![
                        ("kind".into(), "not_nil".into()),
                        ("expr".into(), expr_value(expr)),
                    ]),
                    Predicate::SelfType(ty) => Value::Map(vec![
                        ("kind".into(), "self_type".into()),
                        ("type".into(), Value::from(ty.as_str())),
                    ]),
                })
                .collect();
            let mut payload = vec![("requires".into(), Value::Seq(requires))];
            if !enforced {
                payload.push(("enforced".into(), Value::Bool(false)));
            }
            (Value::from(contract.key.as_str()), Value::Map(payload))
        })
        .collect();
    let document = Value::Map(vec![
        ("version".into(), Value::Int(1)),
        ("methods".into(), Value::Map(methods)),
    ]);
    Some(yaml_emit::dump(&document))
}
