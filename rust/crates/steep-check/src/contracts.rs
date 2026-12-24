//! `Steep::Contracts::Store`: the preconditions the
//! `sig/generated/.steep_contracts.yml` sidecar declares, and
//! `Contracts::AliasResolver`, which reads which locals of a method body
//! stand for a path off `self`.

use std::collections::BTreeSet;
use steep_types::collections::HashMap;

use steep_syntax::{Child, Tree};

use crate::postconditions::Raw;

/// `DEFAULT_SIDECAR_PATH`.
pub const SIDECAR_PATH: &str = "sig/generated/.steep_contracts.yml";
const SCHEMA_VERSION: i64 = 1;

/// `Contracts::Expr`: `self`, or a chain of reads off it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    SelfRef,
    Send {
        receiver: Box<Expr>,
        method: String,
        chain: Vec<String>,
    },
}

impl Expr {
    fn parse(raw: &Raw) -> Option<Expr> {
        match raw.get("kind").str() {
            Some("self") => Some(Expr::SelfRef),
            Some("send") => {
                let receiver = Expr::parse(raw.get("receiver"))?;
                let method = raw.get("method").to_s()?;
                let chain = match raw.get("chain") {
                    Raw::Nil => Vec::new(),
                    Raw::Array(items) => items
                        .iter()
                        .map(|item| item.to_s())
                        .collect::<Option<_>>()?,
                    _ => return None,
                };
                Some(Expr::Send {
                    receiver: Box::new(receiver),
                    method,
                    chain,
                })
            }
            _ => None,
        }
    }

    /// A self-rooted `Send` of `path`.
    pub(crate) fn self_path(path: &[String]) -> Expr {
        Expr::Send {
            receiver: Box::new(Expr::SelfRef),
            method: path[0].clone(),
            chain: path[1..].to_vec(),
        }
    }

    /// `contract_expression_source`: `self.a.b`.
    pub fn source(&self) -> String {
        match self {
            Expr::SelfRef => "self".to_string(),
            Expr::Send { method, chain, .. } => {
                let mut parts = vec![method.as_str()];
                parts.extend(chain.iter().map(String::as_str));
                format!("self.{}", parts.join("."))
            }
        }
    }

    /// How the construction oracle writes an expression.
    pub fn text(&self) -> String {
        match self {
            Expr::SelfRef => "self".to_string(),
            Expr::Send {
                receiver,
                method,
                chain,
            } => format!("{}.{method}[{}]", receiver.text(), chain.join(",")),
        }
    }
}

/// `Contracts::Predicate`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Predicate {
    NotNil(Expr),
    /// The RBS type `self` is on entry, as written.
    SelfType(String),
}

impl Predicate {
    fn parse(raw: &Raw) -> Option<Predicate> {
        match raw.get("kind").str() {
            Some("not_nil") => Expr::parse(raw.get("expr")).map(Predicate::NotNil),
            Some("self_type") => match raw.get("type") {
                Raw::Str(ty) if !ty.is_empty() => Some(Predicate::SelfType(ty.clone())),
                _ => None,
            },
            _ => None,
        }
    }
}

/// `Contracts::MethodContract`.
#[derive(Clone, Debug)]
pub struct MethodContract {
    pub key: String,
    pub requires: Vec<Predicate>,
    pub enforced: bool,
}

impl MethodContract {
    fn parse(key: &str, payload: &Raw) -> Option<MethodContract> {
        if !valid_key(key) {
            return None;
        }
        let requires: Vec<Predicate> = match payload.get("requires") {
            Raw::Array(items) => items.iter().filter_map(Predicate::parse).collect(),
            _ => Vec::new(),
        };
        if requires.is_empty() {
            return None;
        }
        let enforced = match payload
            .pairs()
            .iter()
            .find(|(k, _)| matches!(k, Raw::Str(s) if s == "enforced"))
        {
            Some((_, value)) => *value != Raw::Bool(false),
            None => true,
        };
        Some(MethodContract {
            key: key.to_string(),
            requires,
            enforced,
        })
    }
}

/// `MethodContract::KEY_PATTERN`.
fn valid_key(key: &str) -> bool {
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let Some(first) = key.chars().next() else {
        return false;
    };
    if !first.is_ascii_uppercase() {
        return false;
    }
    let Some(at) = key.find(|c: char| !(word(c) || c == ':')) else {
        return false;
    };
    let (kind, method) = (&key[at..at + 1], &key[at + 1..]);
    (kind == "#" || kind == ".")
        && !method.is_empty()
        && method
            .chars()
            .all(|c| word(c) || "!?=[]<>+-*/%&|^~".contains(c))
}

/// `Contracts::Store`.
#[derive(Clone, Debug, Default)]
pub struct Store {
    methods: HashMap<String, MethodContract>,
    /// The sidecar's absolute path.
    pub source: Option<String>,
}

impl Store {
    /// `Store.from_hash` of what `YAML.safe_load` read from `source`.
    pub fn from_raw(raw: &Raw, source: &str) -> Store {
        let source = Some(source.to_string());
        match raw.get("version") {
            Raw::Nil | Raw::Bool(false) | Raw::Int(SCHEMA_VERSION) => {}
            _ => {
                return Store {
                    methods: HashMap::default(),
                    source,
                }
            }
        }
        let methods = raw
            .get("methods")
            .pairs()
            .iter()
            .filter_map(|(key, payload)| {
                let key = key.to_s()?;
                Some((key.clone(), MethodContract::parse(&key, payload)?))
            })
            .collect();
        Store { methods, source }
    }

    /// `Store.new(methods:, source: nil)`: every contract kept, a candidate
    /// with no requirement too.
    pub fn new(methods: Vec<MethodContract>) -> Store {
        Store {
            methods: methods.into_iter().map(|m| (m.key.clone(), m)).collect(),
            source: None,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.methods.is_empty()
    }

    /// `lookup_instance`.
    pub fn lookup_instance(&self, type_name: &str, method_name: &str) -> Option<&MethodContract> {
        self.methods.get(&format!("{type_name}#{method_name}"))
    }
}

fn sym_at(node: &Tree, index: usize) -> Option<String> {
    crate::construction::sym(node.children.get(index))
}

fn node_at(node: &Tree, index: usize) -> Option<&Tree> {
    match node.children.get(index) {
        Some(Child::Node(child)) => Some(child),
        _ => None,
    }
}

/// A send's receiver, its method and whether it takes no arguments.
fn send_parts(node: &Tree) -> Option<(Option<&Tree>, String, bool)> {
    if node.kind != "send" {
        return None;
    }
    Some((node_at(node, 0), sym_at(node, 1)?, node.children.len() == 2))
}

fn is_self(node: Option<&Tree>) -> bool {
    node.is_none_or(|node| node.kind == "self")
}

/// `AliasResolver.self_path`: `self.a.b` as `[a, b]`.
pub(crate) fn self_path(node: Option<&Tree>) -> Option<Vec<String>> {
    let mut methods = Vec::new();
    let mut current = node;
    if current?.kind != "send" {
        return None;
    }
    while let Some((receiver, method, plain)) = current.and_then(send_parts) {
        if !plain {
            return None;
        }
        methods.insert(0, method);
        current = receiver;
    }
    is_self(current).then_some(methods)
}

/// `{ [local, attr] => path }`.
pub(crate) type AttrAliases = Vec<((String, String), Vec<String>)>;

/// A local that holds a self path from the end of its assignment on.
pub(crate) struct LocalAlias {
    pub path: Vec<String>,
    pub after: u32,
}

/// `{ local => { path:, after: } }`.
pub(crate) type LocalAliases = Vec<(String, LocalAlias)>;

/// `AliasResolver.resolve_self_path`.
pub(crate) fn resolve_self_path(
    node: &Tree,
    aliases: &AttrAliases,
    locals: &LocalAliases,
) -> Option<Vec<String>> {
    let mut methods: Vec<String> = Vec::new();
    let mut current = Some(node);
    if node.kind != "send" {
        return None;
    }
    while let Some((receiver, method, plain)) = current.and_then(send_parts) {
        if !plain {
            return None;
        }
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
                return Some(full);
            }
        }
        methods.insert(0, method);
        current = receiver;
    }
    if let Some(path) = current.and_then(|c| local_path(c, locals)) {
        let mut full = path.to_vec();
        full.extend(methods);
        return Some(full);
    }
    is_self(current).then_some(methods)
}

pub(crate) fn local_path<'l>(node: &Tree, locals: &'l LocalAliases) -> Option<&'l [String]> {
    if node.kind != "lvar" {
        return None;
    }
    let name = sym_at(node, 0)?;
    let (_, local) = locals.iter().find(|(known, _)| *known == name)?;
    let position = node.loc.as_ref()?.expression?.begin;
    (position >= local.after).then_some(local.path.as_slice())
}

fn walk<'t>(node: Option<&'t Tree>, f: &mut impl FnMut(&'t Tree)) {
    let Some(node) = node else { return };
    f(node);
    for child in &node.children {
        if let Child::Node(child) = child {
            walk(Some(child), f);
        }
    }
}

/// `AliasResolver.local_attr_aliases`: the `local.attr = <self path>`
/// writes of a body, and the readers of what `local = <self call>` returns
/// that `return_aliases` knows as self paths.
pub(crate) fn local_attr_aliases(
    body: Option<&Tree>,
    class_name: &str,
    return_aliases: &crate::registries::ReturnAliases,
) -> AttrAliases {
    let mut aliases: AttrAliases = Vec::new();
    let set = |aliases: &mut AttrAliases, key: (String, String), path: Vec<String>| match aliases
        .iter_mut()
        .find(|(known, _)| *known == key)
    {
        Some(slot) => slot.1 = path,
        None => aliases.push((key, path)),
    };
    walk(body, &mut |node| {
        if node.kind == "lvasgn" {
            let (Some(local), Some(method)) =
                (sym_at(node, 0), node_at(node, 1).and_then(self_call_method))
            else {
                return;
            };
            let Some(readers) = return_aliases.get(&format!("{class_name}#{method}")) else {
                return;
            };
            for (reader, path) in readers {
                set(&mut aliases, (local.clone(), reader.clone()), path.clone());
            }
            return;
        }
        if node.kind != "send" {
            return;
        }
        let Some(local) = node_at(node, 0)
            .filter(|r| r.kind == "lvar")
            .and_then(|r| sym_at(r, 0))
        else {
            return;
        };
        let Some(method) = sym_at(node, 1) else {
            return;
        };
        let Some(attr) = method.strip_suffix('=') else {
            return;
        };
        if node.children.len() != 3 {
            return;
        }
        let Some(path) = self_path(node_at(node, 2)) else {
            return;
        };
        set(&mut aliases, (local, attr.to_string()), path);
    });
    aliases
}

/// `AliasResolver.self_call_method`: `m` or `self.m`, without arguments.
fn self_call_method(node: &Tree) -> Option<String> {
    let (receiver, method, plain) = send_parts(node)?;
    (plain && receiver.is_none_or(|r| r.kind == "self")).then_some(method)
}

/// The locals `AliasResolver.local_aliases` finds in each `def` body of
/// `code`, with the method's name and the line its `def` starts on.
pub fn def_local_aliases(
    code: &[u8],
    path: &str,
) -> Result<Vec<(String, usize, Vec<String>)>, String> {
    let Some(root) = steep_syntax::parse(code, path)? else {
        return Ok(Vec::new());
    };
    let lines = crate::source::Lines::new(code);
    let mut found = Vec::new();
    each_def_local_aliases(&root, &lines, &mut found);
    Ok(found)
}

fn each_def_local_aliases(
    node: &Tree,
    lines: &crate::source::Lines,
    found: &mut Vec<(String, usize, Vec<String>)>,
) {
    let (name, body) = match node.kind {
        "def" => (node.children.first(), node.children.get(2)),
        "defs" => (node.children.get(1), node.children.get(3)),
        _ => (None, None),
    };
    if let (Some(Child::Sym(name)), Some(Child::Node(body))) = (name, body) {
        let begin = node
            .loc
            .as_ref()
            .and_then(|loc| loc.expression)
            .map(|range| range.begin);
        if let Some(begin) = begin {
            let locals = local_aliases(Some(body))
                .into_iter()
                .map(|(local, _)| local)
                .collect();
            found.push((
                String::from_utf8_lossy(name).into_owned(),
                lines.line(begin),
                locals,
            ));
        }
    }
    for child in &node.children {
        if let Child::Node(child) = child {
            each_def_local_aliases(child, lines, found);
        }
    }
}

/// `AliasResolver.local_aliases`.
pub(crate) fn local_aliases(body: Option<&Tree>) -> LocalAliases {
    let mut writes: Vec<(String, Vec<&Tree>)> = Vec::new();
    let mut parameters = BTreeSet::new();
    let mut written_readers = BTreeSet::new();
    walk(body, &mut |node| match node.kind {
        "lvasgn" => {
            if let Some(name) = sym_at(node, 0) {
                match writes.iter_mut().find(|(known, _)| *known == name) {
                    Some(slot) => slot.1.push(node),
                    None => writes.push((name, vec![node])),
                }
            }
        }
        "arg" | "optarg" | "restarg" | "kwarg" | "kwoptarg" | "kwrestarg" | "blockarg"
        | "shadowarg" | "procarg0" => {
            if let Some(name) = sym_at(node, 0) {
                parameters.insert(name);
            }
        }
        "send" => {
            if let Some(method) = sym_at(node, 1) {
                if is_self(node_at(node, 0)) && method != "==" {
                    if let Some(reader) = method.strip_suffix('=') {
                        written_readers.insert(reader.to_string());
                    }
                }
            }
        }
        _ => {}
    });
    let mut locals = Vec::new();
    for (name, assignments) in writes {
        let [assignment] = assignments.as_slice() else {
            continue;
        };
        if parameters.contains(&name) {
            continue;
        }
        let Some(path) = self_path(node_at(assignment, 1)) else {
            continue;
        };
        if written_readers.contains(&path[0]) {
            continue;
        }
        let Some(after) = assignment
            .loc
            .as_ref()
            .and_then(|loc| loc.expression)
            .map(|range| range.end)
        else {
            continue;
        };
        locals.push((name, LocalAlias { path, after }));
    }
    locals
}

/// `find_method_def_body`: the body of the `def` named `method` in the class
/// or module `class_name` of the tree. A matching `def` with an empty body is
/// passed over, as the search goes on past a `nil`.
pub(crate) fn method_body<'t>(root: &'t Tree, class_name: &str, method: &str) -> Option<&'t Tree> {
    find_def_in(Some(root), class_name, method, &[])
}

fn find_def_in<'t>(
    node: Option<&'t Tree>,
    class_name: &str,
    method: &str,
    nesting: &[String],
) -> Option<&'t Tree> {
    let node = node?;
    match node.kind {
        "class" | "module" => {
            let mut inner = nesting.to_vec();
            if let Some(name) = node_at(node, 0).and_then(const_name_of) {
                inner.push(name);
            }
            let body = node_at(node, if node.kind == "class" { 2 } else { 1 });
            find_def_in(body, class_name, method, &inner)
        }
        "def" => {
            if nesting.join("::") == class_name && sym_at(node, 0).as_deref() == Some(method) {
                node_at(node, 2)
            } else {
                None
            }
        }
        _ => node.children.iter().find_map(|child| match child {
            Child::Node(child) => find_def_in(Some(child), class_name, method, nesting),
            _ => None,
        }),
    }
}

fn const_name_of(node: &Tree) -> Option<String> {
    if node.kind != "const" {
        return None;
    }
    let name = sym_at(node, 1)?;
    match node_at(node, 0) {
        None => Some(name),
        Some(scope) if scope.kind == "cbase" => Some(name),
        Some(scope) if scope.kind == "const" => Some(match const_name_of(scope) {
            Some(prefix) => format!("{prefix}::{name}"),
            None => name,
        }),
        Some(_) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::def_local_aliases;

    #[test]
    fn def_local_aliases_find_the_locals_that_hold_a_reader_of_self() {
        let code = "class Box\n  def a\n    t = title\n    u = self.user\n    n = @name\n    k = 1\n    t.size + u.size + n.size + k\n  end\n  def self.b\n    c = config\n    c\n  end\n  def c = 1\nend\n";
        let found: Vec<(String, usize, Vec<String>)> =
            def_local_aliases(code.as_bytes(), "box.rb").unwrap();
        let expected = vec![
            ("a".to_string(), 2, vec!["t".to_string(), "u".to_string()]),
            ("b".to_string(), 9, vec!["c".to_string()]),
            ("c".to_string(), 13, vec![]),
        ];
        assert_eq!(found, expected);
    }

    #[test]
    fn def_local_aliases_refuse_a_source_that_does_not_parse() {
        assert!(def_local_aliases(b"def a(", "broken.rb").is_err());
    }
}
