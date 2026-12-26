//! A Steepfile read as data: the calls of `Project::DSL` with literal
//! arguments. It is not run, so one that decides what it declares (an `if`
//! around a `check`, a computed path) is an error rather than a project read
//! in part.

use std::collections::BTreeMap;

use steep_syntax::{Child, Tree};
use steep_types::collections::HashMap;

use super::pattern::Pattern;

/// `Diagnostic::Ruby`'s templates, which `scripts/diagnostic_templates.rb`
/// writes.
const TEMPLATES: &str = include_str!("diagnostic_templates.txt");
const DIAGNOSTICS: &str = "Steep::Diagnostic::Ruby";

/// By a diagnostic's name, the severity it is reported with, `None` where it
/// is not.
pub type Severities = BTreeMap<String, Option<String>>;

#[derive(Debug, Default)]
pub struct Steepfile {
    pub targets: Vec<Target>,
    /// What a target that configures no library reads.
    pub libraries: Libraries,
    /// The environment variables it sets.
    pub env: BTreeMap<String, Option<String>>,
}

#[derive(Debug)]
pub struct Target {
    pub name: String,
    pub sources: Pattern,
    pub signatures: Pattern,
    /// `None` where the target configures no library.
    pub libraries: Option<Libraries>,
    pub severities: Severities,
    pub unreferenced: bool,
    pub implicitly_returns_nil: bool,
    pub underscore_casts: bool,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Libraries {
    pub names: Vec<String>,
    pub core_root: Option<String>,
    pub stdlib_root: Option<String>,
    pub repositories: Vec<String>,
    pub collection: Collection,
}

/// Which `rbs_collection.yaml` a target reads.
#[derive(Clone, Debug, Default, PartialEq)]
pub enum Collection {
    /// The one in the project's directory, where there is one.
    #[default]
    Default,
    At(String),
    Disabled,
}

const LIBRARY_CALLS: &[&str] = &[
    "stdlib_path",
    "repo_path",
    "collection_config",
    "disable_collection",
    "library",
];
const TARGET_CALLS: &[&str] = &[
    "check",
    "ignore",
    "signature",
    "ignore_signature",
    "unreferenced!",
    "implicitly_returns_nil!",
    "underscore_casts!",
    "configure_code_diagnostics",
    "group",
];
const REQUIRES: &[&str] = &["require", "require_relative"];

/// What `target :'.' do check '.'; signature '.' end` declares, which Steep
/// reads where there is no Steepfile.
pub fn missing() -> Steepfile {
    read(b"target(:'.') { check '.'; signature '.' }", "Steepfile").expect("the default Steepfile")
}

/// The Steepfile `source` holds, or, as `<path>:<line>: <problem>`, what it
/// holds that is not read as data.
pub fn read(source: &[u8], path: &str) -> Result<Steepfile, String> {
    let mut reader = Reader {
        file: Steepfile::default(),
        names: HashMap::default(),
        source,
        path,
    };
    match steep_syntax::parse(source, path) {
        Ok(Some(tree)) => reader.top_level(&tree)?,
        Ok(None) => {}
        Err(message) => return Err(format!("{path}: {message}")),
    }
    Ok(reader.file)
}

#[derive(Clone, Debug, PartialEq)]
enum Value {
    Text(String),
    Symbol(String),
    Nil,
    Bool(bool),
    Array(Vec<Value>),
    Hash(Vec<(Value, Value)>),
    /// A constant, by its full name.
    Constant(String),
    Severities(Severities),
    /// What a name holds when it was not read.
    Unread,
}

struct Reader<'s> {
    file: Steepfile,
    /// The constants and local variables it assigns.
    names: HashMap<String, Value>,
    source: &'s [u8],
    path: &'s str,
}

/// The target a block configures.
#[derive(Default)]
struct Draft {
    sources: Vec<String>,
    ignored_sources: Vec<String>,
    signatures: Vec<String>,
    ignored_signatures: Vec<String>,
    libraries: Option<Libraries>,
    severities: Severities,
    unreferenced: bool,
    implicitly_returns_nil: bool,
    underscore_casts: bool,
}

type Read<T> = Result<T, String>;

impl Reader<'_> {
    fn top_level(&mut self, tree: &Tree) -> Read<()> {
        for statement in statements(tree) {
            if self.binding(statement)? {
                continue;
            }
            let (call, block) = split_block(statement);
            match own_call(call) {
                Some("target") => self.target(call, block)?,
                Some(name) if LIBRARY_CALLS.contains(&name) && block.is_none() => {
                    let arguments = self.arguments(call)?;
                    let mut libraries = std::mem::take(&mut self.file.libraries);
                    self.library_call(&mut libraries, name, arguments, call)?;
                    self.file.libraries = libraries;
                }
                _ => self.skip(statement)?,
            }
        }
        Ok(())
    }

    fn target(&mut self, call: &Tree, block: Option<&Tree>) -> Read<()> {
        let name = match &self.arguments(call)?[..] {
            [Value::Text(name) | Value::Symbol(name)] => name.clone(),
            _ => return self.refuse(call, "a target takes its name"),
        };
        let mut draft = Draft {
            severities: template("default").expect("the default template"),
            ..Draft::default()
        };
        for statement in block.into_iter().flat_map(statements) {
            if self.binding(statement)? {
                continue;
            }
            let (call, block) = split_block(statement);
            match own_call(call) {
                Some("configure_code_diagnostics") => {
                    self.configure(&mut draft.severities, call, block, statement)?;
                }
                Some("stdlib_path") => {
                    return self.refuse(call, "stdlib_path is read at the top level only");
                }
                Some(name) if block.is_none() && LIBRARY_CALLS.contains(&name) => {
                    let arguments = self.arguments(call)?;
                    let libraries = draft.libraries.get_or_insert_default();
                    self.library_call(libraries, name, arguments, call)?;
                }
                Some(name) if block.is_none() && TARGET_CALLS.contains(&name) => {
                    self.target_call(&mut draft, name, call)?;
                }
                _ => self.skip(statement)?,
            }
        }
        self.file.targets.push(Target {
            name,
            sources: Pattern::new(draft.sources, draft.ignored_sources, ".rb"),
            signatures: Pattern::new(draft.signatures, draft.ignored_signatures, ".rbs"),
            libraries: draft.libraries,
            severities: draft.severities,
            unreferenced: draft.unreferenced,
            implicitly_returns_nil: draft.implicitly_returns_nil,
            underscore_casts: draft.underscore_casts,
        });
        Ok(())
    }

    fn target_call(&self, draft: &mut Draft, name: &str, call: &Tree) -> Read<()> {
        let arguments = self.arguments(call)?;
        if let Some(Value::Hash(_)) = arguments.last() {
            return self.refuse(call, "inline sources are not supported yet");
        }
        let paths = match name {
            "check" => &mut draft.sources,
            "ignore" => &mut draft.ignored_sources,
            "signature" => &mut draft.signatures,
            "ignore_signature" => &mut draft.ignored_signatures,
            "group" => return self.refuse(call, "groups are not supported yet"),
            _ => {
                let value = match arguments[..] {
                    [] => true,
                    [Value::Bool(value)] => value,
                    _ => return self.refuse(call, "expected true or false"),
                };
                match name {
                    "unreferenced!" => draft.unreferenced = value,
                    "implicitly_returns_nil!" => draft.implicitly_returns_nil = value,
                    _ => draft.underscore_casts = value,
                }
                return Ok(());
            }
        };
        paths.extend(self.texts(arguments, call)?);
        Ok(())
    }

    fn library_call(
        &self,
        libraries: &mut Libraries,
        name: &str,
        arguments: Vec<Value>,
        call: &Tree,
    ) -> Read<()> {
        match name {
            "library" => libraries.names.extend(self.texts(arguments, call)?),
            "repo_path" => libraries.repositories.extend(self.texts(arguments, call)?),
            "disable_collection" if arguments.is_empty() => {
                libraries.collection = Collection::Disabled;
            }
            "collection_config" => match &arguments[..] {
                [Value::Text(path)] => libraries.collection = Collection::At(path.clone()),
                _ => return self.refuse(call, "expected a path"),
            },
            "stdlib_path" => {
                let Some(Value::Hash(pairs)) = arguments.first() else {
                    return self.refuse(call, "expected core_root: and stdlib_root:");
                };
                for (key, path) in pairs {
                    match (key, path) {
                        (Value::Symbol(key), Value::Text(path)) if key == "core_root" => {
                            libraries.core_root = Some(path.clone());
                        }
                        (Value::Symbol(key), Value::Text(path)) if key == "stdlib_root" => {
                            libraries.stdlib_root = Some(path.clone());
                        }
                        _ => return self.refuse(call, "expected core_root: and stdlib_root:"),
                    }
                }
            }
            _ => return self.refuse(call, "unexpected arguments"),
        }
        Ok(())
    }

    /// `configure_code_diagnostics(<hash>) do |hash| … end`.
    fn configure(
        &self,
        severities: &mut Severities,
        call: &Tree,
        block: Option<&Tree>,
        statement: &Tree,
    ) -> Read<()> {
        match self.arguments(call)?.pop() {
            None | Some(Value::Nil) => {}
            Some(given) => self.merge(severities, given, call)?,
        }
        let Some(block) = block else {
            return Ok(());
        };
        let parameter = statement
            .node(1)
            .and_then(|args| args.node(0))
            .and_then(|argument| name_of(argument.children.first()));
        for statement in statements(block) {
            let receiver = statement
                .node(0)
                .filter(|node| node.kind == "lvar")
                .and_then(|node| name_of(node.children.first()));
            if receiver.is_none() || receiver != parameter {
                return self.refuse(statement, "expected the block to set severities only");
            }
            let method = name_of(statement.children.get(1)).unwrap_or_default();
            let mut arguments = self.arguments(statement)?;
            match (method, arguments.len()) {
                ("[]=", 2) => {
                    let severity = arguments.pop().expect("a severity");
                    let diagnostic = arguments.pop().expect("a diagnostic");
                    let pair = Value::Hash(vec![(diagnostic, severity)]);
                    self.merge(severities, pair, statement)?;
                }
                ("merge!" | "update", 1) => {
                    let given = arguments.pop().expect("a hash");
                    self.merge(severities, given, statement)?;
                }
                _ => {
                    return self.refuse(statement, "expected the block to set severities only");
                }
            }
        }
        Ok(())
    }

    fn merge(&self, severities: &mut Severities, given: Value, at: &Tree) -> Read<()> {
        let pairs = match given {
            Value::Severities(given) => {
                severities.extend(given);
                return Ok(());
            }
            Value::Hash(pairs) => pairs,
            _ => return self.refuse(at, "expected a template or a hash of severities"),
        };
        for (diagnostic, severity) in pairs {
            let known = match &diagnostic {
                Value::Constant(name) => name
                    .strip_prefix(DIAGNOSTICS)
                    .and_then(|name| name.strip_prefix("::"))
                    .filter(|name| severities.contains_key(*name)),
                _ => None,
            };
            let Some(known) = known else {
                return self.refuse(at, "expected a diagnostic of Steep::Diagnostic::Ruby");
            };
            let severity = match severity {
                Value::Nil => None,
                Value::Symbol(severity)
                    if ["error", "warning", "information", "hint"].contains(&&*severity) =>
                {
                    Some(severity)
                }
                _ => {
                    return self.refuse(at, "expected :error, :warning, :information, :hint or nil")
                }
            };
            severities.insert(known.to_string(), severity);
        }
        Ok(())
    }

    /// Whether `statement` names a value, a constant's, a local variable's or
    /// an environment variable's, which it then holds.
    fn binding(&mut self, statement: &Tree) -> Read<bool> {
        match statement.kind {
            "casgn" | "lvasgn" => {
                let (name, value) = match statement.kind {
                    "casgn" => (statement.children.get(1), statement.node(2)),
                    _ => (statement.children.first(), statement.node(1)),
                };
                let scoped = statement.kind == "casgn" && statement.node(0).is_some();
                let (Some(name), Some(value), false) = (name_of(name), value, scoped) else {
                    return Ok(false);
                };
                let name = name.to_string();
                if let Some(declaration) = declaration(value) {
                    return self.refuse(declaration, "a declaration inside an assignment");
                }
                let value = self.value(value).unwrap_or(Value::Unread);
                self.names.insert(name, value);
                Ok(true)
            }
            "or_asgn" => {
                let Some(name) = statement
                    .node(0)
                    .and_then(|index| self.env_name(index, "[]"))
                else {
                    return Ok(false);
                };
                if self.env(&name).is_none() {
                    let value = statement.node(1).expect("a value");
                    self.set_env(name, value)?;
                }
                Ok(true)
            }
            _ => {
                let Some(name) = self.env_name(statement, "[]=") else {
                    return Ok(false);
                };
                let value = statement.node(3).expect("a value");
                self.set_env(name, value)?;
                Ok(true)
            }
        }
    }

    fn set_env(&mut self, name: String, value: &Tree) -> Read<()> {
        let value = match self.value(value)? {
            Value::Text(text) => Some(text),
            Value::Nil => None,
            _ => return self.refuse(value, "expected a string or nil"),
        };
        self.file.env.insert(name, value);
        Ok(())
    }

    fn env(&self, name: &str) -> Option<String> {
        match self.file.env.get(name) {
            Some(value) => value.clone(),
            None => std::env::var(name).ok(),
        }
    }

    /// The variable `node` reads (`[]`) or writes (`[]=`) in `ENV`.
    fn env_name(&self, node: &Tree, method: &str) -> Option<String> {
        let reads = node.kind == "send"
            && node.node(0).is_some_and(is_env)
            && name_of(node.children.get(1)) == Some(method);
        match self.value(node.node(2).filter(|_| reads)?).ok()? {
            Value::Text(name) => Some(name),
            _ => None,
        }
    }

    /// Passes over a statement that declares nothing. A name it may change is
    /// not read afterwards.
    fn skip(&mut self, statement: &Tree) -> Read<()> {
        if let Some(declaration) = declaration(statement) {
            let problem = "only plain calls with literal arguments are read";
            return self.refuse(declaration, problem);
        }
        if let Some(name) = own_call(split_block(statement).0) {
            if !REQUIRES.contains(&name) {
                return self.refuse(statement, &format!("unknown call `{name}`"));
            }
        }
        let names = &mut self.names;
        each_node(statement, &mut |node| {
            let index = usize::from(matches!(node.kind, "const" | "casgn"));
            if !matches!(node.kind, "const" | "casgn" | "lvar" | "lvasgn") {
                return;
            }
            let held = name_of(node.children.get(index)).and_then(|name| names.get_mut(name));
            if let Some(value) = held {
                if node.kind.ends_with("asgn") || !matches!(value, Value::Constant(_)) {
                    *value = Value::Unread;
                }
            }
        });
        Ok(())
    }

    fn arguments(&self, call: &Tree) -> Read<Vec<Value>> {
        self.values(call.children.iter().skip(2))
    }

    fn values<'t>(&self, children: impl Iterator<Item = &'t Child>) -> Read<Vec<Value>> {
        let mut values = Vec::new();
        for child in children {
            let Child::Node(node) = child else { continue };
            if node.kind == "splat" {
                match node.node(0).map(|array| self.value(array)).transpose()? {
                    Some(Value::Array(items)) => values.extend(items),
                    _ => return self.refuse(node, "expected an array"),
                }
            } else {
                values.push(self.value(node)?);
            }
        }
        Ok(values)
    }

    fn value(&self, node: &Tree) -> Read<Value> {
        Ok(match node.kind {
            "str" => Value::Text(text_of(node.children.first()).unwrap_or_default()),
            "sym" => Value::Symbol(name_of(node.children.first()).unwrap_or_default().into()),
            "nil" => Value::Nil,
            "true" => Value::Bool(true),
            "false" => Value::Bool(false),
            "array" => Value::Array(self.values(node.children.iter())?),
            "dstr" => {
                let mut text = String::new();
                for part in self.values(node.children.iter())? {
                    match part {
                        Value::Text(part) | Value::Symbol(part) => text.push_str(&part),
                        _ => return self.refuse(node, "expected a string"),
                    }
                }
                Value::Text(text)
            }
            "begin" if node.children.len() == 1 => {
                self.value(node.node(0).expect("a parenthesized value"))?
            }
            "hash" | "kwargs" => {
                let mut pairs = Vec::new();
                for pair in &node.children {
                    match pair {
                        Child::Node(pair) if pair.kind == "pair" => {
                            let mut pair = self.values(pair.children.iter())?.into_iter();
                            let key = pair.next().expect("a key");
                            pairs.push((key, pair.next().expect("a value")));
                        }
                        _ => return self.refuse(node, "expected literal pairs"),
                    }
                }
                Value::Hash(pairs)
            }
            "const" | "lvar" => {
                let name = match node.kind {
                    "lvar" => name_of(node.children.first())
                        .unwrap_or_default()
                        .to_string(),
                    _ => constant_name(node).unwrap_or_default(),
                };
                let (first, rest) = name.split_once("::").unwrap_or((&name, ""));
                match self.names.get(first) {
                    Some(Value::Unread) => {
                        return self.refuse(node, &format!("`{first}` is not a literal"));
                    }
                    Some(Value::Constant(aliased)) if !rest.is_empty() => {
                        Value::Constant(format!("{aliased}::{rest}"))
                    }
                    Some(value) if rest.is_empty() => value.clone(),
                    _ => Value::Constant(name),
                }
            }
            "send" if node.children.len() == 2 && node.node(0).is_some() => {
                let receiver = self.value(node.node(0).expect("a receiver"))?;
                let method = name_of(node.children.get(1)).unwrap_or_default();
                match (receiver, method) {
                    (value, "freeze") => value,
                    (Value::Text(text) | Value::Symbol(text), "to_s") => Value::Text(text),
                    (Value::Text(text) | Value::Symbol(text), "to_sym") => Value::Symbol(text),
                    (Value::Constant(name), method) if name == DIAGNOSTICS => {
                        match template(method) {
                            Some(severities) => Value::Severities(severities),
                            None => return self.refuse(node, "unknown template"),
                        }
                    }
                    _ => return self.refuse(node, "not a literal"),
                }
            }
            _ => return self.refuse(node, "not a literal"),
        })
    }

    fn texts(&self, values: Vec<Value>, at: &Tree) -> Read<Vec<String>> {
        values
            .into_iter()
            .map(|value| match value {
                Value::Text(text) => Ok(text),
                _ => self.refuse(at, "expected strings"),
            })
            .collect()
    }

    fn refuse<T>(&self, node: &Tree, problem: &str) -> Read<T> {
        let range = node.loc.as_ref().and_then(|map| map.expression);
        let (begin, end) = range.map_or((0, 0), |r| (r.begin as usize, r.end as usize));
        let line = 1 + self.source[..begin].iter().filter(|&&b| b == b'\n').count();
        let code = String::from_utf8_lossy(&self.source[begin..end]);
        let code = code.lines().next().unwrap_or_default();
        Err(format!("{}:{line}: {problem}: `{code}`", self.path))
    }
}

/// What a template of `Diagnostic::Ruby` reports.
fn template(name: &str) -> Option<Severities> {
    let mut lines = TEMPLATES.lines();
    let index = lines.next()?.split(' ').position(|n| n == name)?;
    let severities = lines.map(|line| {
        let mut fields = line.split(' ');
        let diagnostic = fields.next().expect("a diagnostic");
        let severity = fields.nth(index).expect("a severity");
        let severity = (severity != "-").then(|| severity.to_string());
        (diagnostic.to_string(), severity)
    });
    Some(severities.collect())
}

fn statements(body: &Tree) -> impl Iterator<Item = &Tree> {
    let sequence = body.kind == "begin";
    let inner = body.children.iter().filter_map(|child| match child {
        Child::Node(node) => Some(node),
        _ => None,
    });
    inner
        .filter(move |_| sequence)
        .chain(std::iter::once(body).filter(move |_| !sequence))
}

/// A call and the body of the block it takes.
fn split_block(node: &Tree) -> (&Tree, Option<&Tree>) {
    match node.node(0) {
        Some(call) if node.kind == "block" => (call, node.node(2)),
        _ => (node, None),
    }
}

/// The method `node` calls on `self`.
fn own_call(node: &Tree) -> Option<&str> {
    (node.kind == "send" && node.node(0).is_none())
        .then(|| name_of(node.children.get(1)))
        .flatten()
}

/// A call of the DSL, or a write to `ENV`, anywhere in `node`.
fn declaration(node: &Tree) -> Option<&Tree> {
    let declares = own_call(node).is_some_and(|name| {
        name == "target" || LIBRARY_CALLS.contains(&name) || TARGET_CALLS.contains(&name)
    });
    let writes_env = node.kind == "send"
        && node.node(0).is_some_and(is_env)
        && !matches!(name_of(node.children.get(1)), Some("[]" | "fetch" | "key?"));
    if declares || writes_env {
        return Some(node);
    }
    node.children.iter().find_map(|child| match child {
        Child::Node(child) => declaration(child),
        _ => None,
    })
}

fn is_env(node: &Tree) -> bool {
    node.kind == "const" && constant_name(node).as_deref() == Some("ENV")
}

fn each_node(node: &Tree, visit: &mut dyn FnMut(&Tree)) {
    visit(node);
    for child in &node.children {
        if let Child::Node(child) = child {
            each_node(child, visit);
        }
    }
}

fn constant_name(node: &Tree) -> Option<String> {
    let name = name_of(node.children.get(1))?;
    match node.node(0) {
        None => Some(name.to_string()),
        Some(scope) if scope.kind == "cbase" => Some(name.to_string()),
        Some(scope) if scope.kind == "const" => Some(format!("{}::{name}", constant_name(scope)?)),
        Some(_) => None,
    }
}

fn name_of(child: Option<&Child>) -> Option<&str> {
    match child {
        Some(Child::Sym(name)) => std::str::from_utf8(name).ok(),
        _ => None,
    }
}

fn text_of(child: Option<&Child>) -> Option<String> {
    match child {
        Some(Child::Str(text)) => String::from_utf8(text.clone()).ok(),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn target(body: &str) -> Target {
        let source = format!("D = Steep::Diagnostic\ntarget :app do\n{body}\nend\n");
        let mut file = read(source.as_bytes(), "Steepfile").expect("a Steepfile");
        file.targets.remove(0)
    }

    fn problem(source: &str) -> String {
        read(source.as_bytes(), "Steepfile").expect_err("a problem")
    }

    #[test]
    fn reads_a_target() {
        let target = target(
            "check 'app', \"lib\"\nignore 'app/x'\nsignature 'sig'\nlibrary 'set', 'json:1.0'\nunreferenced!\nunderscore_casts!(false)",
        );
        assert_eq!(target.name, "app");
        assert_eq!(target.sources.patterns, ["app", "lib"]);
        assert!(!target.sources.matches("app/x/a.rb"));
        let libraries = target.libraries.expect("its libraries");
        assert_eq!(libraries.names, ["set", "json:1.0"]);
        assert_eq!(libraries.collection, Collection::Default);
        assert!(target.unreferenced);
        assert!(!target.underscore_casts);
        assert_eq!(target.severities["FallbackAny"].as_deref(), Some("hint"));
    }

    #[test]
    fn reads_what_names_hold() {
        let source = "require 'x'\nRubyVM::YJIT.enable if defined?(RubyVM::YJIT)\nROOT = 'app'\nPATHS = %w[a b].freeze\ndir = \"#{ROOT}/models\"\ntarget('t') { check dir, *PATHS }";
        let file = read(source.as_bytes(), "Steepfile").expect("a Steepfile");
        assert_eq!(file.targets[0].sources.patterns, ["app/models", "a", "b"]);
    }

    #[test]
    fn reads_severities() {
        let target = target(
            "configure_code_diagnostics(D::Ruby.strict) do |hash|\nhash[D::Ruby::NoMethod] = :hint\nend\nconfigure_code_diagnostics(D::Ruby::FallbackAny => nil)",
        );
        assert_eq!(target.severities["NoMethod"].as_deref(), Some("hint"));
        assert_eq!(target.severities["FallbackAny"], None);
        assert_eq!(
            target.severities["ReturnTypeMismatch"].as_deref(),
            Some("error")
        );
    }

    #[test]
    fn reads_the_environment_it_sets() {
        let source =
            "ENV['STEEP_TEST_A'] = '1'\nENV['STEEP_TEST_A'] ||= '2'\nENV['STEEP_TEST_B'] ||= '3'";
        let file = read(source.as_bytes(), "Steepfile").expect("a Steepfile");
        assert_eq!(file.env["STEEP_TEST_A"].as_deref(), Some("1"));
        assert_eq!(file.env["STEEP_TEST_B"].as_deref(), Some("3"));
    }

    #[test]
    fn refuses_what_only_running_it_would_tell() {
        for (source, line) in [
            ("target :a do\n  check 'a' if ENV['CI']\nend", 2),
            ("%w[a b].each do |n|\n  target n.to_sym\nend", 2),
            ("target :a do\n  check Dir['*']\nend", 2),
            ("dirs = Dir['*']\ntarget(:a) { check(*dirs) }", 2),
            ("dirs = %w[a]\ndirs << 'b'\ntarget(:a) { check(*dirs) }", 3),
            ("dir = 'a'\ndir = 'b' if ENV['CI']\ntarget(:a) { check dir }", 3),
            ("target :a do\n  chek 'a'\nend", 2),
            ("target :a do\n  check 'a', inline: true\nend", 2),
            ("target :a do\n  group(:b) { check 'a' }\nend", 2),
            ("target :a do\n  configure_code_diagnostics { |h| h.clear }\nend", 2),
            ("target :a do\n  configure_code_diagnostics(Steep::Diagnostic::Ruby::Nope => nil)\nend", 2),
            ("ENV['A'] = '1' if ENV['B']", 1),
        ] {
            let problem = problem(source);
            assert!(
                problem.starts_with(&format!("Steepfile:{line}: ")),
                "{source}: {problem}"
            );
        }
    }

    #[test]
    fn a_missing_steepfile_checks_the_directory() {
        let target = missing().targets.remove(0);
        assert_eq!(target.name, ".");
        assert!(target.sources.matches("a/b.rb"));
        assert!(target.signatures.matches("a/b.rbs"));
    }
}
