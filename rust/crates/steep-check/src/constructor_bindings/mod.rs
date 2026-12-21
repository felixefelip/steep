//! `TypeInference::ConstructorBindingAnalyzer` and what it records about
//! each class and method of the project, as `ConstructorBindingRegistry`
//! reads a source: parsed by the default builder (`steep_syntax::legacy`).

pub mod analyzer;
pub mod canon;
pub mod helpers;
pub mod registry;
pub mod uses;

use std::collections::{BTreeMap, BTreeSet};

use canon::{record, Canon, Sym};
use steep_syntax::Tree;

/// The text of the source a scan reads: its path as `File.expand_path`
/// writes it, and where each line starts.
pub struct SourceText<'s> {
    pub path: String,
    pub bytes: &'s [u8],
    line_starts: Vec<usize>,
}

/// `File.expand_path`: absolute, with `.` and `..` resolved by name.
pub fn expand_path(path: &str) -> String {
    let base = if path.starts_with('/') {
        std::path::PathBuf::new()
    } else {
        std::env::current_dir().unwrap_or_default()
    };
    let mut parts: Vec<String> = base
        .to_string_lossy()
        .split('/')
        .filter(|p| !p.is_empty())
        .map(str::to_string)
        .collect();
    for part in path.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            other => parts.push(other.to_string()),
        }
    }
    format!("/{}", parts.join("/"))
}

impl<'s> SourceText<'s> {
    pub fn new(path: &str, bytes: &'s [u8]) -> SourceText<'s> {
        let mut line_starts = vec![0];
        line_starts.extend(
            bytes
                .iter()
                .enumerate()
                .filter(|(_, b)| **b == b'\n')
                .map(|(i, _)| i + 1),
        );
        SourceText {
            path: expand_path(path),
            bytes,
            line_starts,
        }
    }

    /// The line, from 1, and the column in characters of a byte offset.
    pub fn line_column(&self, offset: usize) -> (usize, usize) {
        let line = self.line_starts.partition_point(|start| *start <= offset);
        let start = self.line_starts[line - 1];
        let column = String::from_utf8_lossy(&self.bytes[start..offset.min(self.bytes.len())])
            .chars()
            .count();
        (line, column)
    }

    pub fn slice(&self, range: steep_syntax::builder::Range) -> String {
        let (begin, end) = (range.begin as usize, range.end as usize);
        String::from_utf8_lossy(&self.bytes[begin.min(self.bytes.len())..end.min(self.bytes.len())])
            .into_owned()
    }

    /// A node's expression as written.
    pub fn text_of(&self, node: &Tree) -> String {
        node.loc
            .as_ref()
            .and_then(|map| map.expression)
            .map(|range| self.slice(range))
            .unwrap_or_default()
    }

    /// `ClassMemoAnalyzer.site`: where a call is, by its method name.
    pub fn site(&self, node: &Tree) -> Option<String> {
        let selector = node.loc.as_ref()?.get("selector")?;
        let (line, column) = self.line_column(selector.begin as usize);
        Some(format!("{}:{line}:{column}", self.path))
    }

    /// `Specializations::Evals::Folds.site`: an eval by its text and its
    /// heredocs', whitespace collapsed.
    pub fn eval_site(&self, node: &Tree) -> String {
        let mut texts = vec![self.text_of(node)];
        self.heredoc_bodies(node, &mut texts);
        let joined = texts.join(" ");
        format!(
            "{}:{}",
            self.path,
            joined.split_whitespace().collect::<Vec<_>>().join(" ")
        )
    }

    fn heredoc_bodies(&self, node: &Tree, out: &mut Vec<String>) {
        if let Some(map) = node.loc.as_ref().filter(|map| map.class == "Heredoc") {
            if let Some(body) = map.get("heredoc_body") {
                out.push(self.slice(body));
            }
        }
        for child in helpers::kids(node) {
            self.heredoc_bodies(child, out);
        }
    }

    /// A node, by its type and where its expression starts.
    pub fn node_at(&self, node: &Tree) -> NodeAt {
        let begin = node
            .loc
            .as_ref()
            .and_then(|map| map.expression)
            .map_or(0, |range| range.begin as usize);
        let (line, column) = self.line_column(begin);
        NodeAt {
            kind: node.kind,
            line,
            column,
        }
    }
}

/// A node a fact keeps, by its type and where its expression starts.
#[derive(Clone, Debug, PartialEq)]
pub struct NodeAt {
    pub kind: &'static str,
    pub line: usize,
    pub column: usize,
}

impl Canon for NodeAt {
    fn canon(&self) -> String {
        format!("@{}:{}:{}", self.kind, self.line, self.column)
    }
}

/// `Specializations::Collector.default_type`: the type a parameter's
/// literal default gives it.
#[derive(Clone, Debug, PartialEq)]
pub enum DefaultType {
    /// A `Literal`, by its atom (`b:true`, `y:name`, `s:text`, `i:1`).
    Literal(String),
    Nil,
    Tuple(Vec<DefaultType>),
}

impl DefaultType {
    /// `SteepCanon.type`.
    fn steep_text(&self) -> String {
        match self {
            DefaultType::Literal(atom) => format!("(Literal {atom})"),
            DefaultType::Nil => "(Nil )".to_string(),
            DefaultType::Tuple(types) => {
                let mut out = "(Tuple ".to_string();
                for ty in types {
                    out.push(' ');
                    out.push_str(&ty.steep_text());
                }
                out.push(')');
                out
            }
        }
    }
}

impl Canon for DefaultType {
    fn canon(&self) -> String {
        format!("T{}", canon::escape(&self.steep_text()))
    }
}

/// `[name, singleton]`: a method, and whether it is the class's own.
pub type MethodOf = (Sym, bool);

/// `ClassMemoAnalyzer::Use`.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Use {
    pub kind: Option<Sym>,
    pub called: Option<Sym>,
    pub element_calls: BTreeSet<Sym>,
    pub within: Option<Sym>,
    pub forwarded_by: Option<Sym>,
    pub at: Option<String>,
    pub direct: Option<bool>,
    pub key: Option<Sym>,
    pub value: Option<Vec<Use>>,
    pub enclosing: Option<Sym>,
    pub singleton: Option<bool>,
    pub owner: Option<String>,
    pub in_class_body: Option<bool>,
    pub on_self: Option<bool>,
    pub handed_to: Option<(Sym, usize)>,
    /// Shared, as Ruby shares the array: a parameter's uses are handed on
    /// to every call that passes it, and copies grow with each level.
    pub handed: Option<std::rc::Rc<Vec<Use>>>,
    pub self_at: Option<String>,
    pub on_ivar: Option<Sym>,
    pub blocks: Option<(MethodOf, Vec<(String, Sym)>)>,
    pub key_local: Option<Sym>,
    pub key_param: Option<usize>,
    pub on_param: Option<usize>,
    pub hands_self: Option<bool>,
}

impl Use {
    pub fn new(kind: &str, called: Option<Sym>) -> Use {
        Use {
            kind: Some(Sym::new(kind)),
            called,
            ..Use::default()
        }
    }

    /// `ESCAPE`.
    pub fn escape() -> Use {
        Use::new("escape", None)
    }

    pub fn is(&self, kind: &str) -> bool {
        self.kind.as_ref().is_some_and(|k| k.as_str() == kind)
    }
}

impl Canon for registry::StoringClosure {
    fn canon(&self) -> String {
        record(
            "StoringClosure",
            &[
                ("methods", self.methods.canon()),
                ("constructs", self.constructs.canon()),
                ("owners", self.owners.canon()),
            ],
        )
    }
}

impl Canon for Use {
    fn canon(&self) -> String {
        record(
            "Use",
            &[
                ("kind", self.kind.canon()),
                ("called", self.called.canon()),
                ("element_calls", self.element_calls.canon()),
                ("within", self.within.canon()),
                ("forwarded_by", self.forwarded_by.canon()),
                ("at", self.at.canon()),
                ("direct", self.direct.canon()),
                ("key", self.key.canon()),
                ("value", self.value.canon()),
                ("enclosing", self.enclosing.canon()),
                ("singleton", self.singleton.canon()),
                ("owner", self.owner.canon()),
                ("in_class_body", self.in_class_body.canon()),
                ("on_self", self.on_self.canon()),
                ("handed_to", self.handed_to.canon()),
                ("handed", self.handed.canon()),
                ("self_at", self.self_at.canon()),
                ("on_ivar", self.on_ivar.canon()),
                ("blocks", self.blocks.canon()),
                ("key_local", self.key_local.canon()),
                ("key_param", self.key_param.canon()),
                ("on_param", self.on_param.canon()),
                ("hands_self", self.hands_self.canon()),
            ],
        )
    }
}

/// `super_args`: nil, `:opaque`, or a call-site position for each argument.
#[derive(Clone, Debug, PartialEq)]
pub enum SuperArgs {
    Opaque,
    Positions(Vec<Option<usize>>),
}

impl Canon for SuperArgs {
    fn canon(&self) -> String {
        match self {
            SuperArgs::Opaque => ":opaque".to_string(),
            SuperArgs::Positions(positions) => positions.canon(),
        }
    }
}

/// `hands_back_element`'s `builds`: `true`, `false` or `:self`.
#[derive(Clone, Debug, PartialEq)]
pub enum Builds {
    No,
    Yes,
    BySelf,
}

impl Canon for Builds {
    fn canon(&self) -> String {
        match self {
            Builds::No => "false".to_string(),
            Builds::Yes => "true".to_string(),
            Builds::BySelf => ":self".to_string(),
        }
    }
}

/// `memo`: `[ivar, class names, wrappers, by_self, allocated, fallbacks]`.
#[derive(Clone, Debug, PartialEq)]
pub struct Memo {
    pub ivar: Sym,
    pub names: Vec<String>,
    pub wrappers: Vec<Sym>,
    pub by_self: bool,
    pub allocated: bool,
    pub fallbacks: Vec<NodeAt>,
    /// The fallbacks themselves, which `MemoFallbacks.falsy?` types where
    /// the memo is called: the registry keeps no tree once built.
    pub fallback_nodes: Vec<Tree>,
}

impl Canon for Memo {
    fn canon(&self) -> String {
        format!(
            "[{} {} {} {} {} {}]",
            self.ivar.canon(),
            self.names.canon(),
            self.wrappers.canon(),
            self.by_self.canon(),
            self.allocated.canon(),
            self.fallbacks.canon()
        )
    }
}

/// `hands_back_element`: `[memo, index, builds, omitted]`.
#[derive(Clone, Debug, PartialEq)]
pub struct HandsBackElement {
    pub memo: Sym,
    pub index: usize,
    pub builds: Builds,
    pub omitted: Option<DefaultType>,
}

impl Canon for HandsBackElement {
    fn canon(&self) -> String {
        format!(
            "[{} {} {} {}]",
            self.memo.canon(),
            self.index.canon(),
            self.builds.canon(),
            self.omitted.canon()
        )
    }
}

/// `ConstructorBindingAnalyzer::Body`: one method, as far as the object it
/// runs on goes. A field `None` is one the body leaves `nil` (an
/// `attr_*`'s, which this does not read).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Body {
    pub bindings: BTreeMap<Sym, usize>,
    pub writes: BTreeSet<Sym>,
    pub ivars: Option<BTreeSet<Sym>>,
    pub super_args: Option<SuperArgs>,
    pub self_sends: BTreeSet<Sym>,
    pub exposes_self: bool,
    pub exposes_self_besides_return: bool,
    pub returns_self: bool,
    pub returned_sends: BTreeSet<Sym>,
    pub iterations: Option<Vec<(Sym, Sym)>>,
    pub ivar_uses: BTreeMap<Sym, Vec<Use>>,
    pub returns: Option<Sym>,
    pub memo: Option<Memo>,
    pub memoizes: Option<Sym>,
    pub memoized_hash: Option<Sym>,
    pub calls: bool,
    pub empties: BTreeSet<Sym>,
    pub literal_writes: Option<BTreeSet<Sym>>,
    pub rebuilds: BTreeSet<Sym>,
    pub handed: BTreeSet<Sym>,
    pub consts: BTreeSet<String>,
    pub hands_back: Option<BTreeSet<Sym>>,
    pub hands_back_element: Option<HandsBackElement>,
    pub stores_element: Option<(Sym, usize, usize)>,
    pub block_super: Option<(Sym, Sym)>,
    pub hands_back_elements: Option<(Option<Sym>, BTreeSet<Sym>)>,
    pub keyed_memo: Option<(NodeAt, NodeAt)>,
    /// The keyed memo's read and value themselves, which `KeyedMemo` matches
    /// and walks where the memo is called: the registry keeps no tree once
    /// built.
    pub keyed_memo_nodes: Option<std::rc::Rc<(Tree, Tree)>>,
    pub outside_state: bool,
    pub own_class_sends: BTreeSet<Sym>,
    pub cvars: BTreeSet<Sym>,
    pub cvar_writes: BTreeSet<Sym>,
    pub cvar_memos: BTreeSet<Sym>,
    pub const_reads: Vec<Vec<String>>,
    pub const_sends: Vec<(Vec<String>, Sym)>,
    pub other_sends: Option<BTreeSet<Sym>>,
    pub param_births: Option<BTreeMap<Sym, Sym>>,
    pub param_sends: Option<BTreeSet<Sym>>,
    pub hash_births: Option<BTreeSet<Sym>>,
    pub self_in_calls_only: Option<bool>,
    pub fresh_returns: Option<bool>,
}

impl Canon for Body {
    fn canon(&self) -> String {
        record(
            "Body",
            &[
                ("bindings", self.bindings.canon()),
                ("writes", self.writes.canon()),
                ("ivars", self.ivars.canon()),
                ("super_args", self.super_args.canon()),
                ("self_sends", self.self_sends.canon()),
                ("exposes_self", self.exposes_self.canon()),
                (
                    "exposes_self_besides_return",
                    self.exposes_self_besides_return.canon(),
                ),
                ("returns_self", self.returns_self.canon()),
                ("returned_sends", self.returned_sends.canon()),
                ("iterations", self.iterations.canon()),
                ("ivar_uses", self.ivar_uses.canon()),
                ("returns", self.returns.canon()),
                ("memo", self.memo.canon()),
                ("memoizes", self.memoizes.canon()),
                ("memoized_hash", self.memoized_hash.canon()),
                ("calls", self.calls.canon()),
                ("empties", self.empties.canon()),
                ("literal_writes", self.literal_writes.canon()),
                ("rebuilds", self.rebuilds.canon()),
                ("handed", self.handed.canon()),
                ("consts", self.consts.canon()),
                ("hands_back", self.hands_back.canon()),
                ("hands_back_element", self.hands_back_element.canon()),
                ("stores_element", self.stores_element.canon()),
                ("block_super", self.block_super.canon()),
                ("hands_back_elements", self.hands_back_elements.canon()),
                ("keyed_memo", self.keyed_memo.canon()),
                ("outside_state", self.outside_state.canon()),
                ("own_class_sends", self.own_class_sends.canon()),
                ("cvars", self.cvars.canon()),
                ("cvar_writes", self.cvar_writes.canon()),
                ("cvar_memos", self.cvar_memos.canon()),
                ("const_reads", self.const_reads.canon()),
                ("const_sends", self.const_sends.canon()),
                ("other_sends", self.other_sends.canon()),
                ("param_births", self.param_births.canon()),
                ("param_sends", self.param_sends.canon()),
                ("hash_births", self.hash_births.canon()),
                ("self_in_calls_only", self.self_in_calls_only.canon()),
                ("fresh_returns", self.fresh_returns.canon()),
            ],
        )
    }
}

/// Bodies by method name.
pub type Methods = indexmap::IndexMap<Sym, Vec<Option<Body>>>;

/// `ConstructorBindingAnalyzer::Scan`: what one source says of each class
/// or module it writes.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Scan {
    pub readers: BTreeMap<String, BTreeMap<Sym, usize>>,
    pub initializers: BTreeMap<String, Vec<Option<Body>>>,
    pub methods: BTreeMap<String, Methods>,
    pub singleton_methods: BTreeMap<String, Methods>,
    pub conditional_methods: BTreeMap<String, Methods>,
    pub aliases: BTreeMap<String, BTreeMap<Sym, Sym>>,
    pub class_bodies: BTreeMap<String, usize>,
    pub mixin_bodies: BTreeMap<String, Vec<Vec<String>>>,
    pub declared: BTreeSet<String>,
    pub born_hashes: BTreeMap<String, BTreeMap<Sym, Sym>>,
    pub born_objects: BTreeMap<String, BTreeMap<Sym, Sym>>,
    pub class_body_cvars: BTreeMap<String, BTreeSet<Sym>>,
    pub class_body_ivars: BTreeMap<String, BTreeMap<Sym, bool>>,
}

impl Canon for Scan {
    fn canon(&self) -> String {
        record(
            "Scan",
            &[
                ("readers", self.readers.canon()),
                ("initializers", self.initializers.canon()),
                ("methods", self.methods.canon()),
                ("singleton_methods", self.singleton_methods.canon()),
                ("conditional_methods", self.conditional_methods.canon()),
                ("aliases", self.aliases.canon()),
                ("class_bodies", self.class_bodies.canon()),
                ("mixin_bodies", self.mixin_bodies.canon()),
                ("declared", self.declared.canon()),
                ("born_hashes", self.born_hashes.canon()),
                ("born_objects", self.born_objects.canon()),
                ("class_body_cvars", self.class_body_cvars.canon()),
                ("class_body_ivars", self.class_body_ivars.canon()),
            ],
        )
    }
}
