//! `TypeInference::ConstructorBindingAnalyzer.scan`.

use std::collections::{BTreeMap, BTreeSet};
use steep_types::collections::{HashMap, HashSet};

use steep_syntax::{Child, Tree};

use super::helpers::{
    self, arguments, code, const_to_name, contains, def_parts, each_node, each_stmt, empties,
    fresh_object, kids, literal_text, sym_at, Code, OutsideReads,
};
use super::uses::{Analyzer as Uses, ElementNames, Mode};
use super::Sym;
use super::{Body, Memo, Scan, SourceText, SuperArgs};

/// `JOIN_BIRTHS`: `@x = …` and `@x ||= …` both setting one is the
/// assignment.
fn join_births(index: &mut BTreeMap<Sym, Sym>, ivar: Sym, how: Sym) {
    let joined = match index.get(&ivar) {
        Some(kept) if kept.as_str() == "ivasgn" || how.as_str() == "ivasgn" => Sym::new("ivasgn"),
        Some(_) => Sym::new("or_asgn"),
        None => how,
    };
    index.insert(ivar, joined);
}

pub struct Analyzer<'a> {
    folded_evals: &'a crate::evals_folds::Assumed,
    source: &'a SourceText<'a>,
    elements: &'a ElementNames,
    scan: Scan,
    lexical_nesting: Option<Vec<String>>,
}

/// `ConstructorBindingAnalyzer.scan` of a source's tree, as the default
/// builder writes it.
pub fn scan(
    node: Option<&Tree>,
    folded_evals: &crate::evals_folds::Assumed,
    source: &SourceText<'_>,
    elements: &ElementNames,
) -> Scan {
    let mut analyzer = Analyzer {
        folded_evals,
        source,
        elements,
        scan: Scan::default(),
        lexical_nesting: None,
    };
    if let Some(node) = node {
        analyzer.walk(node, &[]);
    }
    analyzer.scan
}

fn body_of(node: &Tree, index: usize) -> Option<&Tree> {
    node.node(index)
}

impl Analyzer<'_> {
    fn walk(&mut self, node: &Tree, nesting: &[String]) {
        match node.kind {
            "class" | "module" => {
                let const_node = node.node(0);
                let body = body_of(node, if node.kind == "class" { 2 } else { 1 });
                let name = const_to_name(const_node);
                let mut new_nesting = nesting.to_vec();
                if let Some(name) = &name {
                    new_nesting.push(name.clone());
                }
                let defined = defined_names(const_node, nesting);
                self.record_body(&defined, body, &new_nesting);
                if let (Some(body), Some(_)) = (body, &name) {
                    if node.kind == "class" {
                        self.register_class(body, &new_nesting);
                    }
                    self.register_initializers(body, &defined);
                    self.register_methods(body, &defined);
                    self.register_singleton_methods(body, &defined, &new_nesting);
                }
                if let Some(body) = body {
                    self.walk(body, &new_nesting);
                }
            }
            _ => {
                for child in kids(node) {
                    self.walk(child, nesting);
                }
            }
        }
    }

    fn register_class(&mut self, body: &Tree, nesting: &[String]) {
        let mut ivar_to_param: BTreeMap<Sym, usize> = BTreeMap::new();
        let mut reader_to_ivar: Vec<(Sym, Sym)> = Vec::new();
        for stmt in each_stmt(Some(body)) {
            if stmt.kind != "def" {
                continue;
            }
            let Some(name) = sym_at(stmt, 0) else {
                continue;
            };
            if name.as_str() == "initialize" {
                ivar_to_param.extend(ivar_param_bindings(stmt.node(1), stmt.node(2)));
            } else if let Some(ivar) = single_ivar_reader(stmt.node(2)) {
                reader_to_ivar.retain(|(reader, _)| *reader != name);
                reader_to_ivar.push((name, ivar));
            }
        }
        let entries: BTreeMap<Sym, usize> = reader_to_ivar
            .into_iter()
            .filter_map(|(reader, ivar)| ivar_to_param.get(&ivar).map(|index| (reader, *index)))
            .collect();
        if entries.is_empty() {
            return;
        }
        self.scan
            .readers
            .entry(nesting.join("::"))
            .or_default()
            .extend(entries);
    }

    fn register_initializers(&mut self, body: &Tree, names: &[String]) {
        let mut found = Vec::new();
        each_initialize(Some(body), &mut found);
        for (args, mbody) in found {
            let initializer = (names.len() == 1).then(|| self.method_body(args, mbody, None, None));
            for name in names {
                self.scan
                    .initializers
                    .entry(name.clone())
                    .or_default()
                    .push(initializer.clone());
            }
        }
    }

    fn register_methods(&mut self, body: &Tree, names: &[String]) {
        let mut found = Vec::new();
        self.each_method_definition(Some(body), true, &mut found);
        for (name, method_body, aliased) in found {
            let method_body = if names.len() == 1 { method_body } else { None };
            for class in names {
                let methods = self.scan.methods.entry(class.clone()).or_default();
                methods
                    .entry(name.clone())
                    .or_default()
                    .push(method_body.clone());
            }
            if let (Some(aliased), [only]) = (aliased, names) {
                self.scan
                    .aliases
                    .entry(only.clone())
                    .or_default()
                    .insert(name.clone(), aliased);
            }
        }
        let [only] = names else { return };
        for stmt in each_stmt(Some(body)) {
            if stmt.kind != "if" {
                continue;
            }
            for branch in stmt.children.iter().skip(1) {
                let Child::Node(branch) = branch else {
                    continue;
                };
                let mut found = Vec::new();
                self.each_method_definition(Some(branch), true, &mut found);
                for (name, method_body, aliased) in found {
                    let methods = self
                        .scan
                        .conditional_methods
                        .entry(only.clone())
                        .or_default();
                    methods.entry(name.clone()).or_default().push(method_body);
                    if let Some(aliased) = aliased {
                        self.scan
                            .aliases
                            .entry(only.clone())
                            .or_default()
                            .insert(name, aliased);
                    }
                }
            }
        }
    }

    fn register_singleton_methods(&mut self, body: &Tree, names: &[String], nesting: &[String]) {
        let mut found: Vec<(Sym, Option<&Tree>, Option<&Tree>)> = Vec::new();
        for stmt in each_stmt(Some(body)) {
            match stmt.kind {
                "defs" => {
                    if stmt.node(0).is_some_and(|r| r.kind == "self") {
                        if let Some(name) = sym_at(stmt, 1) {
                            found.push((name, stmt.node(2), stmt.node(3)));
                        }
                    }
                }
                "sclass" => {
                    if !stmt.node(0).is_some_and(|r| r.kind == "self") {
                        continue;
                    }
                    for inner in each_stmt(stmt.node(1)) {
                        if let Some(parts) = def_parts(inner, false) {
                            found.push(parts);
                        }
                    }
                }
                "block" => {
                    if let Some(parts) = def_parts(stmt, true) {
                        found.push(parts);
                    }
                }
                _ => {}
            }
        }
        for (name, args, mbody) in found {
            let method_body = (names.len() == 1)
                .then(|| self.method_body(args, mbody, Some(nesting), Some(names[0].as_str())));
            for class in names {
                let methods = self
                    .scan
                    .singleton_methods
                    .entry(class.clone())
                    .or_default();
                methods
                    .entry(name.clone())
                    .or_default()
                    .push(method_body.clone());
            }
        }
    }

    /// `each_method_definition`: `[name, body, aliased]`.
    fn each_method_definition(
        &mut self,
        node: Option<&Tree>,
        direct: bool,
        out: &mut Vec<(Sym, Option<Body>, Option<Sym>)>,
    ) {
        let Some(node) = node else { return };
        if node.kind == "block" {
            if let Some((defined, _, _)) = def_parts(node, false) {
                let body = direct.then(|| self.method_body(node.node(1), node.node(2), None, None));
                out.push((defined, body, None));
                return;
            }
        }
        match node.kind {
            "class" | "module" | "sclass" => {}
            "begin" => {
                for child in kids(node) {
                    self.each_method_definition(Some(child), direct, out);
                }
            }
            "def" => {
                let Some(name) = sym_at(node, 0) else { return };
                let body = direct.then(|| self.method_body(node.node(1), node.node(2), None, None));
                out.push((name, body, None));
                self.each_method_definition(node.node(2), false, out);
            }
            "alias" => {
                let (Some(new_name), Some(old_name)) = (node.node(0), node.node(1)) else {
                    return;
                };
                if new_name.kind == "sym" {
                    let aliased = (direct && old_name.kind == "sym")
                        .then(|| sym_at(old_name, 0))
                        .flatten();
                    if let Some(name) = sym_at(new_name, 0) {
                        out.push((name, None, aliased));
                    }
                }
            }
            "send" => {
                let receiver = node.node(0);
                let name = sym_at(node, 1).unwrap_or_default();
                if receiver.is_none()
                    && matches!(
                        name.as_str(),
                        "private" | "public" | "protected" | "module_function"
                    )
                {
                    for argument in arguments(node) {
                        self.each_method_definition(Some(argument), direct, out);
                    }
                } else {
                    if receiver.is_none() {
                        out.extend(macro_definitions(&name, &arguments(node), direct));
                    }
                    for child in kids(node) {
                        self.each_method_definition(Some(child), false, out);
                    }
                }
            }
            _ => {
                for child in kids(node) {
                    self.each_method_definition(Some(child), false, out);
                }
            }
        }
    }

    fn referenced_names(&self, const_node: &Tree, nesting: &[String]) -> Vec<String> {
        referenced_names(const_node, nesting)
    }

    fn method_body(
        &mut self,
        args: Option<&Tree>,
        body: Option<&Tree>,
        nesting: Option<&[String]>,
        defined_as: Option<&str>,
    ) -> Body {
        let nesting: Vec<String> = nesting
            .map(<[String]>::to_vec)
            .or_else(|| self.lexical_nesting.clone())
            .unwrap_or_default();
        let mut writes = BTreeSet::new();
        let mut ivars = BTreeSet::new();
        let mut self_sends = BTreeSet::new();
        let mut other_sends = BTreeSet::new();
        let mut consts = BTreeSet::new();
        let mut scopes: HashSet<*const Tree> = HashSet::default();
        let mut calls = false;
        if let Some(body) = body {
            each_node(body, &mut |node| {
                calls |= matches!(node.kind, "send" | "csend" | "yield");
                if node.kind == "ivasgn" {
                    writes.extend(sym_at(node, 0));
                }
                if node.kind == "ivar" {
                    ivars.extend(sym_at(node, 0));
                }
                if node.kind == "const" && !scopes.contains(&(node as *const Tree)) {
                    consts.extend(referenced_names(node, &nesting));
                }
                if node.kind == "const" {
                    if let Some(scope) = node.node(0) {
                        scopes.insert(scope as *const Tree);
                    }
                }
                if matches!(node.kind, "send" | "csend")
                    && !node.node(0).is_some_and(|r| r.kind == "const")
                {
                    let target = if node.node(0).is_none_or(|r| r.kind == "self") {
                        &mut self_sends
                    } else {
                        &mut other_sends
                    };
                    target.extend(sym_at(node, 1));
                }
            });
        }
        let names = |const_node: &Tree| referenced_names(const_node, &nesting);
        let outside = OutsideReads::of(body, &names);
        let (exposes_self_besides_return, returns_self, returned_sends) =
            helpers::self_returns(body);
        let mut exposures = Vec::new();
        helpers::self_exposures(body, None, &mut exposures);
        let mut ivar_uses = Uses::new(
            ivars.iter().cloned().collect(),
            self.folded_evals,
            Mode::Uses,
            self.source,
            self.elements,
        )
        .uses(body);
        helpers::place_keys(&mut ivar_uses, args, body);
        Body {
            empties: empties(body),
            literal_writes: Some(helpers::literal_writes(body, &writes)),
            rebuilds: rebuilds_of(body),
            param_births: Some(helpers::param_births(args, body)),
            param_sends: Some(helpers::param_sends(args, body)),
            hash_births: Some(helpers::hash_births(body)),
            handed: handed_ivars(body),
            bindings: ivar_param_bindings(args, body),
            super_args: super_args(args, body),
            self_sends,
            other_sends: Some(other_sends),
            exposes_self: !exposures.is_empty(),
            self_in_calls_only: Some(self_in_calls_only(body, None)),
            fresh_returns: Some(fresh_returns(body)),
            exposes_self_besides_return,
            returns_self,
            returned_sends,
            iterations: self_iterations(body),
            ivar_uses,
            returns: single_ivar_reader(body),
            hands_back: helpers::hands_back(body),
            hands_back_element: helpers::hands_back_element(args, body),
            stores_element: helpers::stored_element(args, body),
            block_super: helpers::block_super(body),
            hands_back_elements: helpers::hands_back_elements(body),
            keyed_memo: helpers::keyed_memo(args, body)
                .map(|(read, value)| (self.source.node_at(read), self.source.node_at(value))),
            keyed_memo_nodes: helpers::keyed_memo(args, body)
                .map(|(read, value)| std::rc::Rc::new((read.clone(), value.clone()))),
            outside_state: outside.outside_state,
            own_class_sends: outside.own_class_sends,
            cvars: outside.cvars,
            cvar_writes: outside.cvar_writes,
            cvar_memos: outside.cvar_memos,
            const_reads: outside.const_reads,
            const_sends: outside.const_sends,
            memo: defined_as.and_then(|defined_as| self.memo_of(body, &nesting, defined_as)),
            memoizes: memoized_ivar(body),
            memoized_hash: memoized_hash(body),
            calls,
            consts,
            writes,
            ivars: Some(ivars),
        }
    }

    fn record_body(&mut self, names: &[String], body: Option<&Tree>, nesting: &[String]) {
        self.lexical_nesting = Some(nesting.to_vec());
        self.scan.declared.extend(names.iter().cloned());
        let hashes = births(body, &|value| {
            value.kind == "hash" && value.children.is_empty()
        });
        record_births(&mut self.scan.born_hashes, names, hashes);
        let objects = births(body, &fresh_object);
        record_births(&mut self.scan.born_objects, names, objects);
        helpers::record_class_cvars(&mut self.scan.class_body_cvars, names, body);
        helpers::record_class_ivars(&mut self.scan.class_body_ivars, names, body);
        let mixed = |argument: &Tree, inner: &[String]| self.referenced_names(argument, inner);
        let Some(code) = code(body, nesting, &mixed) else {
            return;
        };
        for name in names {
            match &code {
                Code::Runs => *self.scan.class_bodies.entry(name.clone()).or_default() += 1,
                Code::Mixins(mixins) => self
                    .scan
                    .mixin_bodies
                    .entry(name.clone())
                    .or_default()
                    .push(mixins.clone()),
            }
        }
    }

    fn memo_of(&self, body: Option<&Tree>, nesting: &[String], defined_as: &str) -> Option<Memo> {
        let set = helpers::memo_assignment(body)?;
        let (target, mut value) = (set.node(0)?, set.node(1)?);
        let mut wrappers = Vec::new();
        while value.kind == "block" {
            let wrapper = value.node(0)?;
            if !(wrapper.kind == "send" && wrapper.node(0).is_some() && wrapper.children.len() == 2)
            {
                return None;
            }
            wrappers.insert(0, sym_at(wrapper, 1)?);
            value = wrapper.node(0)?;
        }
        let allocated = helpers::allocated(value);
        if !(allocated || fresh_object(value)) {
            return None;
        }
        let fallback_nodes: Vec<Tree> = helpers::fallbacks(body).into_iter().cloned().collect();
        let fallbacks = fallback_nodes
            .iter()
            .map(|node| self.source.node_at(node))
            .collect();
        let ivar = sym_at(target, 0)?;
        if helpers::built_by_self(value) {
            return Some(Memo {
                ivar,
                names: vec![defined_as.to_string()],
                wrappers,
                by_self: true,
                allocated,
                fallbacks,
                fallback_nodes,
            });
        }
        let klass = value.node(0);
        let name = const_to_name(klass)?;
        let names = if klass
            .and_then(|k| k.node(0))
            .is_some_and(|scope| scope.kind == "cbase")
        {
            vec![name]
        } else {
            lexical_candidates(nesting, &name)
        };
        Some(Memo {
            ivar,
            names,
            wrappers,
            by_self: false,
            allocated,
            fallbacks,
            fallback_nodes,
        })
    }
}

/// `nesting.size.downto(0).map { … }`: a relative name, innermost first.
fn lexical_candidates(nesting: &[String], name: &str) -> Vec<String> {
    (0..=nesting.len())
        .rev()
        .map(|depth| {
            let mut parts: Vec<&str> = nesting[..depth].iter().map(String::as_str).collect();
            parts.push(name);
            parts.join("::")
        })
        .collect()
}

/// `defined_names`.
fn defined_names(const_node: Option<&Tree>, nesting: &[String]) -> Vec<String> {
    let Some(name) = const_to_name(const_node) else {
        return Vec::new();
    };
    let scope = const_node.and_then(|c| c.node(0));
    if scope.is_some_and(|s| s.kind == "cbase") || nesting.is_empty() {
        return vec![name];
    }
    if scope.is_none() {
        let mut parts = nesting.to_vec();
        parts.push(name);
        return vec![parts.join("::")];
    }
    lexical_candidates(nesting, &name)
}

/// `referenced_names`.
fn referenced_names(const_node: &Tree, nesting: &[String]) -> Vec<String> {
    let Some(name) = const_to_name(Some(const_node)) else {
        return Vec::new();
    };
    if const_node.node(0).is_some_and(|s| s.kind == "cbase") {
        return vec![name];
    }
    lexical_candidates(nesting, &name)
}

fn record_births(
    index: &mut BTreeMap<String, BTreeMap<Sym, Sym>>,
    names: &[String],
    born: BTreeMap<Sym, Sym>,
) {
    if born.is_empty() {
        return;
    }
    for name in names {
        let entry = index.entry(name.clone()).or_default();
        for (ivar, how) in &born {
            join_births(entry, ivar.clone(), how.clone());
        }
    }
}

/// `births`.
fn births(body: Option<&Tree>, accepts: &dyn Fn(&Tree) -> bool) -> BTreeMap<Sym, Sym> {
    let mut born = BTreeMap::new();
    for stmt in each_stmt(body) {
        let (target, value) = if stmt.kind == "or_asgn" {
            (stmt.node(0), stmt.node(1))
        } else {
            (Some(stmt), stmt.node(1))
        };
        let (Some(target), Some(value)) = (target, value) else {
            continue;
        };
        if target.kind != "ivasgn" || !accepts(value) {
            continue;
        }
        if let Some(ivar) = sym_at(target, 0) {
            join_births(&mut born, ivar, Sym::new(stmt.kind));
        }
    }
    born
}

fn each_initialize<'t>(
    node: Option<&'t Tree>,
    out: &mut Vec<(Option<&'t Tree>, Option<&'t Tree>)>,
) {
    let Some(node) = node else { return };
    match node.kind {
        "def" => {
            if sym_at(node, 0).is_some_and(|n| n.as_str() == "initialize") {
                out.push((node.node(1), node.node(2)));
            }
        }
        "class" | "module" | "sclass" | "defs" => {}
        _ => {
            for child in kids(node) {
                each_initialize(Some(child), out);
            }
        }
    }
}

fn attr_body(returns: Option<Sym>, bindings: BTreeMap<Sym, usize>, writes: BTreeSet<Sym>) -> Body {
    Body {
        bindings,
        writes,
        returns,
        ..Body::default()
    }
}

/// `macro_definitions`.
fn macro_definitions(
    name: &Sym,
    args: &[&Tree],
    direct: bool,
) -> Vec<(Sym, Option<Body>, Option<Sym>)> {
    let names: Vec<Sym> = args
        .iter()
        .filter_map(|arg| literal_text(arg))
        .map(Sym::new)
        .collect();
    let reader = |name: &Sym| {
        attr_body(
            Some(Sym::new(format!("@{}", name.as_str()))),
            BTreeMap::new(),
            BTreeSet::new(),
        )
    };
    let writer = |name: &Sym| {
        let ivar = Sym::new(format!("@{}", name.as_str()));
        attr_body(
            None,
            BTreeMap::from([(ivar.clone(), 0)]),
            BTreeSet::from([ivar]),
        )
    };
    let setter = |name: &Sym| Sym::new(format!("{}=", name.as_str()));
    let definitions: Vec<(Sym, Option<Body>, Option<Sym>)> = match name.as_str() {
        "alias_method" | "define_method" => names
            .iter()
            .take(1)
            .map(|n| {
                (
                    n.clone(),
                    None,
                    if name.as_str() == "alias_method" && direct {
                        names.get(1).cloned()
                    } else {
                        None
                    },
                )
            })
            .collect(),
        "attr_reader" => names
            .iter()
            .map(|n| (n.clone(), Some(reader(n)), None))
            .collect(),
        "attr_accessor" => names
            .iter()
            .flat_map(|n| {
                [
                    (n.clone(), Some(reader(n)), None),
                    (setter(n), Some(writer(n)), None),
                ]
            })
            .collect(),
        "attr_writer" => names
            .iter()
            .map(|n| (setter(n), Some(writer(n)), None))
            .collect(),
        _ => Vec::new(),
    };
    if direct {
        definitions
    } else {
        definitions
            .into_iter()
            .map(|(n, _, _)| (n, None, None))
            .collect()
    }
}

fn fresh_returns(body: Option<&Tree>) -> bool {
    let values = body
        .map(|b| crate::returned_values::values(b, false))
        .unwrap_or_default();
    !values.is_empty() && values.iter().all(|value| value.kind == "array")
}

/// `self_in_calls_only?`.
fn self_in_calls_only(node: Option<&Tree>, parent: Option<&Tree>) -> bool {
    let Some(node) = node else { return true };
    if node.kind == "self" {
        return parent.is_some_and(|p| matches!(p.kind, "send" | "csend" | "super" | "return"));
    }
    kids(node).all(|child| self_in_calls_only(Some(child), Some(node)))
}

/// `self_iterations`.
fn self_iterations(body: Option<&Tree>) -> Option<Vec<(Sym, Sym)>> {
    let mut found = Vec::new();
    self_iterations_in(body, None, &mut found).then_some(found)
}

fn self_iterations_in(
    node: Option<&Tree>,
    parent: Option<&Tree>,
    found: &mut Vec<(Sym, Sym)>,
) -> bool {
    let Some(node) = node else { return true };
    if node.kind == "self"
        && !parent.is_some_and(|p| {
            matches!(p.kind, "send" | "csend") && p.node(0).is_some_and(|r| std::ptr::eq(r, node))
        })
    {
        return false;
    }
    if matches!(node.kind, "block" | "numblock") {
        let Some(send) = node.node(0) else {
            return false;
        };
        let receiver = send.node(0);
        if !(send.kind == "send" && receiver.is_some_and(|r| r.kind == "ivar")) {
            return false;
        }
        if let (Some(ivar), Some(method)) = (receiver.and_then(|r| sym_at(r, 0)), sym_at(send, 1)) {
            found.push((ivar, method));
        }
    }
    kids(node).all(|child| self_iterations_in(Some(child), Some(node), found))
}

/// `super_args`.
fn super_args(args: Option<&Tree>, body: Option<&Tree>) -> Option<SuperArgs> {
    let mut calls = Vec::new();
    if let Some(body) = body {
        each_node(body, &mut |node| {
            if matches!(node.kind, "super" | "zsuper") {
                calls.push(node);
            }
        });
    }
    let call = *calls.first()?;
    if calls.len() > 1 || contains(body, "return") {
        return Some(SuperArgs::Opaque);
    }
    if !each_stmt(body).iter().any(|stmt| std::ptr::eq(*stmt, call)) {
        return Some(SuperArgs::Opaque);
    }
    let reassigned = reassigned(body);
    let positions: HashMap<Sym, usize> = call_positions(args)
        .into_iter()
        .filter(|(name, _)| !reassigned.contains(name))
        .collect();
    let positions_of = |name: Option<Sym>| name.and_then(|n| positions.get(&n).copied());
    Some(SuperArgs::Positions(if call.kind == "zsuper" {
        args.map(|a| {
            kids(a)
                .take_while(|p| matches!(p.kind, "arg" | "optarg"))
                .map(|p| positions_of(sym_at(p, 0)))
                .collect()
        })
        .unwrap_or_default()
    } else {
        kids(call)
            .take_while(|arg| {
                !matches!(
                    arg.kind,
                    "splat" | "block_pass" | "kwargs" | "forwarded_args" | "forwarded_restarg"
                )
            })
            .map(|arg| {
                if arg.kind == "lvar" {
                    positions_of(sym_at(arg, 0))
                } else {
                    None
                }
            })
            .collect()
    }))
}

fn reassigned(body: Option<&Tree>) -> HashSet<Sym> {
    let mut names = HashSet::default();
    if let Some(body) = body {
        each_node(body, &mut |node| {
            if node.kind == "lvasgn" {
                names.extend(sym_at(node, 0));
            }
        });
    }
    names
}

/// `ivar_param_bindings`.
fn ivar_param_bindings(args: Option<&Tree>, body: Option<&Tree>) -> BTreeMap<Sym, usize> {
    let mut result = BTreeMap::new();
    if contains(body, "return") {
        return result;
    }
    let reassigned = reassigned(body);
    let index: HashMap<Sym, usize> = call_positions(args)
        .into_iter()
        .filter(|(name, _)| !reassigned.contains(name))
        .collect();
    if index.is_empty() {
        return result;
    }
    let mut writes: HashMap<Sym, usize> = HashMap::default();
    if let Some(body) = body {
        each_node(body, &mut |node| {
            if node.kind == "ivasgn" {
                if let Some(name) = sym_at(node, 0) {
                    *writes.entry(name).or_default() += 1;
                }
            }
        });
    }
    for (target, rhs) in each_stmt(body).into_iter().flat_map(assigned_pairs) {
        let Some(ivar) = sym_at(target, 0).filter(|_| target.kind == "ivasgn") else {
            continue;
        };
        if rhs.kind != "lvar" || writes.get(&ivar) != Some(&1) {
            continue;
        }
        if let Some(position) = sym_at(rhs, 0).and_then(|name| index.get(&name)) {
            result.insert(ivar, *position);
        }
    }
    result
}

/// Each target an assignment sets, with the value written for it: `@a = x`,
/// or `@a, @b = x, y` where the two sides pair up.
fn assigned_pairs(stmt: &Tree) -> Vec<(&Tree, &Tree)> {
    match stmt.kind {
        "ivasgn" => stmt
            .node(1)
            .map(|value| (stmt, value))
            .into_iter()
            .collect(),
        "masgn" => {
            let (Some(targets), Some(values)) = (stmt.node(0), stmt.node(1)) else {
                return Vec::new();
            };
            let targets: Vec<&Tree> = kids(targets).collect();
            let sides: Vec<&Tree> = kids(values).collect();
            let paired = values.kind == "array"
                && targets.len() == sides.len()
                && !targets
                    .iter()
                    .chain(&sides)
                    .any(|node| node.kind == "splat");
            if paired {
                targets.into_iter().zip(sides).collect()
            } else {
                Vec::new()
            }
        }
        _ => Vec::new(),
    }
}

/// `call_positions`.
fn call_positions(args: Option<&Tree>) -> Vec<(Sym, usize)> {
    let params: Vec<&Tree> = args.map(|a| kids(a).collect()).unwrap_or_default();
    let mut positions: Vec<(Sym, usize)> = Vec::new();
    for (index, param) in params.iter().enumerate() {
        if param.kind == "restarg" {
            break;
        }
        let stable = match param.kind {
            "arg" => !params[..index].iter().any(|other| other.kind == "optarg"),
            "optarg" => !params[index + 1..]
                .iter()
                .any(|other| matches!(other.kind, "arg" | "mlhs")),
            _ => false,
        };
        if stable {
            if let Some(name) = sym_at(param, 0) {
                positions.retain(|(n, _)| *n != name);
                positions.push((name, index));
            }
        }
    }
    positions
}

/// `rebuilds_of`.
fn rebuilds_of(body: Option<&Tree>) -> BTreeSet<Sym> {
    let Some(body) = body else {
        return BTreeSet::new();
    };
    let mut targets: HashSet<*const Tree> = HashSet::default();
    each_node(body, &mut |node| {
        if node.kind == "op_asgn" && sym_at(node, 1).is_some_and(|op| op.as_str() == "+") {
            if let Some(target) = node.node(0).filter(|t| t.kind == "ivasgn") {
                targets.insert(target as *const Tree);
            }
        }
    });
    let mut written: Vec<(Sym, Vec<*const Tree>)> = Vec::new();
    each_node(body, &mut |node| {
        if node.kind == "ivasgn" {
            if let Some(name) = sym_at(node, 0) {
                match written.iter_mut().find(|(n, _)| *n == name) {
                    Some((_, nodes)) => nodes.push(node as *const Tree),
                    None => written.push((name, vec![node as *const Tree])),
                }
            }
        }
    });
    written
        .into_iter()
        .filter(|(_, nodes)| nodes.iter().all(|node| targets.contains(node)))
        .map(|(name, _)| name)
        .collect()
}

/// `handed_ivars`.
fn handed_ivars(body: Option<&Tree>) -> BTreeSet<Sym> {
    let mut handed = BTreeSet::new();
    handed_in(body, None, &mut handed);
    handed
}

fn handed_in(node: Option<&Tree>, parent: Option<&Tree>, handed: &mut BTreeSet<Sym>) {
    let Some(node) = node else { return };
    if node.kind == "ivar" {
        let receiver = parent.is_some_and(|p| {
            matches!(p.kind, "send" | "csend") && p.node(0).is_some_and(|r| std::ptr::eq(r, node))
        });
        if !(receiver || parent.is_none()) {
            handed.extend(sym_at(node, 0));
        }
    }
    for child in kids(node) {
        handed_in(Some(child), Some(node), handed);
    }
}

fn memoized_ivar(body: Option<&Tree>) -> Option<Sym> {
    let body = body.filter(|b| b.kind == "or_asgn")?;
    let target = body.node(0).filter(|t| t.kind == "ivasgn")?;
    sym_at(target, 0)
}

fn memoized_hash(body: Option<&Tree>) -> Option<Sym> {
    let ivar = memoized_ivar(body)?;
    let value = body?.node(1)?;
    (value.kind == "hash" && value.children.is_empty()).then_some(ivar)
}

/// `single_ivar_reader`.
fn single_ivar_reader(body: Option<&Tree>) -> Option<Sym> {
    body.filter(|b| b.kind == "ivar").and_then(|b| sym_at(b, 0))
}
