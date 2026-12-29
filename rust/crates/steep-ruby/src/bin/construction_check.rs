//! Replays every `TypeConstruction#synthesize` call
//! `scripts/steep_construction.rb` recorded, in the same environment, on the
//! tree `source::parse` reads from the same file, and checks what each one
//! synthesized against Ruby: its type, the env after it, the types `typing`
//! holds for its subtree, and the errors it reported. Then times the
//! replay.
//!
//! Literal intrinsics fold in an embedded Ruby, with this repository's
//! `steep` loaded through its own bundle.
//!
//! usage: construction_check <files.tsv> <construction.txt> [passes] [query number to print]
//! `DUMP_OUTPUT=<file>` writes what the port answered for each query.
//! With `ROOT_CONTEXT=1`, a query on a file's top level is checked in the
//! context `Construction::file_context` builds, which has to equal the
//! recorded one.
//! A record made with `BINDINGS=1` is replayed with the project's
//! `ConstructorBindingRegistry` built from the sources it names.
//! `MISMATCHES_SHOWN` sets how many mismatches it names (50).
//! Run from the project dir the records' paths are relative to.

use std::cell::RefCell;
use std::fs;
use std::path::Path;
use std::time::Instant;
use steep_types::collections::{HashMap, HashSet};

use std::rc::Rc;
use steep_check::annotation::Annotation;
use steep_check::builder::Builder as InterfaceBuilder;
use steep_check::callbacks::Store as CallbacksStore;
use steep_check::construction::{Construction, Context, FileSource, Typing};
use steep_check::constructor_bindings::registry::ConstructorBindingRegistry;
use steep_check::constructor_bindings::uses::ElementNames;
use steep_check::contents::{Arm, PassFact, PassRecord};
use steep_check::contracts::Store as ContractsStore;
use steep_check::diagnostics;
use steep_check::differential;
use steep_check::factory::Factory;
use steep_check::literal::Folder;
use steep_check::literal_method_registry::{LiteralMethodRegistry, Tables};
use steep_check::method_context::MethodContext;
use steep_check::postconditions::Store;
use steep_check::record::{fields, preorder, unescape, Records};
use steep_check::reflection::DescendantIndex;
use steep_check::registries::Registries;
use steep_check::sidecars;
use steep_check::source;
use steep_check::specializations::{
    Reader as SpecializationsReader, Store as SpecializationsStore,
};
use steep_check::type_env::Env;
use steep_ruby::RubyFolder;

use steep_rbs::constant_resolver::{ConstantResolver, ContextKey};
use steep_rbs::definition::Builder;
use steep_syntax::Tree;
use steep_types::{TypeId, Types};

struct Query {
    number: usize,
    path: String,
    skipped: bool,
    node: usize,
    hint: String,
    condition: bool,
    fresh: u64,
    context: Vec<String>,
    method: Option<(usize, String, String)>,
    /// `MB <optional> <proc>`: the method's block, as a proc.
    method_block: Option<(bool, String)>,
    /// `MP -|0|1`: whether the method has a method type with known params.
    method_params: Option<bool>,
    /// `MF -|1|<proc>`: the method's `forward_arg_type` (`nil`, `true`, or
    /// its params as a proc's).
    method_forward: Option<String>,
    class_name: Option<String>,
    annotated_methods: Vec<(String, String)>,
    block_body_type: String,
    break_context: Option<(String, String)>,
    instance_definition: Option<(String, bool)>,
    module_definition: Option<String>,
    checker_bounds: Vec<(String, String)>,
    decided: Vec<(usize, String)>,
    call_keys: Vec<(usize, String)>,
    /// `AV`, `AA`, `AU`: recorded types, arms and vouched types.
    accumulated_values: Vec<(usize, String)>,
    arms: Vec<(usize, String)>,
    vouched: Vec<(usize, String)>,
    /// `CR`: the name a constant read resolved to.
    references: Vec<(usize, String)>,
    /// `AI <path> <count|->` and `AP <path> <pass> <tag> <node> <value>`.
    iterations: Vec<(String, Option<usize>)>,
    pass_facts: Vec<(String, usize, char, usize, String)>,
    constant_context: Vec<String>,
    nesting: Option<Vec<String>>,
    bounds: Vec<(String, String)>,
    env: Vec<String>,
    logic: Vec<(String, String, Vec<String>)>,
    /// How many `Logic::Env`s the record numbered before the output.
    logic_base: usize,
    expected: String,
}

/// A resolver context as the record writes it: `-` for none, else each
/// level outermost first.
fn context_items(items: &[&str]) -> Option<Vec<String>> {
    (items != ["-"]).then(|| items.iter().map(|s| s.to_string()).collect())
}

fn context_key(items: &[String]) -> ContextKey {
    items
        .iter()
        .map(|item| (item != "false").then(|| Rc::from(item.as_str())))
        .collect()
}

/// The flags, the sources the project's `LiteralMethodRegistry` read, and
/// the queries.
/// The `ConstructorBindingRegistry` a record was checked with: built from
/// `paths` with `BINDINGS=1`, empty otherwise.
#[derive(Default)]
struct Bindings {
    built: bool,
    /// Checked with the project's postconditions store (`P`).
    postconditions: bool,
    /// Checked with the project's contracts store (`C`).
    contracts: bool,
    /// Checked with the project's delegation, return forwarding and return
    /// alias registries, built from `paths` (`D`).
    registries: bool,
    /// Checked with the callbacks the project's `sig/**/.steep_callbacks.yml`
    /// sidecars hold (`CB`).
    callbacks: bool,
    /// Each error's location and message follow it (`WM`).
    messages: bool,
    /// Checked with the project's specializations store (`S`).
    specializations: bool,
    folded: HashSet<String>,
    elements: ElementNames,
    paths: Vec<String>,
}

impl Bindings {
    fn registry(self) -> ConstructorBindingRegistry {
        let mut registry = ConstructorBindingRegistry::new(self.folded, self.elements);
        if self.built {
            registry.build(&self.paths);
        }
        registry
    }

    fn read(&mut self, line: &str) -> bool {
        let (tag, rest) = line.split_once(' ').unwrap_or((line, ""));
        match tag {
            "B" => self.built = true,
            "P" => self.postconditions = true,
            "S" => self.specializations = true,
            "C" => self.contracts = true,
            "D" => self.registries = true,
            "CB" => self.callbacks = true,
            "WM" => self.messages = true,
            "BE" => {
                self.folded.insert(rest.to_string());
            }
            "BN" => {
                self.elements.names.insert(rest.to_string());
            }
            "BR" => {
                self.elements.receiver_names.insert(rest.to_string());
            }
            "BF" => self.paths.push(rest.to_string()),
            _ => return false,
        }
        true
    }
}

fn read_queries(text: &str) -> (bool, bool, Vec<String>, Bindings, Vec<Query>) {
    let mut lines = text.lines();
    let header: Vec<&str> = lines.next().expect("header").split(' ').collect();
    let flags = (header[1] == "1", header[2] == "1");
    let mut queries = Vec::new();
    let mut current: Option<Query> = None;
    let mut section = "";
    let mut registry_sources = Vec::new();
    let mut bindings = Bindings::default();
    for line in lines {
        if let Some(path) = line.strip_prefix("RF ") {
            registry_sources.push(path.to_string());
            continue;
        }
        if current.is_none() && bindings.read(line) {
            continue;
        }
        if let Some(rest) = line.strip_prefix("Q ") {
            let (skipped, path) = match rest.strip_prefix("! ") {
                Some(path) => (true, path),
                None => (false, rest),
            };
            current = Some(Query {
                number: queries.len(),
                path: path.to_string(),
                skipped,
                node: 0,
                hint: String::new(),
                condition: false,
                fresh: 0,
                context: Vec::new(),
                method: None,
                method_block: None,
                method_forward: None,
                method_params: None,
                class_name: None,
                annotated_methods: Vec::new(),
                block_body_type: "-".to_string(),
                break_context: None,
                instance_definition: None,
                module_definition: None,
                checker_bounds: Vec::new(),
                decided: Vec::new(),
                call_keys: Vec::new(),
                accumulated_values: Vec::new(),
                arms: Vec::new(),
                vouched: Vec::new(),
                references: Vec::new(),
                iterations: Vec::new(),
                pass_facts: Vec::new(),
                constant_context: Vec::new(),
                nesting: None,
                bounds: Vec::new(),
                env: Vec::new(),
                logic: Vec::new(),
                logic_base: 0,
                expected: String::new(),
            });
            section = "";
            continue;
        }
        let query = current.as_mut().expect("a query");
        if line == "." {
            queries.push(current.take().unwrap());
            continue;
        }
        let output = ["R ", "O", "T ", "W ", "V "]
            .iter()
            .any(|tag| line.starts_with(tag));
        if section != "R" && section != "V" && !output {
            let mut rest = line;
            while let Some(at) = rest.find("(Logic::Env ") {
                rest = &rest[at + "(Logic::Env ".len()..];
                let digits = rest
                    .find(|c: char| !c.is_ascii_digit())
                    .unwrap_or(rest.len());
                if let Ok(id) = rest[..digits].parse::<usize>() {
                    query.logic_base = query.logic_base.max(id + 1);
                }
            }
        }
        let f = fields(line);
        match (f[0], section) {
            ("N", _) => {
                query.node = f[1].parse().unwrap();
                query.hint = f[2].to_string();
                query.condition = f[3] == "1";
            }
            ("A", _) => query
                .checker_bounds
                .push((f[1].to_string(), f[2].to_string())),
            ("M", _) => {
                query.method = Some((f[1].parse().unwrap(), unescape(f[2]), f[3..].join(" ")))
            }
            ("MP", _) => query.method_params = (f[1] != "-").then(|| f[1] == "1"),
            ("MF", _) => {
                query.method_forward = (f[1] != "-").then(|| f[1..].join(" "));
                if f.get(1) == Some(&"!") {
                    query.skipped = true;
                }
            }
            ("MB", _) => {
                query.method_block = (f[1] != "-").then(|| (f[1] == "1", f[2..].join(" ")));
                if f.get(2) == Some(&"!") {
                    query.skipped = true;
                }
            }
            ("AM", _) => query
                .annotated_methods
                .push((unescape(f[1]), f[2..].join(" "))),
            ("BB", _) => query.block_body_type = f[1].to_string(),
            ("BC", _) => {
                query.break_context = (f[1] != "-").then(|| (f[1].to_string(), f[2].to_string()))
            }
            ("MG", _) => query.class_name = (f[1] != "-").then(|| unescape(f[1])),
            ("MD", _) => {
                query.instance_definition =
                    (f[1] != "-").then(|| (unescape(f[1]), f[2] == "singleton"))
            }
            ("MO", _) => query.module_definition = (f[1] != "-").then(|| unescape(f[1])),
            ("Y", _) => query
                .decided
                .push((f[1].parse().unwrap(), f[2].to_string())),
            ("H", _) => query
                .call_keys
                .push((f[1].parse().unwrap(), unescape(f[2]))),
            ("AV", _) => query
                .accumulated_values
                .push((f[1].parse().unwrap(), f[2].to_string())),
            ("AA", _) => query.arms.push((f[1].parse().unwrap(), f[2].to_string())),
            ("CR", _) => query
                .references
                .push((f[1].parse().unwrap(), unescape(f[2]))),
            ("AU", _) => query
                .vouched
                .push((f[1].parse().unwrap(), f[2].to_string())),
            ("AI", _) => query.iterations.push((f[1].to_string(), f[2].parse().ok())),
            ("AP", _) => query.pass_facts.push((
                f[1].to_string(),
                f[2].parse().unwrap(),
                f[3].chars().next().unwrap(),
                f[4].parse().unwrap(),
                f[5].to_string(),
            )),
            ("F", _) => query.fresh = f[1].parse().unwrap(),
            ("C", _) => query.context = f[1..].iter().map(|s| s.to_string()).collect(),
            ("K", _) => query.constant_context = context_items(&f[1..]).unwrap_or_default(),
            ("J", _) => query.nesting = context_items(&f[1..]),
            ("B", _) => query.bounds.push((f[1].to_string(), f[2].to_string())),
            ("E", _) => section = "E",
            ("V", _) => {
                query
                    .logic
                    .push((f[1].to_string(), f[2].to_string(), Vec::new()));
                query.expected.push_str(line);
                query.expected.push('\n');
                section = "V";
            }
            ("R" | "O" | "T" | "W", _) => {
                section = "R";
                query.expected.push_str(line);
                query.expected.push('\n');
            }
            (_, "E") => query.env.push(line.to_string()),
            (_, "V") => {
                query.logic.last_mut().unwrap().2.push(line.to_string());
                query.expected.push_str(line);
                query.expected.push('\n');
            }
            (_, "R") => {
                query.expected.push_str(line);
                query.expected.push('\n');
            }
            _ => panic!("unexpected line {line}"),
        }
    }
    (flags.0, flags.1, registry_sources, bindings, queries)
}

#[allow(clippy::too_many_arguments)]
fn replay<'a>(
    builder: &mut InterfaceBuilder<'a>,
    resolver: &RefCell<ConstantResolver>,
    folder: &RefCell<dyn Folder + 'a>,
    registry: &LiteralMethodRegistry,
    bindings: &RefCell<ConstructorBindingRegistry>,
    postconditions: &Store,
    contracts: &ContractsStore,
    registries: &Registries,
    callbacks: &CallbacksStore,
    specializations: &SpecializationsReader,
    descendants: &DescendantIndex,
    source: &FileSource,
    nodes: &[&Tree],
    query: &Query,
    underscore_casts: bool,
    root_context: bool,
    messages: bool,
    code: &[u8],
    time: &mut f64,
) -> Result<String, String> {
    let mut r = Records {
        builder,
        prefix: format!("q{}:", query.number),
        logic_types: HashSet::default(),
        logic_base: query.logic_base,
        logic_order: Default::default(),
    };
    let node = *nodes.get(query.node).ok_or("node index")?;
    let hint = r.optional(&query.hint);
    let self_type = r.ty(&query.context[0]);
    let instance_type = r.optional(&query.context[1]);
    let module_type = r.optional(&query.context[2]);
    let mut type_variables = Vec::new();
    for (name, bound) in &query.bounds {
        let bound = r.optional(bound);
        let name = r.builder.factory.steep.types.symbol(name);
        type_variables.push((name, bound));
    }
    let env: Env = r.env(&query.env);
    let context = Context {
        env,
        self_type,
        instance_type,
        module_type,
        type_variables,
        constant_context: context_key(&query.constant_context),
        method: query.method.as_ref().map(|(index, name, return_type)| {
            let block_type = query.method_block.as_ref().map(|(optional, proc_text)| {
                let proc_type = r.ty(proc_text);
                let proc_type = r.builder.factory.steep.read_proc(proc_type);
                steep_check::iface::Block {
                    function: proc_type.function,
                    optional: *optional,
                    self_type: proc_type.self_type,
                }
            });
            let def_node = nodes[*index];
            let target: Option<(String, bool)> = if def_node.kind == "def" {
                query.instance_definition.clone()
            } else {
                let steep = &r.builder.factory.steep;
                let kind = steep.kind(self_type);
                let name = steep.types.text(steep.atom(self_type)).to_string();
                if kind == steep.k.name_instance {
                    Some((name, false))
                } else if kind == steep.k.singleton {
                    Some((name, true))
                } else {
                    None
                }
            };
            let definition = target.and_then(|(name, singleton)| {
                let type_name: Rc<str> = Rc::from(name.as_str());
                let rbs = &mut r.builder.factory.builder;
                if singleton {
                    rbs.build_singleton(&type_name).ok()
                } else {
                    rbs.build_instance(&type_name).ok()
                }
            });
            Rc::new(MethodContext {
                node: def_node as *const Tree,
                name: name.clone(),
                return_type: r.ty(return_type),
                block_type: block_type.clone(),
                params_known: query.method_params,
                forward_arg_type: query.method_forward.as_deref().map(|text| {
                    if text == "1" {
                        return steep_check::defs::ForwardArg::Untyped;
                    }
                    let proc_type = r.ty(text);
                    let proc_type = r.builder.factory.steep.read_proc(proc_type);
                    let params = proc_type.function.params.unwrap_or_default();
                    steep_check::defs::ForwardArg::Typed(params, block_type.clone())
                }),
                definition,
                defined_on: None,
                method_type: None,
            })
        }),
        class_name: query.class_name.as_deref().map(Rc::from),
        annotated_methods: query
            .annotated_methods
            .iter()
            .map(|(name, text)| (name.clone(), r.ty(text)))
            .collect(),
        block_body_type: r.optional(&query.block_body_type),
        reopened_modules: Default::default(),
        break_context: query
            .break_context
            .as_ref()
            .map(|(b, n)| (r.ty(b), r.optional(n))),
        instance_definition: query
            .instance_definition
            .as_ref()
            .map(|(name, singleton)| (Rc::from(name.as_str()), *singleton)),
        nesting: query.nesting.as_deref().map(context_key),
        module_definition: query.module_definition.as_deref().map(Rc::from),
        implement_name: None,
        defined: Default::default(),
    };

    let mut typing = Typing::default();
    for (index, text) in &query.decided {
        let ty = r.ty(text);
        typing.outer_types.insert(nodes[*index] as *const Tree, ty);
    }
    for (index, key) in &query.call_keys {
        typing
            .outer_call_keys
            .insert(nodes[*index] as *const Tree, key.clone());
    }
    for (index, text) in &query.accumulated_values {
        let node = nodes[*index] as *const Tree;
        if text == "!" {
            typing.outer_unrepresentable.insert(node);
            continue;
        }
        let ty = r.ty(text);
        typing.outer_types.entry(node).or_insert(ty);
    }
    for (index, name) in &query.references {
        typing
            .references
            .insert(nodes[*index] as *const Tree, Rc::from(name.as_str()));
    }
    for (index, arm) in &query.arms {
        if let Some(arm) = Arm::parse(arm) {
            typing.outer_arms.insert(nodes[*index] as *const Tree, arm);
        }
    }
    for (index, text) in &query.vouched {
        if text == "!" {
            typing
                .outer_unrepresentable
                .insert(nodes[*index] as *const Tree);
            continue;
        }
        let ty = r.ty(text);
        typing
            .outer_vouched
            .insert(nodes[*index] as *const Tree, ty);
    }
    for (path, _) in query.iterations.iter().filter(|(p, _)| !p.contains('.')) {
        let block = nodes[path.parse::<usize>().unwrap()] as *const Tree;
        let passes = iterations(&mut r, nodes, query, path);
        typing.outer_iterations.insert(block, passes);
    }
    let mut handled: HashSet<TypeId> = HashSet::default();
    loop {
        let pending: Vec<TypeId> = r
            .logic_types
            .iter()
            .copied()
            .filter(|t| !handled.contains(t))
            .collect();
        if pending.is_empty() {
            break;
        }
        for ty in pending {
            handled.insert(ty);
            let id = {
                let steep = &r.builder.factory.steep;
                let atom = steep.types.text(steep.atom(ty)).to_string();
                atom.trim_start_matches(&r.prefix).to_string()
            };
            let lines = |kind: &str| {
                query
                    .logic
                    .iter()
                    .find(|(i, k, _)| *i == id && k == kind)
                    .map(|(_, _, lines)| lines.clone())
            };
            if let (Some(truthy), Some(falsy)) = (lines("truthy"), lines("falsy")) {
                let truthy = r.env(&truthy);
                let falsy = r.env(&falsy);
                typing.logic_envs.insert(ty, (truthy, falsy));
            }
        }
    }
    let typing = RefCell::new(typing);
    r.builder.reset_check_cache();
    let mut checker_bounds = Vec::new();
    for (name, bound) in &query.checker_bounds {
        let bound = r.optional(bound);
        let name = r.builder.factory.steep.types.symbol(name);
        checker_bounds.push((name, bound));
    }
    r.builder.push_bounds(0, checker_bounds);
    r.builder.factory.steep.set_fresh(query.fresh);
    let start = Instant::now();
    let mut construction = Construction {
        builder: &mut *r.builder,
        resolver,
        folder,
        registry,
        bindings,
        descendants,
        postconditions,
        specializations,
        contracts,
        registries,
        callbacks,
        source,
        typing: &typing,
        underscore_casts,
    };
    let context = if root_context && query.node == 0 && query.method.is_none() {
        let (built, _) = construction.file_context(node, &query.path)?;
        let same = built.self_type == context.self_type
            && built.instance_type == context.instance_type
            && built.module_type == context.module_type
            && built.class_name == context.class_name
            && built.instance_definition == context.instance_definition
            && built.constant_context == context.constant_context
            && built.nesting == context.nesting
            && built.annotated_methods == context.annotated_methods
            && *built.env == *context.env;
        if !same {
            return Err("the file's context differs from the recorded one".to_string());
        }
        built
    } else {
        context
    };
    let result = construction.synthesize(&context, node, hint, query.condition);
    *time += start.elapsed().as_secs_f64();
    r.builder.pop_bounds(0);
    let (ty, after) = result?;

    let index: HashMap<*const Tree, usize> = nodes
        .iter()
        .enumerate()
        .map(|(i, n)| (*n as *const Tree, i))
        .collect();
    let mut out = String::from("R ");
    r.render_type(ty, &mut out);
    out.push_str("\nO\n");
    r.render_env(&after.env, &mut out);
    let mut subtree = Vec::new();
    preorder(node, &mut subtree);
    let typing = typing.borrow();
    for child in subtree {
        if let Some(ty) = typing.type_of(child) {
            out.push_str(&format!("T {} ", index[&(child as *const Tree)]));
            r.render_type(ty, &mut out);
            out.push('\n');
        }
    }
    for error in &typing.diagnostics() {
        let at = error
            .node
            .and_then(|n| index.get(&n))
            .map_or("-".to_string(), |i| i.to_string());
        out.push_str(&format!("W {} {at}\n", error.class));
        if messages {
            // SAFETY: every error node is a node of the tree being checked
            // or one the typing keeps.
            let node = error.node.map(|n| unsafe { &*n });
            let note = error.note.as_deref();
            let range = match diagnostics::location(error.class, node, note) {
                Some((begin, end)) => format!(
                    "{} {}",
                    diagnostics::char_offset(code, begin),
                    diagnostics::char_offset(code, end)
                ),
                None => "- -".to_string(),
            };
            let message = diagnostics::message(error.class, node, note)
                .replace('\\', "\\\\")
                .replace('\n', "\\n");
            out.push_str(&format!("WM {range} {message}\n"));
        }
    }
    for line in typing.contract_observations() {
        out.push_str(&line);
        out.push('\n');
    }
    let mut written = 0;
    loop {
        let total = r.logic_base + r.logic_order.borrow().len();
        if written >= total {
            break;
        }
        for id in written..total {
            if id < r.logic_base {
                for (i, kind, lines) in &query.logic {
                    if *i == id.to_string() {
                        out.push_str(&format!("V {i} {kind}\n"));
                        for line in lines {
                            out.push_str(line);
                            out.push('\n');
                        }
                    }
                }
                continue;
            }
            let index = r.logic_order.borrow()[id - r.logic_base];
            let made = typing.logic_made[index];
            let (truthy, falsy) = typing.logic_envs[&made].clone();
            out.push_str(&format!("V {id} truthy\n"));
            r.render_env(&truthy, &mut out);
            out.push_str(&format!("V {id} falsy\n"));
            r.render_env(&falsy, &mut out);
        }
        written = total;
    }
    Ok(out)
}

/// The passes recorded under `path`, each with its record, nested loops
/// read under their own paths.
fn iterations(
    r: &mut Records<'_, '_>,
    nodes: &[&Tree],
    query: &Query,
    path: &str,
) -> Option<Rc<Vec<PassRecord>>> {
    let count = query
        .iterations
        .iter()
        .find(|(p, _)| p == path)
        .and_then(|(_, count)| *count)?;
    let mut passes = Vec::new();
    for pass in 0..count {
        let mut record = PassRecord::default();
        for (_, _, tag, index, value) in query
            .pass_facts
            .iter()
            .filter(|(p, n, ..)| p == path && *n == pass)
        {
            let node = nodes[*index] as *const Tree;
            let fact = match tag {
                'a' => PassFact::Arm(Arm::parse(value)),
                _ => PassFact::Type(r.optional(value)),
            };
            record.insert((*tag, node), fact);
        }
        let prefix = format!("{path}.{pass}.");
        for (inner, _) in query.iterations.iter() {
            let Some(block) = inner.strip_prefix(&prefix) else {
                continue;
            };
            if block.contains('.') {
                continue;
            }
            let node = nodes[block.parse::<usize>().unwrap()] as *const Tree;
            let nested = iterations(r, nodes, query, inner);
            record.insert(('i', node), PassFact::Passes(nested));
        }
        passes.push(record);
    }
    Some(Rc::new(passes))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let passes: usize = args.get(3).map(|p| p.parse().expect("passes")).unwrap_or(1);
    let print: Option<usize> = args.get(4).map(|n| n.parse().expect("query number"));
    let (underscore_casts, implicitly_returns_nil, registry_sources, bindings, queries) =
        read_queries(&fs::read_to_string(&args[2]).expect("construction oracle"));
    let with_postconditions = bindings.postconditions;
    let with_specializations = bindings.specializations;
    let with_contracts = bindings.contracts;
    let with_callbacks = bindings.callbacks;
    let messages = bindings.messages;
    let registry_paths = bindings.registries.then(|| bindings.paths.clone());
    let bindings = RefCell::new(bindings.registry());
    let registries = match registry_paths {
        Some(paths) => Registries::build(&paths, &bindings.borrow()),
        None => Registries::default(),
    };

    // SAFETY: the first and only Ruby started, from the main thread.
    let ruby = unsafe { RubyFolder::start() }.expect("embedded Ruby");
    let postconditions = if with_postconditions {
        let dir = std::env::current_dir().expect("the project dir");
        sidecars::postconditions(&dir).1
    } else {
        Store::default()
    };
    let specializations = if with_specializations {
        let dir = std::env::current_dir().expect("the project dir");
        sidecars::specializations(&dir)
    } else {
        SpecializationsStore::default()
    };
    let contracts = if with_contracts {
        let dir = std::env::current_dir().expect("the project dir");
        sidecars::contracts(&dir)
    } else {
        ContractsStore::default()
    };
    let callbacks = if with_callbacks {
        let dir = std::env::current_dir().expect("the project dir");
        sidecars::callbacks(&dir)
    } else {
        CallbacksStore::default()
    };
    bindings.borrow_mut().set_definitions(
        postconditions.unreached_definitions.clone(),
        postconditions.conditional_definitions.clone(),
    );
    let tables = Rc::new(Tables::embedded());
    let mut registry = LiteralMethodRegistry::new(tables);
    for path in &registry_sources {
        registry.ingest(Path::new(path));
    }
    let folder: RefCell<RubyFolder> = RefCell::new(ruby);
    let mut times = Vec::new();
    let root_context = std::env::var("ROOT_CONTEXT").is_ok();
    let mut dump = std::env::var("DUMP_OUTPUT")
        .ok()
        .map(|path| std::io::BufWriter::new(fs::File::create(path).expect("the dump file")));
    let shown: usize = std::env::var("MISMATCHES_SHOWN")
        .map(|n| n.parse().expect("a count"))
        .unwrap_or(50);
    let (mut checked, mut mismatches, mut skipped) = (0, 0, 0);
    for pass in 0..=passes {
        let mut types = Types::new();
        let entries = differential::entries(&args[1], &mut types);
        let resolver =
            RefCell::new(ConstantResolver::new(&entries, &mut types).expect("constant table"));
        let mut builder = InterfaceBuilder::new(
            Factory::new(Builder::new(&entries, types)),
            implicitly_returns_nil,
        );
        let descendants = DescendantIndex::new(&builder.factory);
        let reader = SpecializationsReader::new(&specializations);
        let mut time = 0.0;
        let mut index = 0;
        while index < queries.len() {
            let path = &queries[index].path;
            let end = queries[index..]
                .iter()
                .position(|q| &q.path != path)
                .map_or(queries.len(), |n| index + n);
            let code = fs::read(path).expect("source");
            let parsed = source::parse(&code, path, &mut builder.factory).expect("source");
            let tree = parsed.node.expect("a tree");
            let mut nodes = Vec::new();
            preorder(&tree, &mut nodes);
            let annotations: HashMap<*const Tree, Vec<Annotation>> = parsed
                .mapping
                .iter()
                .filter_map(|(index, located)| {
                    let list = located.iter().map(|l| l.annotation.clone()).collect();
                    index.map(|i| (nodes[i] as *const Tree, list))
                })
                .collect();
            let mut file = FileSource::new(&tree, annotations, &code);
            file.path = std::env::current_dir()
                .expect("the project dir")
                .join(path)
                .to_string_lossy()
                .into_owned();
            for query in &queries[index..end] {
                if query.skipped {
                    if pass == 0 {
                        skipped += 1;
                    }
                    continue;
                }
                let got = replay(
                    &mut builder,
                    &resolver,
                    &folder,
                    &registry,
                    &bindings,
                    &postconditions,
                    &contracts,
                    &registries,
                    &callbacks,
                    &reader,
                    &descendants,
                    &file,
                    &nodes,
                    query,
                    underscore_casts,
                    root_context,
                    messages,
                    &code,
                    &mut time,
                );
                if pass > 0 {
                    continue;
                }
                if let Some(dump) = dump.as_mut() {
                    use std::io::Write;
                    let text = got.as_deref().unwrap_or("error\n");
                    write!(dump, "Q {}\n{text}.\n", query.number).expect("the dump");
                }
                if print == Some(query.number) {
                    println!("--- ruby\n{}--- rust", query.expected);
                    match &got {
                        Ok(text) => print!("{text}"),
                        Err(error) => println!("error: {error}"),
                    }
                }
                checked += 1;
                let got = if messages {
                    got.map(|text| diagnostics_sorted(&text))
                } else {
                    got
                };
                let expected = if messages {
                    diagnostics_sorted(&query.expected)
                } else {
                    query.expected.clone()
                };
                if got.as_deref() != Ok(expected.as_str()) {
                    mismatches += 1;
                    if mismatches <= shown {
                        let first = got.as_ref().ok().and_then(|text| {
                            let ruby: Vec<&str> = expected.lines().collect();
                            let rust: Vec<&str> = text.lines().collect();
                            (0..ruby.len().max(rust.len()))
                                .find(|&i| ruby.get(i) != rust.get(i))
                                .map(|i| {
                                    let line = |l: Option<&&str>| {
                                        l.map_or(String::new(), |l| l.chars().take(160).collect())
                                    };
                                    format!(
                                        "\n  < {}\n  > {}",
                                        line(ruby.get(i)),
                                        line(rust.get(i))
                                    )
                                })
                        });
                        let reason = got.err().unwrap_or_default();
                        eprintln!(
                            "mismatch #{} {} {reason}{}",
                            query.number,
                            query.path,
                            first.unwrap_or_default()
                        );
                    }
                }
            }
            index = end;
        }
        if pass == 0 {
            println!("checked={checked} mismatches={mismatches} skipped (fork types)={skipped}");
        } else {
            times.push(time);
        }
    }
    println!("rust synthesize passes(s)={times:.3?}");
    if mismatches > 0 {
        std::process::exit(1);
    }
}

/// A query's answer with its diagnostics, each a `W` line and its `WM`
/// line, in sorted order: `steep check` sorts what it reports by
/// position, code and message, so the order they were added in is not
/// part of the answer.
fn diagnostics_sorted(text: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < lines.len() {
        if !lines[i].starts_with("W ") {
            out.push_str(lines[i]);
            out.push('\n');
            i += 1;
            continue;
        }
        let mut pairs = Vec::new();
        while i < lines.len() && lines[i].starts_with("W ") {
            let message = lines.get(i + 1).filter(|l| l.starts_with("WM "));
            let step = if message.is_some() { 2 } else { 1 };
            pairs.push(lines[i..i + step].join("\n"));
            i += step;
        }
        pairs.sort();
        for pair in pairs {
            out.push_str(&pair);
            out.push('\n');
        }
    }
    out
}
