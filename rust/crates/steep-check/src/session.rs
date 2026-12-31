//! Sources checked on demand against one environment, as rbs_infer's
//! `SteepBridge` checks them through `TypeCheckService.type_check`
//! (felixefelip/steep#929).

pub mod position;

use std::cell::RefCell;

use self_cell::self_cell;
use steep_rbs::ast;
use steep_rbs::constant_resolver::ConstantResolver;
use steep_rbs::definition::{Builder as DefinitionBuilder, Entries};
use steep_rbs::loading::Problem;
use steep_syntax::{Child, Tree};
use steep_types::collections::{HashMap, HashSet};
use steep_types::{Subst, TypeId, Types};

use crate::annotation::Annotation;
use crate::builder::Builder;
use crate::check::UNKNOWN_SELF_TYPE;
use crate::construction::{
    annotations_of, CallCounts, CallKind, CallRecord, Construction, FileSource, Note, Typing,
};
use crate::constructor_bindings::registry::ConstructorBindingRegistry;
use crate::factory::Factory;
use crate::literal::Folder;
use crate::literal_method_registry::LiteralMethodRegistry;
use crate::module_self_types::ModuleSelfTypes;
use crate::reflection::DescendantIndex;
use crate::registries::{self, Registries};
use crate::reported::{self, Unparsed};
use crate::source;
use crate::types::Steep;

/// The sidecars a check reads.
#[derive(Default)]
pub struct Stores {
    pub postconditions: crate::postconditions::Store,
    pub specializations: crate::specializations::Store,
    pub contracts: crate::contracts::Store,
    pub callbacks: crate::callbacks::Store,
}

struct Owner {
    /// The signatures `validate` reads, where the session keeps them.
    resolved: Vec<ast::Signature>,
    entries: Entries,
    stores: Stores,
    bindings: RefCell<ConstructorBindingRegistry>,
    registry: RefCell<LiteralMethodRegistry>,
    registries: RefCell<Registries>,
}

struct Checker<'a> {
    builder: Builder<'a>,
    /// `Err` where a class is declared in a module that is not: its signature
    /// is still validated, and no source is checked.
    resolver: Result<RefCell<ConstantResolver>, String>,
    descendants: DescendantIndex,
    reader: crate::specializations::Reader<'a>,
}

self_cell!(
    struct Cell {
        owner: Owner,

        #[not_covariant]
        dependent: Checker,
    }
);

pub struct Session {
    cell: Cell,
    implicitly_returns_nil: bool,
    underscore_casts: bool,
    module_self_types: ModuleSelfTypes,
    cwd: String,
    identity: std::rc::Rc<()>,
}

/// A source checked from its top level, and its typing.
pub struct Checked {
    code: Vec<u8>,
    _parsed: Box<source::Source>,
    typing: Typing,
}

/// A diagnostic as the language server sends it: the range's lines 0-based,
/// its columns in characters.
pub struct Diagnostic {
    pub class: &'static str,
    pub range: LspRange,
    pub message: String,
}

/// Lines 0-based and columns in characters, start and end.
pub type LspRange = ((u32, u32), (u32, u32));

/// What the language server keeps of a checked file.
pub struct Report {
    pub diagnostics: Vec<Diagnostic>,
    /// `None` where the source does not parse.
    pub calls: Option<CallCounts>,
    /// Each constant and method the file defines, by its name, and where a
    /// "go to definition" lands.
    pub definitions: Vec<(String, LspRange)>,
}

/// A type as rbs_infer's `TypeFormatter` reads it before it rewrites the
/// text.
#[derive(Debug, PartialEq)]
pub enum Formatted {
    Logic,
    Tuple(Vec<Formatted>),
    Text(String),
}

pub enum CheckError {
    /// `Parser::SyntaxError` or `AnnotationParser::SyntaxError`.
    Unparsed(Unparsed),
    Failed(String),
}

impl Session {
    /// The environment of `signatures` (path and text, in load order),
    /// resolved as `RBS::Environment#resolve_type_names` resolves it.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        signatures: &[(String, String)],
        implicitly_returns_nil: bool,
        underscore_casts: bool,
        stores: Stores,
        bindings: ConstructorBindingRegistry,
        registry: LiteralMethodRegistry,
        module_self_types: ModuleSelfTypes,
        cwd: String,
    ) -> Result<Session, String> {
        let mut types = Types::new();
        let parsed = signatures
            .iter()
            .map(|(path, text)| {
                ast::read_buffer(text, Some(path), &mut types).map_err(|e| format!("{path}: {e}"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let (_, entries) = crate::differential::environment_from(&parsed, &mut types);
        Session::over(
            Vec::new(),
            entries,
            types,
            implicitly_returns_nil,
            underscore_casts,
            stores,
            bindings,
            registry,
            module_self_types,
            cwd,
        )
    }

    /// The session of a loaded environment.
    #[allow(clippy::too_many_arguments)]
    pub fn over(
        resolved: Vec<ast::Signature>,
        entries: Entries,
        mut types: Types,
        implicitly_returns_nil: bool,
        underscore_casts: bool,
        stores: Stores,
        bindings: ConstructorBindingRegistry,
        registry: LiteralMethodRegistry,
        module_self_types: ModuleSelfTypes,
        cwd: String,
    ) -> Result<Session, String> {
        let resolver = ConstantResolver::new(&entries, &mut types)
            .map(RefCell::new)
            .map_err(|e| e.to_string());
        let owner = Owner {
            resolved,
            entries,
            stores,
            bindings: RefCell::new(bindings),
            registry: RefCell::new(registry),
            registries: RefCell::default(),
        };
        let cell = Cell::new(owner, move |owner| {
            let builder = Builder::new(
                Factory::new(DefinitionBuilder::new(&owner.entries, types)),
                implicitly_returns_nil,
            );
            let descendants = DescendantIndex::new(&builder.factory);
            Checker {
                builder,
                resolver,
                descendants,
                reader: crate::specializations::Reader::new(&owner.stores.specializations),
            }
        });
        Ok(Session {
            cell,
            implicitly_returns_nil,
            underscore_casts,
            module_self_types,
            cwd,
            identity: std::rc::Rc::default(),
        })
    }

    /// What a `Checked` keeps of the session that checked it, to tell
    /// sessions apart: its types are ids into that session's store.
    pub fn identity(&self) -> std::rc::Rc<()> {
        self.identity.clone()
    }

    /// A copy of the registry the session was built with, for a check to
    /// read once it has scanned sources of its own.
    pub fn fork_registry(&self) -> LiteralMethodRegistry {
        self.cell.borrow_owner().registry.borrow().fork()
    }

    /// Reads the project's sources again: the registries `steep check` builds
    /// over `sources`, and the literal method registry over `literal`.
    pub fn read_project(
        &mut self,
        sources: &[String],
        literal: &[String],
        folded: crate::evals_folds::Assumed,
    ) {
        let owner = self.cell.borrow_owner();
        let mut registry = owner.registry.borrow().emptied();
        for path in literal {
            registry.ingest(std::path::Path::new(path));
        }
        let (bindings, registries) = registries::build(
            sources,
            folded,
            &owner.stores.postconditions,
            registry.tables().element_names.clone(),
        );
        owner.registry.replace(registry);
        owner.bindings.replace(bindings);
        owner.registries.replace(registries);
    }

    /// `TypeCheckService.type_check` of `code` parsed under `path`, with the
    /// annotations `Source.parse` injects under `STEEP_MODULE_CONVENTION`.
    pub fn check<F: Folder + 'static>(
        &mut self,
        code: &[u8],
        path: &str,
        registry: &LiteralMethodRegistry,
        folder: &RefCell<F>,
    ) -> Result<Checked, CheckError> {
        let entry = self.module_self_types_of(path);
        let code = match &entry {
            Some(entry) => crate::module_self_types::inject(code, path, entry),
            None => code.to_vec(),
        };
        self.check_code(code, path, entry, registry, folder, None)
    }

    /// The session over another environment and the sidecars as they are now,
    /// keeping what it read of the project's sources: that says nothing of
    /// the signatures.
    pub fn reload(
        &mut self,
        resolved: Vec<ast::Signature>,
        entries: Entries,
        types: Types,
        stores: Stores,
        module_self_types: ModuleSelfTypes,
    ) -> Result<(), String> {
        let owner = self.cell.borrow_owner();
        let next = Session::over(
            resolved,
            entries,
            types,
            self.implicitly_returns_nil,
            self.underscore_casts,
            stores,
            ConstructorBindingRegistry::new(
                crate::evals_folds::Assumed::default(),
                owner.registry.borrow().tables().element_names.clone(),
            ),
            owner.registry.borrow().emptied(),
            module_self_types,
            self.cwd.clone(),
        )?;
        let kept = next.cell.borrow_owner();
        kept.registry.swap(&owner.registry);
        kept.bindings.swap(&owner.bindings);
        kept.registries.swap(&owner.registries);
        *self = next;
        Ok(())
    }

    /// `TypeCheckService#validate_signature` of each signature file in
    /// `paths`, in one list.
    pub fn validate(&mut self, paths: &[String]) -> Vec<Problem> {
        self.cell.with_dependent_mut(|owner, checker| {
            let resolved: Vec<&ast::Signature> = owner.resolved.iter().collect();
            let wanted: HashSet<&str> = paths.iter().map(String::as_str).collect();
            let own: Vec<usize> = (0..resolved.len())
                .filter(|&at| {
                    let buffer = resolved[at].spans.buffer.as_deref();
                    buffer.is_some_and(|buffer| wanted.contains(buffer))
                })
                .collect();
            checker
                .builder
                .with_fresh_caches(|builder| {
                    crate::signature_validation::validate(&resolved, &own, builder)
                })
                .into_iter()
                .flatten()
                .collect()
        })
    }

    /// `TypeCheckService#typecheck_source` of the file at `path`, relative to
    /// the project, holding `source`.
    pub fn report<F: Folder + 'static>(
        &mut self,
        source: &[u8],
        path: &str,
        registry: &LiteralMethodRegistry,
        folder: &RefCell<F>,
    ) -> Result<Report, String> {
        let entry = self.module_self_types_of(path);
        let erb_convention = std::env::var_os("STEEP_ERB_CONVENTION").is_some();
        let checked = reported::parsed_code(source.to_vec(), path, erb_convention, entry.as_ref())
            .map_err(CheckError::Unparsed)
            .and_then(|code| self.check_code(code, path, entry, registry, folder, None));
        let mut calls = None;
        let mut definitions = Vec::new();
        let (code, located) = match checked {
            Ok(checked) => {
                let (located, unlocated) =
                    reported::of_checked(&checked.typing, &checked._parsed, &checked.code);
                if let Some(class) = unlocated.first() {
                    return Err(format!("{path}: {class} has no location"));
                }
                calls = Some(checked.typing.call_counts());
                definitions = definition_ranges(&checked);
                (checked.code, located)
            }
            Err(CheckError::Unparsed(unparsed)) => {
                let diagnostic = unparsed
                    .diagnostic(path)
                    .ok_or_else(|| format!("{path}: {}", unparsed.error))?;
                (unparsed.code, vec![diagnostic])
            }
            Err(CheckError::Failed(message)) => return Err(format!("{path}: {message}")),
        };
        let diagnostics = located
            .into_iter()
            .map(|diagnostic| Diagnostic {
                class: diagnostic.class,
                range: reported::lsp_range(&code, diagnostic.range),
                message: diagnostic.item,
            })
            .collect();
        Ok(Report {
            diagnostics,
            calls,
            definitions,
        })
    }

    /// The sidecar's entry `Source.parse` applies to `path`.
    fn module_self_types_of(&self, path: &str) -> Option<crate::postconditions::Raw> {
        std::env::var_os("STEEP_MODULE_CONVENTION")
            .filter(|_| path.ends_with(".rb"))
            .and_then(|_| self.module_self_types.entry_for(path, &self.cwd))
            .cloned()
    }

    /// Checks `code` parsed under `path`, its definitions known by the path
    /// from the root; with `cursor`, a line from 1 and a column in
    /// characters, only what the code around it needs.
    #[allow(clippy::too_many_arguments)]
    fn check_code<F: Folder + 'static>(
        &mut self,
        code: Vec<u8>,
        path: &str,
        entry: Option<crate::postconditions::Raw>,
        registry: &LiteralMethodRegistry,
        folder: &RefCell<F>,
        cursor: Option<(usize, usize)>,
    ) -> Result<Checked, CheckError> {
        let cursor = cursor.map(|at| CharLines::new(&code).offset(at));
        let underscore_casts = self.underscore_casts;
        let source_path = std::path::Path::new(&self.cwd)
            .join(path)
            .to_string_lossy()
            .into_owned();
        self.cell.with_dependent_mut(|owner, checker| {
            let Checker {
                builder,
                resolver,
                descendants,
                reader,
            } = checker;
            let factory = &mut builder.factory;
            let parsed = source::parse(&code, path, factory).and_then(|mut parsed| {
                if let Some(entry) = &entry {
                    source::attach_scope_annotations(&mut parsed, &code, entry, factory)?;
                }
                if let Some(cursor) = cursor {
                    parsed = parsed.without_unrelated_defs(&code, cursor);
                }
                Ok(parsed)
            });
            let parsed = match parsed {
                Ok(parsed) => Box::new(parsed),
                Err(error) => return Err(CheckError::Unparsed(Unparsed { error, code })),
            };
            let nothing = Tree {
                kind: "begin",
                children: Vec::new(),
                loc: None,
            };
            let tree = match parsed.node.as_ref() {
                Some(tree) => tree,
                None if cursor.is_some() => &nothing,
                None => {
                    return Ok(Checked {
                        code,
                        _parsed: parsed,
                        typing: Typing::default(),
                    })
                }
            };
            let resolver = resolver
                .as_ref()
                .map_err(|error| CheckError::Failed(error.clone()))?;
            let typing = RefCell::new(Typing::default());
            typing.borrow_mut().cursor = cursor;
            let result = {
                let file = FileSource::of_parsed(tree, &parsed, &code, source_path, entry);
                let registries = owner.registries.borrow();
                builder.reset_check_cache();
                builder.push_bounds(0, Vec::new());
                let mut construction = Construction {
                    builder,
                    resolver,
                    folder,
                    registry,
                    bindings: &owner.bindings,
                    descendants,
                    postconditions: &owner.stores.postconditions,
                    specializations: reader,
                    contracts: &owner.stores.contracts,
                    registries: &registries,
                    callbacks: &owner.stores.callbacks,
                    source: &file,
                    typing: &typing,
                    underscore_casts,
                };
                let result = construction
                    .file_context(tree, path)
                    .and_then(|(context, unknown)| {
                        if let (Some(name), Some(tree)) = (unknown, parsed.node.as_ref()) {
                            let header = format!("Cannot find the declaration of the annotated self type: `{name}` (checking with `untyped` self)");
                            let note = Note {
                                header: Some(header),
                                ..Note::default()
                            };
                            typing
                                .borrow_mut()
                                .add_noted_error(UNKNOWN_SELF_TYPE, tree, note);
                        }
                        typing
                            .borrow_mut()
                            .set_cursor((0, code.len() as u32), &context);
                        if parsed.node.is_some() {
                            construction.synthesize(&context, tree, None, false)?;
                        }
                        Ok(())
                    });
                construction.builder.pop_bounds(0);
                result
            };
            result.map_err(|e| CheckError::Failed(e.to_string()))?;
            Ok(Checked {
                code,
                _parsed: parsed,
                typing: typing.into_inner(),
            })
        })
    }

    /// Each typed node with a location, in the order first typed, as
    /// `[first_line, column, last_line, last_column]` of its expression the
    /// way the parser gem counts them (lines 1-based, columns in characters).
    pub fn typed_nodes(&mut self, checked: &Checked) -> Vec<TypedNode> {
        let lines = CharLines::new(&checked.code);
        let mut methods = HashMap::default();
        if let Some(tree) = checked._parsed.node.as_ref() {
            enclosing_methods(tree, None, &mut methods);
        }
        self.cell.with_dependent_mut(|_, checker| {
            let steep = &mut checker.builder.factory.steep;
            checked
                .typing
                .each_typing()
                .filter_map(|(node, ty)| {
                    // SAFETY: a typed node is a node of `checked`'s tree or
                    // one its typing keeps.
                    let tree = unsafe { &*node };
                    Some(TypedNode {
                        kind: tree.kind,
                        range: lines.range(tree)?,
                        answer: formatted(steep, ty),
                        name: written_name(tree),
                        method: methods.get(&node).cloned().flatten(),
                    })
                })
                .collect()
        })
    }

    /// The source the check read, with every annotation the conventions
    /// inject in place.
    pub fn code(checked: &Checked) -> String {
        String::from_utf8_lossy(&checked.code).into_owned()
    }

    /// Each node of the source tree the check recorded a call for, with the
    /// methods it resolved to and, for a bare `super`, those of the
    /// `super(...)` it was checked as.
    pub fn calls(checked: &Checked) -> Vec<NodeCall> {
        let lines = CharLines::new(&checked.code);
        let mut found = Vec::new();
        if let Some(tree) = checked._parsed.node.as_ref() {
            node_calls(tree, &checked.typing, &lines, &mut found);
        }
        found
    }

    /// The method a top-level body stands for, from its `@type self_method:`
    /// annotation.
    pub fn self_method(&self, checked: &Checked) -> Option<String> {
        let tree = checked._parsed.node.as_ref()?;
        annotations_of(tree, &checked._parsed)
            .remove(&(tree as *const Tree))?
            .into_iter()
            .find_map(|annotation| match annotation {
                Annotation::SelfMethod { method, .. } => Some(method),
                _ => None,
            })
    }

    /// The character ranges of the branches the check found unreachable.
    pub fn unreachable_branches(&self, checked: &Checked) -> Vec<(usize, usize)> {
        let characters = |offset: u32| {
            String::from_utf8_lossy(&checked.code[..offset as usize])
                .chars()
                .count()
        };
        checked
            .typing
            .errors()
            .into_iter()
            .filter(|(class, _)| *class == "Ruby::UnreachableBranch")
            .filter_map(|(_, node)| {
                // SAFETY: an error's node is a node of `checked`'s tree.
                let range = unsafe { &*node? }.loc.as_ref()?.expression?;
                Some((characters(range.begin), characters(range.end)))
            })
            .collect()
    }

    /// `Postconditions::Inferrer.infer(source, typing, subtyping)`, each
    /// `HashElementWrites#holders`: each method of `class_name` (its
    /// singleton's with `singleton`) whose one body memoizes or answers an
    /// ivar, with that ivar's name.
    pub fn hash_holders(
        &self,
        checked: &Checked,
        class_name: &str,
        singleton: bool,
    ) -> Vec<(String, String)> {
        let bindings = self.cell.borrow_owner().bindings.borrow();
        let Some(scan) = bindings.scan_source(&checked.code, "(holders)") else {
            return Vec::new();
        };
        let methods = if singleton {
            &scan.singleton_methods
        } else {
            &scan.methods
        };
        let Some(methods) = methods.get(class_name.trim_start_matches("::")) else {
            return Vec::new();
        };
        methods
            .iter()
            .filter_map(|(name, bodies)| {
                let [Some(body)] = bodies.as_slice() else {
                    return None;
                };
                let ivar = body.memoizes.as_ref().or(body.returns.as_ref())?;
                Some((
                    name.as_str().to_string(),
                    ivar.as_str().trim_start_matches('@').to_string(),
                ))
            })
            .collect()
    }

    /// `HashMutation.confined?` of every use of `names` the project makes
    /// (in the class's instance methods unless `singleton`), and how many of
    /// them are a `[]=` or `store`.
    pub fn hash_uses(
        &self,
        registry: &LiteralMethodRegistry,
        names: &[String],
        singleton: bool,
    ) -> (bool, usize) {
        let bindings = self.cell.borrow_owner().bindings.borrow();
        let uses: Vec<&crate::constructor_bindings::Use> = names
            .iter()
            .flat_map(|name| {
                if singleton {
                    bindings.uses_of(name)
                } else {
                    bindings.instance_uses_of(name)
                }
            })
            .collect();
        let stores = uses
            .iter()
            .filter(|usage| {
                matches!(
                    usage.called.as_ref().map(|c| c.as_str()),
                    Some("[]=" | "store")
                )
            })
            .count();
        (crate::held_records::confined(registry, &uses), stores)
    }

    /// entry with the facts rbs_infer reads off it and its types as text.
    pub fn postcondition_entries(&mut self, checked: &Checked) -> Vec<PostconditionEntry> {
        let Some(tree) = checked._parsed.node.as_ref() else {
            return Vec::new();
        };
        let underscore_casts = self.underscore_casts;
        self.cell.with_dependent_mut(|_, checker| {
            let inferred = crate::postcondition_inference::Inferrer::new(
                &mut checker.builder,
                &checked.typing,
                tree,
                underscore_casts,
            )
            .infer(tree);
            let steep = &checker.builder.factory.steep;
            let texts = |pairs: &[(String, TypeId)]| -> Vec<(String, String)> {
                pairs
                    .iter()
                    .map(|(name, ty)| (name.clone(), crate::type_text::to_s(steep, *ty)))
                    .collect()
            };
            inferred
                .iter()
                .map(|entry| PostconditionEntry {
                    class_name: entry.class_name.clone(),
                    method_name: entry.method_name.clone(),
                    singleton: entry.singleton,
                    when_true_ivars: texts(&entry.when_true_ivars),
                    when_true_methods: texts(&entry.when_true_methods),
                })
                .collect()
        })
    }

    /// rbs_infer's `ReturnTypeAnalyzer#method_return_types_by_kind`, as the
    /// types it reads: what each `def`'s body returns, and the block a body
    /// ending on `map`/`collect` reads instead.
    pub fn method_returns(&mut self, checked: &Checked) -> Result<Vec<MethodReturn>, String> {
        use crate::method_returns::*;
        let Some(tree) = checked._parsed.node.as_ref() else {
            return Ok(Vec::new());
        };
        let mut singleton_defs = HashSet::default();
        singleton_class_defs(tree, false, &mut singleton_defs);
        let mut owners = HashMap::default();
        def_owners(tree, &[], &mut owners);
        let diagnostics = checked.typing.diagnostics();
        let unreachable: HashSet<*const Tree> = diagnostics
            .iter()
            .filter(|e| {
                matches!(
                    e.class,
                    "Ruby::UnreachableBranch" | "Ruby::UnreachableValueBranch"
                )
            })
            .filter_map(|e| e.node)
            .collect();
        let mismatches: HashMap<*const Tree, Option<TypeId>> = diagnostics
            .iter()
            .filter(|e| e.class == "Ruby::BlockBodyTypeMismatch")
            .filter_map(|e| Some((e.node?, e.note.as_ref().and_then(|note| note.actual))))
            .collect();
        let mut keys: HashMap<*const Tree, String> = HashMap::default();
        for (key, node) in
            crate::collector::definitions(tree, &annotations_of(tree, &checked._parsed))
        {
            keys.entry(node).or_insert(key);
        }
        let typing = &checked.typing;
        self.cell.with_dependent_mut(|_, checker| {
            let mut found = Vec::new();
            for (node, _) in typing.each_typing() {
                // SAFETY: a typed node is a node of `checked`'s tree or one
                // its typing keeps.
                let def = unsafe { &*node };
                if def.kind != "def" && def.kind != "defs" {
                    continue;
                }
                let (Some(name), body) = name_and_body(def) else {
                    continue;
                };
                let mut row = MethodReturn {
                    singleton: def.kind == "defs" || singleton_defs.contains(&node),
                    owner: owners.get(&node).cloned().unwrap_or_default(),
                    name,
                    answer: None,
                    block_mismatch: None,
                    block_body: None,
                };
                let Some(body) = body else {
                    found.push(row);
                    continue;
                };
                let answered = match keys.get(&node) {
                    Some(key) => checker
                        .reader
                        .declaration_type(key, &mut checker.builder.factory)?
                        .is_some(),
                    None => false,
                };
                let any = checker
                    .builder
                    .factory
                    .steep
                    .base(checker.builder.factory.steep.k.any);
                let type_of = |node: &Tree| typing.type_of(node);
                let body_type = if answered {
                    type_of(body).unwrap_or(any)
                } else {
                    let mut returns = Vec::new();
                    each_return(body, &unreachable, &mut returns);
                    let mut types = vec![type_of(body).unwrap_or(any)];
                    types.extend(returns.into_iter().flatten().filter_map(type_of));
                    if types.len() == 1 {
                        types[0]
                    } else {
                        checker.builder.factory.steep.union(&types)
                    }
                };
                let steep = &mut checker.builder.factory.steep;
                row.answer = Some(formatted(steep, body_type));
                if let Some((block, last)) = ending_block_generic(body) {
                    row.block_mismatch = mismatches
                        .get(&(block as *const Tree))
                        .copied()
                        .flatten()
                        .map(|actual| formatted(steep, actual));
                    row.block_body = last.and_then(type_of).map(|ty| formatted(steep, ty));
                }
                found.push(row);
            }
            Ok(found)
        })
    }

    pub fn relation(
        &mut self,
        relation: crate::type_relations::Relation,
        declared: &str,
        value: &str,
    ) -> Result<Option<bool>, String> {
        self.cell.with_dependent_mut(|_, checker| {
            crate::type_relations::relation(&mut checker.builder, relation, declared, value)
        })
    }

    pub fn stores(&self) -> &Stores {
        &self.cell.borrow_owner().stores
    }

    /// rbs_infer's `CallSelves.types`: the `self` handed to a call, as a
    /// receiver or inside a value it is given, typed as the `self` the call
    /// was made on, or as the union of the selves its method is recorded
    /// running on where those do not include it.
    pub fn call_self_types(
        &mut self,
        checked: &Checked,
    ) -> Result<Vec<([usize; 4], Formatted)>, String> {
        let Some(tree) = checked._parsed.node.as_ref() else {
            return Ok(Vec::new());
        };
        let lines = CharLines::new(&checked.code);
        let keys: HashMap<*const Tree, String> =
            crate::collector::definitions(tree, &annotations_of(tree, &checked._parsed))
                .into_iter()
                .map(|(key, node)| (node, key))
                .collect();
        self.cell.with_dependent_mut(|_, checker| {
            let mut walk = CallSelves {
                typing: &checked.typing,
                keys: &keys,
                reader: &checker.reader,
                factory: &mut checker.builder.factory,
                found: Vec::new(),
            };
            walk.walk(tree, None)?;
            let found = std::mem::take(&mut walk.found);
            let steep = &mut checker.builder.factory.steep;
            Ok(found
                .into_iter()
                .filter_map(|(node, ty)| {
                    // SAFETY: a node of `checked`'s tree.
                    let range = lines.range(unsafe { &*node })?;
                    Some((range, formatted(steep, ty)))
                })
                .collect())
        })
    }
}

struct CallSelves<'w, 'f> {
    typing: &'w Typing,
    keys: &'w HashMap<*const Tree, String>,
    reader: &'w crate::specializations::Reader<'f>,
    factory: &'w mut Factory<'f>,
    found: Vec<(*const Tree, TypeId)>,
}

const VALUE_WRAPPERS: [&str; 8] = [
    "hash",
    "kwargs",
    "pair",
    "array",
    "splat",
    "kwsplat",
    "block_pass",
    "begin",
];

impl CallSelves<'_, '_> {
    fn walk(&mut self, node: &Tree, called_on: Option<Vec<TypeId>>) -> Result<(), String> {
        let mut called_on = called_on;
        if matches!(node.kind, "def" | "defs") {
            called_on = match self.keys.get(&(node as *const Tree)) {
                Some(key) => self
                    .reader
                    .selves(key, self.factory)
                    .map_err(|e| e.to_string())?,
                None => None,
            };
        }
        if matches!(node.kind, "send" | "csend") {
            if let Some(ty) = self.self_type(node, called_on.as_deref()) {
                let receiver = node.children.iter().take(1);
                for value in receiver.chain(node.children.iter().skip(2)) {
                    if let Child::Node(value) = value {
                        each_self(value, &mut |found| self.found.push((found, ty)));
                    }
                }
            }
        }
        for child in &node.children {
            if let Child::Node(child) = child {
                self.walk(child, called_on.clone())?;
            }
        }
        Ok(())
    }

    fn self_type(&mut self, node: &Tree, called_on: Option<&[TypeId]>) -> Option<TypeId> {
        let ty = self.typing.facts_of(node)?.self_type;
        let steep = &mut self.factory.steep;
        match called_on {
            Some(selves) if !selves.iter().any(|&known| steep.same(known, ty)) => {
                Some(steep.union(selves))
            }
            _ => Some(ty),
        }
    }
}

fn each_self(node: &Tree, found: &mut impl FnMut(*const Tree)) {
    if node.kind == "self" {
        return found(node);
    }
    if VALUE_WRAPPERS.contains(&node.kind) {
        for child in &node.children {
            if let Child::Node(child) = child {
                each_self(child, found);
            }
        }
    }
}

/// `TypeFormatter.format_type` up to the text it rewrites: a `Logic::*`
/// type, a tuple's elements, or `rbs_writable` with free type variables
/// erased, as text.
pub fn formatted(steep: &mut Steep, ty: TypeId) -> Formatted {
    if steep.is_logic(ty) {
        return Formatted::Logic;
    }
    let ty = crate::specializations_runner::rbs_writable(steep, ty);
    if steep.kind(ty) == steep.k.tuple {
        let elements = steep.kids(ty).to_vec();
        return Formatted::Tuple(elements.into_iter().map(|e| formatted(steep, e)).collect());
    }
    let ty = erase_type_variables(steep, ty);
    Formatted::Text(crate::type_text::to_s(steep, ty))
}

fn erase_type_variables(steep: &mut Steep, ty: TypeId) -> TypeId {
    let mut names = Vec::new();
    variables(steep, ty, &mut names);
    if names.is_empty() {
        return ty;
    }
    let any = steep.base(steep.k.any);
    let mut subst = Subst::default();
    for name in names {
        subst.add(name, any);
    }
    steep.subst(ty, &subst)
}

/// Every type variable named under `ty`. `Steep::subst` leaves a method
/// type's own parameters alone, so the ones it binds need no filtering.
fn variables(steep: &Steep, ty: TypeId, out: &mut Vec<steep_types::Symbol>) {
    if steep.kind(ty) == steep.k.var {
        let name = steep.atom(ty);
        if !out.contains(&name) {
            out.push(name);
        }
        return;
    }
    for &kid in steep.kids(ty) {
        variables(steep, kid, out);
    }
}

fn definition_ranges(checked: &Checked) -> Vec<(String, LspRange)> {
    checked
        .typing
        .definitions()
        .filter_map(|(name, node)| {
            // SAFETY: a definition's node is a node of `checked`'s tree or
            // one its typing keeps.
            let node = unsafe { &*node };
            let map = node.loc.as_ref()?;
            let range = match node.kind {
                "const" => map.expression?,
                "casgn" => match node.node(0) {
                    Some(parent) => parent.loc.as_ref()?.expression?.join(map.get("name")?),
                    None => map.get("name")?,
                },
                _ => map.get("name")?,
            };
            let range = reported::lsp_range(&checked.code, (range.begin, range.end));
            Some((name.to_string(), range))
        })
        .collect()
}

/// What a `def`'s body returns, as rbs_infer's `ReturnTypeAnalyzer`
/// reads it.
pub struct MethodReturn {
    pub singleton: bool,
    /// The module path the `def` is written in, "" at the top level.
    pub owner: String,
    pub name: String,
    /// `None` for a `def` with no body.
    pub answer: Option<Formatted>,
    /// The `actual` of a `BlockBodyTypeMismatch` on the `map`/`collect`
    /// block the body ends on.
    pub block_mismatch: Option<Formatted>,
    /// The type of that block's last expression.
    pub block_body: Option<Formatted>,
}

/// A node the typing typed, as rbs_infer's bridge reads it.
pub struct TypedNode {
    pub kind: &'static str,
    pub range: [usize; 4],
    pub answer: Formatted,
    /// The variable or constant an assignment, parameter or read names.
    pub name: Option<String>,
    /// The `def` the node is in, found in the source tree.
    pub method: Option<String>,
}

fn written_name(node: &Tree) -> Option<String> {
    let index = match node.kind {
        "lvasgn" | "lvar" | "procarg0" | "arg" => 0,
        "casgn" => 1,
        _ => return None,
    };
    match node.children.get(index) {
        Some(Child::Sym(name)) => Some(String::from_utf8_lossy(name).into_owned()),
        _ => None,
    }
}

/// What rbs_infer's predicate markers read off an `InferredEntry`.
pub struct PostconditionEntry {
    pub class_name: String,
    pub method_name: String,
    pub singleton: bool,
    pub when_true_ivars: Vec<(String, String)>,
    pub when_true_methods: Vec<(String, String)>,
}

/// A call `Session::calls` reports: `decls` is `None` where the node
/// has no call, empty where its call resolved to no method.
pub struct NodeCall {
    pub kind: &'static str,
    pub range: [usize; 4],
    pub decls: Option<Vec<CallDecl>>,
    pub super_decls: Option<Vec<CallDecl>>,
}

/// A method a call resolved to, as `Type#name` or `Type.name`, and where
/// its method type is written.
pub struct CallDecl {
    pub name: String,
    pub location: Option<(String, u32, u32)>,
}

fn node_calls(node: &Tree, typing: &Typing, lines: &CharLines, found: &mut Vec<NodeCall>) {
    let decls = typing.call_of(node).map(call_decls);
    let super_decls = typing
        .explicit_super_of(node)
        .and_then(|explicit| typing.call_of(explicit))
        .map(call_decls);
    if decls.is_some() || super_decls.is_some() {
        if let Some(range) = lines.range(node) {
            found.push(NodeCall {
                kind: node.kind,
                range,
                decls,
                super_decls,
            });
        }
    }
    for child in &node.children {
        if let Child::Node(child) = child {
            node_calls(child, typing, lines, found);
        }
    }
}

fn call_decls(call: &CallRecord) -> Vec<CallDecl> {
    if !matches!(call.kind, CallKind::Typed | CallKind::Error) {
        return Vec::new();
    }
    decls(&call.decl_names, &call.decl_locations)
}

fn decls(
    names: &[String],
    locations: &[Option<crate::construction::DeclLocation>],
) -> Vec<CallDecl> {
    names
        .iter()
        .zip(locations)
        .map(|(name, location)| CallDecl {
            name: name.clone(),
            location: location
                .as_ref()
                .map(|(buffer, (line, column))| (buffer.to_string(), *line, *column)),
        })
        .collect()
}

fn enclosing_methods(
    node: &Tree,
    method: Option<&String>,
    found: &mut HashMap<*const Tree, Option<String>>,
) {
    let name_index = match node.kind {
        "def" => Some(0),
        "defs" => Some(1),
        _ => None,
    };
    let own = name_index.and_then(|index| match node.children.get(index) {
        Some(Child::Sym(name)) => Some(String::from_utf8_lossy(name).into_owned()),
        _ => None,
    });
    let method = own.as_ref().or(method);
    found
        .entry(node as *const Tree)
        .or_insert_with(|| method.cloned());
    for child in &node.children {
        if let Child::Node(child) = child {
            enclosing_methods(child, method, found);
        }
    }
}

/// The line and column of each byte offset, as the parser gem's buffer
/// counts them: lines from 1, columns in characters.
struct CharLines<'c> {
    code: &'c [u8],
    starts: Vec<u32>,
}

impl CharLines<'_> {
    fn new(code: &[u8]) -> CharLines<'_> {
        let mut starts = vec![0];
        for (offset, &byte) in code.iter().enumerate() {
            if byte == b'\n' {
                starts.push(offset as u32 + 1);
            }
        }
        CharLines { code, starts }
    }

    fn position(&self, offset: u32) -> (usize, usize) {
        let line = self.starts.partition_point(|&start| start <= offset) - 1;
        let start = self.starts[line] as usize;
        let column = String::from_utf8_lossy(&self.code[start..offset as usize])
            .chars()
            .count();
        (line + 1, column)
    }

    /// The offset at a line and a column, as `position` counts them, or the
    /// closest one there is.
    fn offset(&self, (line, column): (usize, usize)) -> u32 {
        let Some(&start) = self.starts.get(line.saturating_sub(1)) else {
            return self.code.len() as u32;
        };
        let text = String::from_utf8_lossy(&self.code[start as usize..]);
        let before: usize = text
            .chars()
            .take(column)
            .take_while(|&c| c != '\n')
            .map(char::len_utf8)
            .sum();
        start + before as u32
    }

    fn range(&self, node: &Tree) -> Option<[usize; 4]> {
        let range = node.loc.as_ref()?.expression?;
        let (first_line, column) = self.position(range.begin);
        let (last_line, last_column) = self.position(range.end);
        Some([first_line, column, last_line, last_column])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const BOX_RBS: &str = "class Box\n  def count: () -> Integer\n  def label: () -> String\n  def self.make: () -> Box\n  def empty: () -> nil\n  def sizes: () -> Array[Integer]\nend\n";

    const BOX: &str = "class Box\n  def count = 1 + 2\n  def label\n    return \"none\" if count > 1\n    count.to_s\n  end\n  def self.make = new\n  def empty; end\n  def sizes = [\"a\"].map { |s| s.size }\nend\n";

    fn box_returns() -> Vec<MethodReturn> {
        let mut test = crate::test_session::TestSession::new(BOX_RBS, &[("box.rb", BOX)]);
        let checked = test.check("box.rb", BOX);
        test.session.method_returns(&checked).unwrap()
    }

    fn returned<'r>(returns: &'r [MethodReturn], name: &str) -> &'r MethodReturn {
        returns.iter().find(|r| r.name == name).unwrap()
    }

    fn text(value: &str) -> Option<Formatted> {
        Some(Formatted::Text(value.to_string()))
    }

    #[test]
    fn method_returns_answer_what_each_body_returns() {
        let returns = box_returns();
        assert_eq!(returned(&returns, "count").answer, text("::Integer"));
        assert_eq!(returned(&returns, "count").owner, "Box");
        assert!(!returned(&returns, "count").singleton);
    }

    #[test]
    fn method_returns_join_an_early_return_with_the_last_expression() {
        let returns = box_returns();
        assert_eq!(
            returned(&returns, "label").answer,
            text("(::String | \"none\")")
        );
    }

    #[test]
    fn method_returns_mark_a_singleton_def() {
        let returns = box_returns();
        let make = returned(&returns, "make");
        assert!(make.singleton);
        assert_eq!(make.answer, text("::Box"));
    }

    #[test]
    fn method_returns_answer_nothing_for_an_empty_body() {
        assert_eq!(returned(&box_returns(), "empty").answer, None);
    }

    #[test]
    fn method_returns_read_the_block_a_body_ends_on() {
        let returns = box_returns();
        let sizes = returned(&returns, "sizes");
        assert_eq!(sizes.answer, text("::Array[::Integer]"));
        assert_eq!(sizes.block_body, text("::Integer"));
        assert_eq!(sizes.block_mismatch, None);
    }

    #[test]
    fn method_returns_record_the_body_a_block_was_rejected_for() {
        let rbs = "class Array[unchecked out E]\n  def collect: () { (E) -> Integer } -> Array[Integer]\nend\nclass Box\n  def names: () -> Array[Integer]\nend\n";
        let source = "class Box\n  def names = [1].collect { |n| n.to_s }\nend\n";
        let mut test = crate::test_session::TestSession::new(rbs, &[("box.rb", source)]);
        let checked = test.check("box.rb", source);
        let returns = test.session.method_returns(&checked).unwrap();
        let names = returned(&returns, "names");
        assert_eq!(names.block_mismatch, text("::String"));
        assert_eq!(names.block_body, text("::String"));
    }

    #[test]
    fn method_returns_type_a_super_called_with_a_block() {
        let rbs = "class Base\n  def rows: () { (Integer) -> untyped } -> Integer\n  def named: (Integer) { (String) -> Symbol } -> String\nend\nclass Kid < Base\n  def rows: () { (Integer) -> untyped } -> Integer\n  def named: (Integer) { (String) -> Symbol } -> String\nend\n";
        let source = "class Kid < Base\n  def rows\n    super { |row| row }\n  end\n\n  def named(count)\n    super(count) { |name| name.to_sym }\n  end\nend\n";
        let mut test = crate::test_session::TestSession::new(rbs, &[]);
        let checked = test.check("kid.rb", source);
        let returns = test.session.method_returns(&checked).unwrap();

        assert_eq!(returned(&returns, "rows").answer, text("::Integer"));
        assert_eq!(returned(&returns, "named").answer, text("::String"));
    }

    const KID_RBS: &str = "class Base\n  def greet: (Integer) -> String\nend\nclass Kid < Base\n  def greet: (Integer) -> String\n  def pick: (Integer) -> Integer\n          | (String) -> String\nend\n";

    const KID: &str = "class Kid < Base\n  def greet(n)\n    super\n  end\n\n  def go = pick(:s)\n  def size = greet(1).size\nend\n";

    fn kid_calls() -> Vec<NodeCall> {
        let mut test = crate::test_session::TestSession::new(KID_RBS, &[]);
        Session::calls(&test.check("kid.rb", KID))
    }

    fn call_at(calls: &[NodeCall], range: [usize; 4]) -> &NodeCall {
        calls.iter().find(|call| call.range == range).unwrap()
    }

    /// A decl's name, and the file, line and column its type is written at.
    type Named<'d> = (&'d str, Option<(&'d str, u32, u32)>);

    fn decl_names(decls: &Option<Vec<CallDecl>>) -> Option<Vec<Named<'_>>> {
        decls.as_ref().map(|decls| {
            decls
                .iter()
                .map(|decl| {
                    let location = decl
                        .location
                        .as_ref()
                        .map(|(file, line, column)| (file.as_str(), *line, *column));
                    (decl.name.as_str(), location)
                })
                .collect()
        })
    }

    #[test]
    fn code_is_the_source_checked() {
        let mut test = crate::test_session::TestSession::new(KID_RBS, &[]);
        assert_eq!(Session::code(&test.check("kid.rb", KID)), KID);
    }

    #[test]
    fn calls_name_the_method_a_send_resolved_to_and_where_its_type_is_written() {
        let calls = kid_calls();
        assert_eq!(
            decl_names(&call_at(&calls, [7, 13, 7, 21]).decls),
            Some(vec![("::Kid#greet", Some(("test.rbs", 5, 13)))])
        );
        assert_eq!(
            decl_names(&call_at(&calls, [7, 13, 7, 26]).decls),
            Some(vec![("::String#size", Some(("core.rbs", 24, 12)))])
        );
    }

    #[test]
    fn calls_name_every_overload_of_a_call_none_of_them_accepts() {
        assert_eq!(
            decl_names(&call_at(&kid_calls(), [6, 11, 6, 19]).decls),
            Some(vec![
                ("::Kid#pick", Some(("test.rbs", 6, 12))),
                ("::Kid#pick", Some(("test.rbs", 7, 12))),
            ])
        );
    }

    #[test]
    fn calls_read_a_bare_super_through_the_super_it_was_checked_as() {
        let calls = kid_calls();
        let zsuper = call_at(&calls, [3, 4, 3, 9]);
        assert_eq!(zsuper.kind, "zsuper");
        assert_eq!(zsuper.decls.as_ref().map(Vec::len), None);
        assert_eq!(
            decl_names(&zsuper.super_decls),
            Some(vec![("::Base#greet", Some(("test.rbs", 2, 13)))])
        );
    }

    const POST_RBS: &str = "class Post\n  @title: String?\n  def title: () -> String?\n  def titled?: () -> bool\n  def named?: () -> bool\n  def title=: (String?) -> String?\n  def self.ready?: () -> bool\nend\n";

    const POST: &str = "class Post\n  attr_reader :title\n  def titled? = !@title.nil?\n  def named? = !title.nil?\n  def title=(value)\n    @title = value\n  end\n  def self.ready? = true\nend\n";

    fn post_entries() -> Vec<PostconditionEntry> {
        let mut test = crate::test_session::TestSession::new(POST_RBS, &[]);
        let checked = test.check("post.rb", POST);
        test.session.postcondition_entries(&checked)
    }

    fn entry<'e>(entries: &'e [PostconditionEntry], method: &str) -> &'e PostconditionEntry {
        entries.iter().find(|e| e.method_name == method).unwrap()
    }

    fn pairs(name: &str, ty: &str) -> Vec<(String, String)> {
        vec![(name.to_string(), ty.to_string())]
    }

    #[test]
    fn postcondition_entries_list_what_steeps_ruby_inferrer_lists() {
        let entries = post_entries();
        let methods: Vec<(&str, bool)> = entries
            .iter()
            .map(|e| (e.method_name.as_str(), e.singleton))
            .collect();
        assert_eq!(
            methods,
            vec![("titled?", false), ("named?", false), ("title=", false)]
        );
    }

    #[test]
    fn postcondition_entries_narrow_an_ivar_a_predicate_tests() {
        let entries = post_entries();
        let titled = entry(&entries, "titled?");
        assert_eq!(titled.class_name, "Post");
        assert_eq!(titled.when_true_ivars, pairs("@title", "::String"));
        assert!(titled.when_true_methods.is_empty());
    }

    #[test]
    fn postcondition_entries_narrow_a_reader_a_predicate_tests() {
        let entries = post_entries();
        let named = entry(&entries, "named?");
        assert!(named.when_true_ivars.is_empty());
        assert_eq!(named.when_true_methods, pairs("title", "::String"));
    }

    const REGISTRY_RBS: &str = "class Registry\n  def self.entries: () -> Hash[untyped, untyped]\n  def self.add: () -> untyped\n  def get: (untyped) -> untyped\n  def add: () -> untyped\nend\n";

    const MEMO: &str = "class Registry\n  def self.entries\n    @entries ||= {}\n  end\n\n  def self.add\n    entries[:a] = 1\n    entries.store(\"b\", 2.0)\n  end\nend\n";

    const MERGED: &str = "class Registry\n  def self.entries\n    @entries ||= {}\n  end\n\n  def self.add\n    entries[:a] = 1\n    entries.merge!(b: \"s\")\n  end\nend\n";

    const INSTANCE: &str = "class Registry\n  def initialize\n    @entries = {}\n  end\n\n  def get(name) = @entries[name]\n  def add = @entries[:a] = 1\nend\n";

    /// `hash_holders` of `Registry`, and `hash_uses` of `@entries` and its
    /// holders, for `source` as the whole corpus.
    fn hash_answers(source: &str, singleton: bool) -> (Vec<(String, String)>, (bool, usize)) {
        let mut test =
            crate::test_session::TestSession::new(REGISTRY_RBS, &[("registry.rb", source)]);
        let checked = test.check("registry.rb", source);
        let holders = test.session.hash_holders(&checked, "::Registry", singleton);
        let mut names = vec!["@entries".to_string()];
        names.extend(holders.iter().map(|(name, _)| name.clone()));
        let uses = test.session.hash_uses(&test.registry, &names, singleton);
        (holders, uses)
    }

    fn holder(name: &str, ivar: &str) -> Vec<(String, String)> {
        vec![(name.to_string(), ivar.to_string())]
    }

    #[test]
    fn hash_answers_confine_a_memo_only_read_and_stored_into() {
        assert_eq!(
            hash_answers(MEMO, true),
            (holder("entries", "entries"), (true, 2))
        );
    }

    #[test]
    fn hash_answers_do_not_confine_a_memo_merged_into() {
        assert_eq!(
            hash_answers(MERGED, true),
            (holder("entries", "entries"), (false, 1))
        );
    }

    #[test]
    fn hash_answers_read_an_instance_hash_through_the_instance_methods() {
        assert_eq!(hash_answers(INSTANCE, false), (vec![], (true, 1)));
    }

    fn report(signatures: &str, source: &str) -> Report {
        let mut test = crate::test_session::TestSession::new(signatures, &[("box.rb", source)]);
        test.session
            .report(
                source.as_bytes(),
                "box.rb",
                &test.registry,
                &RefCell::new(crate::literal::NoFolding),
            )
            .unwrap()
    }

    #[test]
    fn report_places_each_constant_and_method_the_file_defines() {
        let signatures = "class Box\n  def count: () -> Integer\n  def self.make: () -> Box\nend\nBox::MAX: Integer\n";
        let source = "class Box\n  def count = 1\n  def self.make = new\nend\nBox::MAX = 3\n";

        assert_eq!(
            report(signatures, source).definitions,
            [
                ("::Box".to_string(), ((0, 6), (0, 9))),
                ("::Box#count".to_string(), ((1, 6), (1, 11))),
                ("::Box.make".to_string(), ((2, 11), (2, 15))),
                ("::Box::MAX".to_string(), ((4, 0), (4, 8))),
            ]
        );
    }

    #[test]
    fn report_counts_typed_untyped_and_wrong_calls() {
        let signatures = "class Object\n  def any: () -> untyped\nend\n";
        let source = "1.to_s\nany.size\n1.missing\n";

        assert_eq!(
            report(signatures, source).calls,
            Some(CallCounts {
                typed: 2,
                untyped: 1,
                errors: 1
            })
        );
    }

    #[test]
    fn a_keyword_block_parameter_does_not_keep_a_file_from_being_checked() {
        let report = report("", "[1].map { |k:| 1.missing }\n");
        let classes: Vec<&str> = report.diagnostics.iter().map(|d| d.class).collect();

        assert_eq!(classes, ["Ruby::NoMethod"]);
    }

    #[test]
    fn positions_count_characters_from_line_one() {
        let lines = CharLines::new("aé\nbc".as_bytes());

        assert_eq!(lines.position(0), (1, 0));
        assert_eq!(lines.position(3), (1, 2));
        assert_eq!(lines.position(4), (2, 0));
        assert_eq!(lines.position(6), (2, 2));
    }
}
