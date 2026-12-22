//! `steep check` of the project in the current directory, from the
//! manifest `scripts/steep_project.rb` wrote for it: every source file
//! checked from its top level against the sidecars as they are on disk, and
//! the diagnostics its target reports at the default severity level
//! (`warning`), as `--save-expectations` records them.
//!
//! usage: steep_check <manifest> <out.tsv>
//! out.tsv lines, one per diagnostic, in `Expectations#to_yaml` order:
//! `<path> <start line> <start character> <end line> <end character>
//! <SEVERITY> <code> <message>`, tab separated, lines 1-based, the message
//! with `\` and newlines escaped.
//!
//! With `POSTCONDITION_ENTRIES=<path>`, also writes there what the
//! postconditions Runner reads of each file; with
//! `POSTCONDITIONS_SIDECAR=<path>` and `CONTRACTS_SIDECAR=<path>`, the
//! sidecars its Runner and `Contracts::Runner` write. With
//! `SPECIALIZATIONS_TRACE=<path>`, also runs `Specializations::Runner` and
//! appends there each check it makes and what each generation settles on,
//! as `scripts/steep_specializations_trace.rb` traces the Ruby one; with
//! `SPECIALIZATIONS_SIDECAR=<path>`, writes there the sidecar it leaves, and
//! with `DEFINED_METHODS_SIDECAR=<path>` the methods it found defined.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::rc::Rc;
use std::time::Instant;
use steep_types::collections::{HashMap, HashSet};

use steep_check::annotation::Annotation;
use steep_check::builder::Builder as InterfaceBuilder;
use steep_check::check::UNKNOWN_SELF_TYPE;
use steep_check::construction::{Construction, FileSource, Note, Typing};
use steep_check::constructor_bindings::registry::ConstructorBindingRegistry;
use steep_check::constructor_bindings::uses::ElementNames;
use steep_check::contracts;
use steep_check::contracts_runner;
use steep_check::diagnostics;
use steep_check::differential;
use steep_check::factory::Factory;
use steep_check::ignores::{IgnoreRanges, Located};
use steep_check::literal_method_registry::LiteralMethodRegistry;
use steep_check::method_entry_inference;
use steep_check::module_self_types::{self, ModuleSelfTypes};
use steep_check::postcondition_inference;
use steep_check::postconditions_runner;
use steep_check::record::preorder;
use steep_check::reflection::DescendantIndex;
use steep_check::registries::Registries;
use steep_check::signature_validation;
use steep_check::source::{self, Lines};
use steep_check::specializations::Reader as SpecializationsReader;
use steep_check::specializations_runner;
use steep_rbs::ast::{self, Signature};
use steep_rbs::constant_resolver::ConstantResolver;
use steep_rbs::definition::Builder;
use steep_rbs::loading::{self, Problem};
use steep_ruby::RubyFolder;
use steep_syntax::Tree;
use steep_types::Types;

#[derive(Default)]
struct Target {
    name: String,
    underscore_casts: bool,
    implicitly_returns_nil: bool,
    signatures: Vec<String>,
    /// The project's signatures among `signatures`.
    project: HashSet<String>,
    /// The signatures the target validates.
    own: Vec<String>,
    sources: Vec<String>,
    /// `code_diagnostics_config`: `None` where a diagnostic is not reported.
    severities: HashMap<String, Option<String>>,
}

#[derive(Default)]
struct Manifest {
    targets: Vec<Target>,
    registry_sources: Vec<String>,
    literal_sources: Vec<String>,
    folded: HashSet<String>,
    /// No string evals sidecar: the specializations run starts taking every
    /// eval as folded.
    no_folds: bool,
    elements: ElementNames,
    /// Each ERB template's Ruby, as Herb extracts it.
    erb: HashMap<String, Vec<u8>>,
    /// `STEEP_ERB_CONVENTION` and `STEEP_MODULE_CONVENTION`.
    erb_convention: bool,
    module_convention: bool,
}

fn unhex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).expect("hex"))
        .collect()
}

/// The constructor binding registry and the registries built on it, taking
/// `folded` as the string evals placed in the program.
fn build_bindings(
    manifest: &Manifest,
    folded: steep_check::evals_folds::Assumed,
    postconditions: &steep_check::postconditions::Store,
) -> (RefCell<ConstructorBindingRegistry>, Registries) {
    let mut bindings = ConstructorBindingRegistry::new(folded, manifest.elements.clone());
    bindings.build(&manifest.registry_sources);
    let registries = Registries::build(&manifest.registry_sources, &bindings);
    bindings.set_definitions(
        postconditions.unreached_definitions.clone(),
        postconditions.conditional_definitions.clone(),
    );
    (RefCell::new(bindings), registries)
}

fn read_manifest(text: &str) -> Manifest {
    let mut manifest = Manifest::default();
    for line in text.lines() {
        let (tag, rest) = line.split_once(' ').unwrap_or((line, ""));
        let target = manifest.targets.last_mut();
        match tag {
            "X" if rest == "STEEP_ERB_CONVENTION" => manifest.erb_convention = true,
            "X" if rest == "STEEP_MODULE_CONVENTION" => manifest.module_convention = true,
            "X" => {}
            "T" => {
                let fields: Vec<&str> = rest.split(' ').collect();
                manifest.targets.push(Target {
                    name: fields[0].to_string(),
                    underscore_casts: fields[1] == "1",
                    implicitly_returns_nil: fields[2] == "1",
                    ..Target::default()
                });
            }
            "TS" => target.expect("a target").signatures.push(rest.to_string()),
            "TP" => {
                let target = target.expect("a target");
                target.signatures.push(rest.to_string());
                target.project.insert(rest.to_string());
            }
            "TG" => target.expect("a target").own.push(rest.to_string()),
            "TC" => target.expect("a target").sources.push(rest.to_string()),
            "TD" => {
                let (code, severity) = rest.split_once(' ').expect("a severity");
                let severity = (severity != "-").then(|| severity.to_string());
                target
                    .expect("a target")
                    .severities
                    .insert(code.to_string(), severity);
            }
            "F" => manifest.registry_sources.push(rest.to_string()),
            "RF" => manifest.literal_sources.push(rest.to_string()),
            "BE" => {
                manifest.folded.insert(rest.to_string());
            }
            "BA" => manifest.no_folds = true,
            "BN" => {
                manifest.elements.names.insert(rest.to_string());
            }
            "BR" => {
                manifest.elements.receiver_names.insert(rest.to_string());
            }
            "E" => {
                let (path, hex) = rest.split_once(' ').unwrap_or((rest, ""));
                manifest.erb.insert(path.to_string(), unhex(hex));
            }
            _ => panic!("unknown manifest line: {line}"),
        }
    }
    manifest
}

/// A diagnostic as `Expectations::Diagnostic` holds it.
struct Reported {
    start: (u32, u32),
    end: (u32, u32),
    severity: String,
    code: String,
    message: String,
}

/// `Parser::Source::Range#as_lsp_range` of the character offsets `begin`
/// and `end`, lines 0-based.
fn lsp_range(code: &[u8], begin: u32, end: u32) -> ((u32, u32), (u32, u32)) {
    let text = String::from_utf8_lossy(code);
    let position = |offset: u32| {
        let (mut line, mut column) = (0, 0);
        for c in text.chars().take(offset as usize) {
            if c == '\n' {
                line += 1;
                column = 0;
            } else {
                column += 1;
            }
        }
        (line, column)
    };
    (position(begin), position(end))
}

/// `LSPFormatter#format` of a diagnostic, kept where the target reports it
/// at the default severity level.
fn report(list: &mut Vec<Reported>, target: &Target, code: &[u8], diagnostic: Located<String>) {
    let severity = match target.severities.get(diagnostic.class) {
        Some(Some(severity)) => severity.clone(),
        Some(None) => return,
        None => "error".to_string(),
    };
    if !matches!(severity.as_str(), "error" | "warning") {
        return;
    }
    let (begin, end) = diagnostic.range;
    let (start, end) = lsp_range(
        code,
        diagnostics::char_offset(code, begin),
        diagnostics::char_offset(code, end),
    );
    list.push(Reported {
        start,
        end,
        severity: severity.to_uppercase(),
        code: diagnostic.class.to_string(),
        message: diagnostic.item,
    });
}

/// What `main` shares with each check of a target.
struct Env<'e> {
    manifest: &'e Manifest,
    project_dir: &'e Path,
    cwd: &'e str,
    postconditions: &'e steep_check::postconditions::Store,
    specializations: &'e steep_check::specializations::Store,
    callbacks: &'e steep_check::callbacks::Store,
    module_self_types: &'e ModuleSelfTypes,
    bindings: &'e RefCell<ConstructorBindingRegistry>,
    registries: &'e Registries,
    registry: &'e LiteralMethodRegistry,
    folder: &'e RefCell<RubyFolder>,
    /// Parse under the absolute path, as the Runners do.
    absolute_paths: bool,
    /// `record_branch_envs`, for the postconditions Runner.
    record_branch_envs: bool,
    /// Only the `.rb` sources, as `Contracts::TargetContext` reads.
    rb_only: bool,
    started: Instant,
    loaded: f64,
}

/// A file checked from its top level.
struct Visit<'v, 'a> {
    path: &'v str,
    code: &'v [u8],
    parsed: &'v source::Source,
    builder: &'v mut InterfaceBuilder<'a>,
    typing: &'v Typing,
    tree: &'v Tree,
    file: &'v FileSource<'v>,
    error: Option<String>,
}

/// A target loaded for `Specializations::Runner`: its `.rb` sources, parsed.
struct Loaded<'l, 'a> {
    builder: &'l mut InterfaceBuilder<'a>,
    resolver: &'l RefCell<ConstantResolver>,
    descendants: &'l DescendantIndex,
    files: &'l [(String, FileSource<'l>)],
}

enum Event<'v, 'a> {
    /// The target's signature problems.
    Problems(Vec<Problem>),
    Unparsed {
        path: &'v str,
        code: &'v [u8],
        diagnostic: Option<Located<String>>,
    },
    Checked(Visit<'v, 'a>),
}

/// A source of a target, read and parsed as `Source.parse` reads it.
struct Prepared {
    code: Vec<u8>,
    parsed: Result<source::Source, source::ParseError>,
    entry: Option<steep_check::postconditions::Raw>,
}

fn prepare(env: &Env, path: &str, builder: &mut InterfaceBuilder) -> Prepared {
    let Env {
        manifest,
        project_dir,
        cwd,
        module_self_types,
        absolute_paths,
        ..
    } = *env;
    let mut code = match manifest.erb.get(path) {
        Some(ruby) => ruby.clone(),
        None => fs::read(path).expect("source"),
    };
    if let Some(class) = module_self_types::erb_class(path).filter(|_| manifest.erb_convention) {
        code.extend(format!("\n# @type self_method: {class}#__rbs_infer__body").bytes());
    }
    let entry = path
        .ends_with(".rb")
        .then(|| module_self_types.entry_for(path, cwd))
        .flatten();
    if let Some(entry) = entry {
        code = module_self_types::inject(&code, path, entry);
    }
    // The Runners parse each file under its absolute path.
    let parsed_path = if absolute_paths {
        project_dir.join(path).to_string_lossy().into_owned()
    } else {
        path.to_string()
    };
    let parsed = source::parse(&code, &parsed_path, &mut builder.factory).and_then(|mut parsed| {
        if let Some(entry) = entry {
            source::attach_scope_annotations(&mut parsed, &code, entry, &mut builder.factory)?;
        }
        Ok(parsed)
    });
    Prepared {
        code,
        parsed,
        entry: entry.cloned(),
    }
}

/// The file `FileSource` reads `parsed` as.
fn file_source<'t>(
    env: &Env,
    path: &str,
    tree: &'t Tree,
    parsed: &source::Source,
    code: &'t [u8],
    entry: Option<steep_check::postconditions::Raw>,
) -> FileSource<'t> {
    let mut nodes = Vec::new();
    preorder(tree, &mut nodes);
    let annotations: HashMap<*const Tree, Vec<Annotation>> = parsed
        .mapping
        .iter()
        .filter_map(|(index, located)| {
            let list = located.iter().map(|l| l.annotation.clone()).collect();
            index.map(|i| (nodes[i] as *const Tree, list))
        })
        .collect();
    let mut file = FileSource::new(tree, annotations, code);
    file.path = env.project_dir.join(path).to_string_lossy().into_owned();
    file.module_self_types = entry;
    file
}

/// Loads `target`'s signatures and checks each of its sources against
/// `contracts`, handing each outcome to `visit`.
fn check_target(
    env: &Env,
    target: &Target,
    contracts: &contracts::Store,
    visit: &mut dyn FnMut(Event),
) {
    load_target(env, target, contracts, visit, None);
}

/// `check_target`, or, with `specialize`, the target loaded and handed to
/// it instead of checked.
fn load_target(
    env: &Env,
    target: &Target,
    contracts: &contracts::Store,
    visit: &mut dyn FnMut(Event),
    specialize: Option<&mut dyn FnMut(Loaded)>,
) {
    let Env {
        project_dir,
        postconditions,
        specializations,
        callbacks,
        bindings,
        registries,
        registry,
        folder,
        record_branch_envs,
        rb_only,
        started,
        loaded,
        ..
    } = *env;
    let mut types = Types::new();
    let relative = |path: &str| {
        Path::new(path)
            .strip_prefix(project_dir)
            .map_or_else(|_| path.to_string(), |p| p.to_string_lossy().into_owned())
    };
    let texts: Vec<String> = target
        .signatures
        .iter()
        .map(|path| fs::read_to_string(path).expect("signature"))
        .collect();
    let syntax: Vec<Problem> = target
        .signatures
        .iter()
        .zip(&texts)
        .filter(|(path, _)| target.project.contains(*path))
        .filter_map(|(path, text)| {
            let (location, message) = loading::syntax_error(text, &relative(path))?;
            let buffer: Rc<str> = Rc::from(path.as_str());
            Some(Problem::error(
                Some(&buffer),
                location,
                "RBS::SyntaxError",
                message,
            ))
        })
        .collect();
    if !syntax.is_empty() {
        visit(Event::Problems(syntax));
        return;
    }
    let parsed: Vec<Signature> = target
        .signatures
        .iter()
        .zip(&texts)
        .map(|(path, text)| {
            ast::read_buffer(text, Some(path), &mut types).unwrap_or_else(|e| panic!("{path}: {e}"))
        })
        .collect();
    let flagged: Vec<(&Signature, bool)> = parsed
        .iter()
        .zip(&target.signatures)
        .map(|(signature, path)| (signature, target.project.contains(path)))
        .collect();
    let environment_errors = loading::environment_errors(&flagged, &mut types);
    if !environment_errors.is_empty() {
        visit(Event::Problems(environment_errors));
        return;
    }
    let (resolved, entries) = differential::environment_from(&parsed, &mut types);
    let ancestor_errors = {
        let resolved: Vec<&Signature> = resolved.iter().collect();
        loading::ancestor_errors(&resolved, &entries, &types)
    };
    if !ancestor_errors.is_empty() {
        visit(Event::Problems(ancestor_errors));
        return;
    }
    let resolver =
        RefCell::new(ConstantResolver::new(&entries, &mut types).expect("constant table"));
    let mut builder = InterfaceBuilder::new(
        Factory::new(Builder::new(&entries, &mut types)),
        target.implicitly_returns_nil,
    );
    let own: Vec<usize> = target
        .own
        .iter()
        .filter_map(|path| target.signatures.iter().position(|s| s == path))
        .collect();
    let resolved: Vec<_> = resolved.iter().collect();
    let problems = builder
        .with_fresh_caches(|builder| signature_validation::validate(&resolved, &own, builder));
    visit(Event::Problems(problems.into_iter().flatten().collect()));
    let descendants = DescendantIndex::new(&builder.factory);
    let reader = SpecializationsReader::new(specializations);
    eprintln!(
        "target {}: environment in {:.2}s",
        target.name,
        started.elapsed().as_secs_f64() - loaded
    );
    if let Some(specialize) = specialize {
        let prepared: Vec<(&String, Prepared)> = target
            .sources
            .iter()
            .filter(|p| p.ends_with(".rb"))
            .map(|path| (path, prepare(env, path, &mut builder)))
            .collect();
        let files: Vec<(String, FileSource)> = prepared
            .iter()
            .filter_map(|(path, prepared)| {
                let parsed = prepared.parsed.as_ref().ok()?;
                let tree = parsed.node.as_ref()?;
                Some((
                    path.to_string(),
                    file_source(
                        env,
                        path,
                        tree,
                        parsed,
                        &prepared.code,
                        prepared.entry.clone(),
                    ),
                ))
            })
            .collect();
        specialize(Loaded {
            builder: &mut builder,
            resolver: &resolver,
            descendants: &descendants,
            files: &files,
        });
        return;
    }

    for path in target
        .sources
        .iter()
        .filter(|p| !rb_only || p.ends_with(".rb"))
    {
        let Prepared {
            code,
            parsed,
            entry,
        } = prepare(env, path, &mut builder);
        let parsed = match parsed {
            Ok(parsed) => parsed,
            Err(error) => {
                let diagnostic = match error {
                    source::ParseError::Annotation { message, range } => Some(Located {
                        class: "Ruby::AnnotationSyntaxError",
                        range: (range.begin, range.end),
                        item: format!("Type annotation has a syntax error: {message}"),
                    }),
                    source::ParseError::Syntax(_) => {
                        steep_syntax::syntax_error(&code, path).map(|(message, range)| Located {
                            class: "Ruby::SyntaxError",
                            range: (range.begin, range.end),
                            item: format!("SyntaxError: {message}"),
                        })
                    }
                };
                visit(Event::Unparsed {
                    path,
                    code: &code,
                    diagnostic,
                });
                continue;
            }
        };
        let Some(tree) = parsed.node.as_ref() else {
            continue;
        };
        let file = file_source(env, path, tree, &parsed, &code, entry);

        let mut typing = Typing::default();
        typing.record_branch_envs = record_branch_envs;
        let typing = RefCell::new(typing);
        builder.reset_check_cache();
        builder.push_bounds(0, Vec::new());
        let mut construction = Construction {
            builder: &mut builder,
            resolver: &resolver,
            folder,
            registry,
            bindings,
            descendants: &descendants,
            postconditions,
            specializations: &reader,
            contracts,
            registries,
            callbacks,
            source: &file,
            typing: &typing,
            underscore_casts: target.underscore_casts,
        };
        let checked = construction
                .file_context(tree, path)
                .and_then(|(context, unknown)| {
                    if let Some(name) = unknown {
                        let header = format!("Cannot find the declaration of the annotated self type: `{name}` (checking with `untyped` self)");
                        let note = Note {
                            header: Some(header),
                            ..Note::default()
                        };
                        typing
                            .borrow_mut()
                            .add_noted_error(UNKNOWN_SELF_TYPE, tree, note);
                    }
                    construction.synthesize(&context, tree, None, false)
                });
        visit(Event::Checked(Visit {
            path,
            code: &code,
            parsed: &parsed,
            builder: &mut builder,
            typing: &typing.borrow(),
            tree,
            file: &file,
            error: checked.err().map(|e| e.to_string()),
        }));
        builder.pop_bounds(0);
    }
}

/// One `Specializations::Runner` run over every target, its checks traced
/// to `trace` where given.
fn run_specializations(
    env: &Env,
    manifest: &Manifest,
    contracts: &contracts::Store,
    trace: Option<&str>,
) -> specializations_runner::Output {
    let mut written = specializations_runner::Output::default();
    let empty_store = steep_check::specializations::Store::default();
    for target in manifest
        .targets
        .iter()
        .filter(|t| !t.sources.is_empty() || !t.own.is_empty())
    {
        let mut trace: Option<Box<dyn Write>> = trace.map(|path| {
            Box::new(std::io::BufWriter::new(
                fs::OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(path)
                    .expect("the specializations trace"),
            )) as Box<dyn Write>
        });
        load_target(
            env,
            target,
            contracts,
            &mut |_| {},
            Some(&mut |loaded: Loaded| {
                let files = loaded
                    .files
                    .iter()
                    .map(|(path, source)| specializations_runner::File {
                        path: path.clone(),
                        source,
                    })
                    .collect();
                let check_env = specializations_runner::CheckEnv {
                    resolver: loaded.resolver,
                    folder: env.folder,
                    registry: env.registry,
                    bindings: env.bindings,
                    descendants: loaded.descendants,
                    postconditions: env.postconditions,
                    contracts,
                    registries: env.registries,
                    callbacks: env.callbacks,
                    underscore_casts: target.underscore_casts,
                };
                let runner = specializations_runner::Runner::new(
                    check_env,
                    files,
                    &empty_store,
                    env.cwd,
                    trace.take(),
                );
                match runner.run(loaded.builder) {
                    Ok(output) => written.absorb(output),
                    Err(error) => eprintln!("specializations: {error}"),
                }
            }),
        );
    }
    written
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let manifest = read_manifest(&fs::read_to_string(&args[1]).expect("the manifest"));
    let project_dir = std::env::current_dir().expect("the project dir");
    let started = Instant::now();

    // SAFETY: the first and only Ruby started, from the main thread.
    let ruby = unsafe { RubyFolder::start(&RubyFolder::repository_lib()) }.expect("embedded Ruby");
    let postconditions = ruby
        .postconditions(&project_dir)
        .expect("the postconditions sidecars")
        .1;
    let specializations = ruby
        .specializations(&project_dir)
        .expect("the specializations sidecar");
    let contracts = ruby.contracts(&project_dir).expect("the contracts sidecar");
    let callbacks = ruby
        .callbacks(&project_dir)
        .expect("the callbacks sidecars");
    let module_self_types = if manifest.module_convention {
        let raw = ruby
            .yaml_file(&project_dir.join(module_self_types::SIDECAR_PATH))
            .expect("the module self types sidecar");
        ModuleSelfTypes::from_raw(raw.as_ref())
    } else {
        ModuleSelfTypes::default()
    };
    let cwd = project_dir.to_string_lossy().into_owned();

    let (bindings, registries) =
        build_bindings(&manifest, manifest.folded.clone().into(), &postconditions);

    let tables = Rc::new(ruby.tables().expect("the intrinsic tables"));
    let mut registry = LiteralMethodRegistry::new(tables);
    for path in &manifest.literal_sources {
        registry.ingest(Path::new(path));
    }
    for target in &manifest.targets {
        for path in target.sources.iter().filter(|p| !p.ends_with(".erb")) {
            registry.ingest(Path::new(path));
        }
    }
    let folder: RefCell<RubyFolder> = RefCell::new(ruby);
    let loaded = started.elapsed().as_secs_f64();

    let mut reported: BTreeMap<String, Vec<Reported>> = BTreeMap::new();
    let mut entries_out = std::env::var("POSTCONDITION_ENTRIES")
        .ok()
        .map(|path| std::io::BufWriter::new(fs::File::create(path).expect("the entries out")));
    let sidecar_out = std::env::var("POSTCONDITIONS_SIDECAR").ok();
    let contracts_out = std::env::var("CONTRACTS_SIDECAR").ok();
    let runner_mode = entries_out.is_some() || sidecar_out.is_some();
    let mut runner = postconditions_runner::Runner::default();
    let env = Env {
        manifest: &manifest,
        project_dir: &project_dir,
        cwd: &cwd,
        postconditions: &postconditions,
        specializations: &specializations,
        callbacks: &callbacks,
        module_self_types: &module_self_types,
        bindings: &bindings,
        registries: &registries,
        registry: &registry,
        folder: &folder,
        absolute_paths: runner_mode,
        record_branch_envs: runner_mode,
        rb_only: false,
        started,
        loaded,
    };
    let contracts_env = Env {
        absolute_paths: true,
        record_branch_envs: false,
        rb_only: true,
        ..env
    };
    let mut failures = 0;
    let mut contracts_inferred: Vec<contracts_runner::Contract> = Vec::new();
    for target in manifest
        .targets
        .iter()
        .filter(|t| !t.sources.is_empty() || !t.own.is_empty())
    {
        let own_paths: HashSet<&str> = target.own.iter().map(String::as_str).collect();
        let relative = |path: &str| {
            Path::new(path)
                .strip_prefix(&project_dir)
                .map_or_else(|_| path.to_string(), |p| p.to_string_lossy().into_owned())
        };
        let empty = contracts::Store::default();
        let inferring = contracts_out.is_some();
        check_target(&env, target, &contracts, &mut |event| match event {
            Event::Problems(problems) => {
                for problem in problems {
                    if !own_paths.contains(&*problem.buffer) {
                        continue;
                    }
                    reported
                        .entry(relative(&problem.buffer))
                        .or_default()
                        .push(Reported {
                            start: (problem.location.start.0 - 1, problem.location.start.1),
                            end: (problem.location.end.0 - 1, problem.location.end.1),
                            severity: problem.severity.to_string(),
                            code: problem.code.to_string(),
                            message: problem.message,
                        });
                }
            }
            Event::Unparsed {
                path,
                code,
                diagnostic,
            } => match diagnostic {
                Some(diagnostic) => {
                    let list = reported.entry(path.to_string()).or_default();
                    report(list, target, code, diagnostic);
                }
                None => {
                    eprintln!("{path}: unparsed");
                    failures += 1;
                }
            },
            Event::Checked(visit) => {
                let Visit {
                    path,
                    code,
                    parsed,
                    builder,
                    typing,
                    tree,
                    file,
                    error,
                } = visit;
                if let Some(out) = entries_out.as_mut() {
                    writeln!(out, "S {path}").expect("the entries out");
                }
                if runner_mode && error.is_none() {
                    let mut inferrer = postcondition_inference::Inferrer::new(
                        builder,
                        typing,
                        tree,
                        target.underscore_casts,
                    );
                    let entries = inferrer.infer(tree);
                    let flows = method_entry_inference::Reader {
                        typing,
                        steep: &builder.factory.steep,
                        annotations: &file.annotations,
                    }
                    .read(tree);
                    if let Some(out) = entries_out.as_mut() {
                        let (before, after) = method_entry_inference::canon(&flows);
                        for line in &before {
                            writeln!(out, "{line}").expect("the entries out");
                        }
                        for entry in &entries {
                            let line =
                                postcondition_inference::canon(&builder.factory.steep, entry);
                            writeln!(out, "{line}").expect("the entries out");
                        }
                        for line in &after {
                            writeln!(out, "{line}").expect("the entries out");
                        }
                    }
                    let entries = entries
                        .iter()
                        .map(|e| {
                            postconditions_runner::Entry::from_inferred(&builder.factory.steep, e)
                        })
                        .collect();
                    runner.add_file(entries, flows);
                }
                if let Some(error) = error {
                    eprintln!("{path}: {error}");
                    failures += 1;
                    return;
                }
                let errors = typing.diagnostics();
                let mut located = Vec::new();
                for error in &errors {
                    // SAFETY: every error node is a node of the tree being
                    // checked or one the typing keeps.
                    let node = error.node.map(|n| unsafe { &*n });
                    let note = error.note.as_deref();
                    match diagnostics::location(error.class, node, note) {
                        Some(range) => located.push(Located {
                            class: error.class,
                            range,
                            item: diagnostics::message(error.class, node, note),
                        }),
                        None => {
                            eprintln!("{path}: {} has no location", error.class);
                            failures += 1;
                        }
                    }
                }
                let lines = Lines::new(code);
                let (kept, made) =
                    IgnoreRanges::new(&parsed.ignores, &lines).filter(code, &lines, located);
                let made = made.into_iter().map(|d| Located {
                    class: d.class,
                    range: d.range,
                    item: diagnostics::message(d.class, None, None),
                });
                let list = reported.entry(path.to_string()).or_default();
                for diagnostic in kept.into_iter().chain(made) {
                    report(list, target, code, diagnostic);
                }
            }
        });
        if inferring {
            check_target(&contracts_env, target, &empty, &mut |event| {
                if let Event::Checked(visit) = event {
                    if visit.error.is_none() {
                        contracts_inferred.extend(contracts_runner::infer(
                            visit.tree,
                            visit.typing,
                            &registries.return_aliases,
                        ));
                    }
                }
            });
        }
    }
    if let Some(path) = contracts_out {
        let analyzable: Vec<&Target> = manifest
            .targets
            .iter()
            .filter(|t| !t.sources.is_empty() || !t.own.is_empty())
            .collect();
        let merged = contracts_runner::merge(contracts_inferred);
        let contracts = contracts_runner::close_and_enforce(merged, |store| {
            let mut observations = contracts_runner::Observations::default();
            for target in &analyzable {
                check_target(&contracts_env, target, store, &mut |event| {
                    if let Event::Checked(visit) = event {
                        if visit.error.is_none() {
                            observations.add(visit.typing);
                        }
                    }
                });
            }
            observations
        });
        match contracts_runner::dump(&contracts) {
            Some(yaml) => fs::write(&path, yaml).expect("the contracts sidecar"),
            None => {
                let _ = fs::remove_file(&path);
            }
        }
    }

    let specializations_trace = std::env::var("SPECIALIZATIONS_TRACE").ok();
    let specializations_out = std::env::var("SPECIALIZATIONS_SIDECAR").ok();
    let defined_methods_out = std::env::var("DEFINED_METHODS_SIDECAR").ok();
    let string_evals_out = std::env::var("STRING_EVALS_SIDECAR").ok();
    let mut written = specializations_runner::Output::default();
    if specializations_trace.is_some()
        || specializations_out.is_some()
        || defined_methods_out.is_some()
        || string_evals_out.is_some()
    {
        // `Runner#run`: each run takes some string evals as folded, and runs
        // again under what it folded until the two agree.
        let mut assumed = if manifest.no_folds {
            steep_check::evals_folds::Assumed::all()
        } else {
            manifest.folded.clone().into()
        };
        let mut seen = [assumed.state()].into_iter().collect::<HashSet<_>>();
        loop {
            let (bindings, registries) = build_bindings(&manifest, assumed, &postconditions);
            let runner_env = Env {
                absolute_paths: true,
                record_branch_envs: false,
                rb_only: true,
                bindings: &bindings,
                registries: &registries,
                ..env
            };
            written = run_specializations(
                &runner_env,
                &manifest,
                &contracts,
                specializations_trace.as_deref(),
            );
            let folded = written.folds.folded();
            let following = bindings.borrow().folded_evals().next_from(&folded);
            match following {
                Some(following) if seen.insert(following.state()) => assumed = following,
                _ => break,
            }
        }
    }

    for (path, yaml) in [
        (specializations_out, specializations_runner::dump(&written)),
        (
            defined_methods_out,
            specializations_runner::dump_defined_methods(&written),
        ),
        (
            string_evals_out,
            specializations_runner::dump_string_evals(&written, &cwd),
        ),
    ] {
        let Some(path) = path else { continue };
        match yaml {
            Some(yaml) => {
                if let Some(dir) = Path::new(&path).parent() {
                    fs::create_dir_all(dir).expect("the specializations sidecar's directory");
                }
                fs::write(&path, yaml).expect("the specializations sidecar");
            }
            None => {
                let _ = fs::remove_file(&path);
            }
        }
    }

    if let Some(path) = sidecar_out {
        match runner.run().dump() {
            Some(yaml) => fs::write(&path, yaml).expect("the postconditions sidecar"),
            None => {
                let _ = fs::remove_file(&path);
            }
        }
    }

    let mut out = std::io::BufWriter::new(fs::File::create(&args[2]).expect("the output"));
    let mut total = 0;
    for (path, list) in &mut reported {
        list.sort_by(|a, b| {
            (a.start, a.end, &a.code, &a.severity, &a.message).cmp(&(
                b.start,
                b.end,
                &b.code,
                &b.severity,
                &b.message,
            ))
        });
        for d in list.iter() {
            let message = d.message.replace('\\', "\\\\").replace('\n', "\\n");
            writeln!(
                out,
                "{path}\t{}\t{}\t{}\t{}\t{}\t{}\t{message}",
                d.start.0 + 1,
                d.start.1,
                d.end.0 + 1,
                d.end.1,
                d.severity,
                d.code
            )
            .expect("write");
            total += 1;
        }
    }
    eprintln!(
        "diagnostics={total} failures={failures} total={:.2}s",
        started.elapsed().as_secs_f64()
    );
}
