//! A project's sources, each checked from its top level against the sidecars
//! as they are on disk, and the sidecars those checks infer: what
//! `Postconditions::Runner`, `Contracts::Runner` and
//! `Specializations::Runner` drive.

use std::cell::RefCell;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::rc::Rc;

use steep_rbs::constant_resolver::ConstantResolver;
use steep_rbs::definition::Builder as DefinitionBuilder;
use steep_rbs::loading::Problem;
use steep_syntax::Tree;
use steep_types::collections::HashSet;
use steep_types::Types;

use crate::builder::Builder;
use crate::check::UNKNOWN_SELF_TYPE;
use crate::construction::{Construction, FileSource, Note, Typing};
use crate::constructor_bindings::registry::ConstructorBindingRegistry;
use crate::contracts;
use crate::contracts_runner::{self, Contract};
use crate::environment;
use crate::evals_folds::Assumed;
use crate::factory::Factory;
use crate::ignores::Located;
use crate::literal::Folder;
use crate::literal_method_registry::{LiteralMethodRegistry, Tables};
use crate::method_entry_inference::{self, FileFlows};
use crate::module_self_types::ModuleSelfTypes;
use crate::postcondition_inference::{self, InferredEntry};
use crate::postconditions_runner;
use crate::project::{Project, Target};
use crate::reflection::DescendantIndex;
use crate::registries::{self, Registries};
use crate::reported::{self, Unparsed};
use crate::session::Stores;
use crate::sidecars;
use crate::signature_validation;
use crate::source;
use crate::specializations::{Reader, Store as SpecializationsStore};
use crate::specializations_runner;
use crate::types::Steep;

/// What the checks of a project read besides its signatures.
pub struct Program<'p, F> {
    project: &'p Project,
    base_dir: &'p Path,
    base: String,
    stores: Stores,
    module_self_types: ModuleSelfTypes,
    tables: Rc<Tables>,
    registry: LiteralMethodRegistry,
    folder: &'p RefCell<F>,
}

/// The registries built over the project's sources.
struct Sources {
    bindings: RefCell<ConstructorBindingRegistry>,
    registries: Registries,
}

#[derive(Clone, Copy)]
struct Mode {
    /// Parse under the absolute path, as the Runners do.
    absolute_paths: bool,
    record_branch_envs: bool,
    /// Only the `.rb` sources, as `Contracts::TargetContext` reads.
    rb_only: bool,
}

const CHECK: Mode = Mode {
    absolute_paths: false,
    record_branch_envs: false,
    rb_only: false,
};
const POSTCONDITIONS: Mode = Mode {
    absolute_paths: true,
    record_branch_envs: true,
    rb_only: false,
};
const RUBY_FILES: Mode = Mode {
    absolute_paths: true,
    record_branch_envs: false,
    rb_only: true,
};

/// A file checked from its top level.
pub struct Visit<'v, 'a> {
    pub path: &'v str,
    pub code: &'v [u8],
    pub parsed: &'v source::Source,
    pub builder: &'v mut Builder<'a>,
    pub typing: &'v Typing,
    tree: &'v Tree,
    file: &'v FileSource<'v>,
    pub error: Option<String>,
}

pub enum Event<'v, 'a> {
    /// The target's signature problems.
    Problems(Vec<Problem>),
    /// Why no source of the target is typed, besides those.
    Unchecked(String),
    Unparsed {
        path: &'v str,
        code: &'v [u8],
        diagnostic: Option<Located<String>>,
    },
    Checked(Visit<'v, 'a>),
}

/// What a file says to the postconditions Runner.
pub struct FilePostconditions<'f> {
    pub path: &'f str,
    pub steep: &'f Steep,
    pub entries: &'f [InferredEntry],
    pub flows: &'f FileFlows,
}

/// What an inference came to, and the files it could not check. A target
/// whose signatures do not load fails it whole: what it would leave out is not
/// known to be gone.
pub struct Inferred<T> {
    pub output: T,
    pub failures: Vec<String>,
}

/// A source read and parsed as `Source.parse` reads it.
struct Prepared {
    code: Vec<u8>,
    parsed: source::Source,
    entry: Option<crate::postconditions::Raw>,
}

/// A target whose signatures are loaded.
struct Loaded<'l, 'a> {
    target: &'l Target,
    builder: &'l mut Builder<'a>,
    /// `Err` where a class is declared in a module that is not: only a check
    /// that validates goes on, and types no source.
    resolver: Result<&'l RefCell<ConstantResolver>, &'l str>,
    descendants: &'l DescendantIndex,
    reader: &'l Reader<'l>,
}

/// Checks every file of some targets against the contracts it is given.
type Sweep<'s> = dyn FnMut(&contracts::Store, &mut dyn FnMut(Visit)) + 's;

impl<'p, F: Folder + 'static> Program<'p, F> {
    pub fn load(project: &'p Project, base_dir: &'p Path, folder: &'p RefCell<F>) -> Self {
        let tables = Rc::new(Tables::embedded());
        let mut registry = LiteralMethodRegistry::new(tables.clone());
        for path in &project.literal_sources {
            registry.ingest(&base_dir.join(path));
        }
        Program {
            project,
            base_dir,
            base: base_dir.to_string_lossy().into_owned(),
            stores: Stores {
                postconditions: sidecars::postconditions(base_dir).1,
                specializations: sidecars::specializations(base_dir),
                contracts: sidecars::contracts(base_dir),
                callbacks: sidecars::callbacks(base_dir),
            },
            module_self_types: if project.module_convention {
                sidecars::module_self_types(base_dir)
            } else {
                ModuleSelfTypes::default()
            },
            tables,
            registry,
            folder,
        }
    }

    /// Validates each target's signatures and checks its sources, handing
    /// each outcome to `visit`.
    pub fn check(&self, visit: &mut dyn FnMut(&Target, Event)) {
        let sources = self.sources(self.folded());
        for target in self.targets() {
            let loaded = self.load_target(target, true, &mut |mut loaded, problems| {
                visit(target, Event::Problems(problems));
                if let Err(error) = loaded.resolver {
                    visit(target, Event::Unchecked(error.to_string()));
                }
                self.check_sources(&mut loaded, &sources, CHECK, &mut |event| {
                    visit(target, event);
                });
            });
            if let Err(Unloaded { problems, error }) = loaded {
                visit(target, Event::Problems(problems));
                if let Some(error) = error {
                    visit(target, Event::Unchecked(error));
                }
            }
        }
    }

    /// `Postconditions::Runner#run`, handing what it reads of each file to
    /// `read`.
    pub fn postconditions(
        &self,
        read: &mut dyn FnMut(FilePostconditions),
    ) -> Result<Inferred<postconditions_runner::Output>, String> {
        let sources = self.sources(self.folded());
        let mut runner = postconditions_runner::Runner::default();
        let mut failures = Vec::new();
        for target in self.targets() {
            let loaded = self.load_target(target, false, &mut |mut loaded, _| {
                self.check_sources(&mut loaded, &sources, POSTCONDITIONS, &mut |event| {
                    let Some(visit) = checked(event, &mut failures) else {
                        return;
                    };
                    let Visit {
                        path,
                        builder,
                        typing,
                        tree,
                        file,
                        ..
                    } = visit;
                    let entries = postcondition_inference::Inferrer::new(
                        builder,
                        typing,
                        tree,
                        target.underscore_casts,
                    )
                    .infer(tree);
                    let steep = &builder.factory.steep;
                    let flows = method_entry_inference::Reader {
                        typing,
                        steep,
                        annotations: &file.annotations,
                    }
                    .read(tree);
                    read(FilePostconditions {
                        path,
                        steep,
                        entries: &entries,
                        flows: &flows,
                    });
                    let entries = entries
                        .iter()
                        .map(|entry| postconditions_runner::Entry::from_inferred(steep, entry))
                        .collect();
                    runner.add_file(entries, flows);
                });
            });
            loaded.map_err(|unloaded| unloaded.message(target))?;
        }
        Ok(Inferred {
            output: runner.run(),
            failures,
        })
    }

    /// `Contracts::Runner#run`.
    pub fn contracts(&self) -> Result<Inferred<Vec<(Contract, bool)>>, String> {
        let sources = self.sources(self.folded());
        let mut failures = Vec::new();
        let mut output = Vec::new();
        self.sweep(
            &self.targets(),
            &sources,
            &mut failures,
            &mut |_, _| {},
            &mut |sweep| {
                let mut inferred = Vec::new();
                sweep(&contracts::Store::default(), &mut |visit| {
                    inferred.extend(contracts_runner::infer(
                        visit.tree,
                        visit.typing,
                        &sources.registries.return_aliases,
                    ));
                });
                output = contracts_runner::close_and_enforce(
                    contracts_runner::merge(inferred),
                    |store| {
                        let mut observations = contracts_runner::Observations::default();
                        sweep(store, &mut |visit| observations.add(visit.typing));
                        observations
                    },
                );
            },
        )?;
        failures.sort();
        failures.dedup();
        Ok(Inferred { output, failures })
    }

    /// `Specializations::Runner#run`: each run takes some string evals as
    /// folded, and runs again under what it folded until the two agree.
    /// `trace` opens where the checks of a target are traced.
    pub fn specializations(
        &self,
        trace: &dyn Fn() -> Option<Box<dyn Write>>,
    ) -> Result<Inferred<specializations_runner::Output>, String> {
        let mut assumed = match &self.project.folded {
            Some(folded) => folded.clone().into(),
            None => Assumed::all(),
        };
        let mut seen = [assumed.state()].into_iter().collect::<HashSet<_>>();
        loop {
            let sources = self.sources(assumed);
            let inferred = self.specializations_under(&sources, trace)?;
            let folded = inferred.output.folds.folded();
            let following = sources.bindings.borrow().folded_evals().next_from(&folded);
            match following {
                Some(following) if seen.insert(following.state()) => assumed = following,
                _ => return Ok(inferred),
            }
        }
    }

    fn specializations_under(
        &self,
        sources: &Sources,
        trace: &dyn Fn() -> Option<Box<dyn Write>>,
    ) -> Result<Inferred<specializations_runner::Output>, String> {
        let empty_store = SpecializationsStore::default();
        let mut output = specializations_runner::Output::default();
        let mut failures = Vec::new();
        let mut record = specializations_runner::Record::default();
        for target in self.targets() {
            let loaded = self.load_target(target, false, &mut |loaded, _| {
                let Ok(resolver) = loaded.resolver else {
                    return;
                };
                let prepared = self.prepare_all(target, loaded.builder);
                let files = self.files(&prepared);
                let files = files
                    .iter()
                    .map(|(path, source)| specializations_runner::File {
                        path: path.to_string(),
                        source,
                    })
                    .collect();
                let env = specializations_runner::CheckEnv {
                    resolver,
                    folder: self.folder,
                    registry: &self.registry,
                    bindings: &sources.bindings,
                    descendants: loaded.descendants,
                    postconditions: &self.stores.postconditions,
                    contracts: &self.stores.contracts,
                    registries: &sources.registries,
                    callbacks: &self.stores.callbacks,
                    underscore_casts: target.underscore_casts,
                };
                let runner = specializations_runner::Runner::new(
                    env,
                    files,
                    &empty_store,
                    std::mem::take(&mut record),
                    &self.base,
                    trace(),
                );
                match runner.run(loaded.builder) {
                    Ok(found) => output.absorb(found),
                    Err(error) => failures.push(format!("target {}: {error}", target.name)),
                }
                record = runner.into_record();
            });
            loaded.map_err(|unloaded| unloaded.message(target))?;
        }
        Ok(Inferred { output, failures })
    }

    fn targets(&self) -> Vec<&'p Target> {
        self.project
            .targets
            .iter()
            .filter(|target| !target.sources.is_empty() || !target.own.is_empty())
            .collect()
    }

    fn folded(&self) -> Assumed {
        self.project.folded.clone().unwrap_or_default().into()
    }

    fn sources(&self, folded: Assumed) -> Sources {
        let paths: Vec<String> = self
            .project
            .registry_sources
            .iter()
            .map(|path| self.base_dir.join(path).to_string_lossy().into_owned())
            .collect();
        let (bindings, registries) = registries::build(
            &paths,
            folded,
            &self.stores.postconditions,
            self.tables.element_names.clone(),
        );
        Sources {
            bindings: RefCell::new(bindings),
            registries,
        }
    }

    /// Loads `target`'s signatures and hands it to `then`, with what is wrong
    /// with its own signatures where `validate`.
    fn load_target(
        &self,
        target: &Target,
        validate: bool,
        then: &mut dyn FnMut(Loaded, Vec<Problem>),
    ) -> Result<(), Unloaded> {
        let mut types = Types::new();
        let mut texts = Vec::with_capacity(target.signatures.len());
        for path in &target.signatures {
            texts.push(fs::read(path).map_err(|error| Unloaded {
                problems: Vec::new(),
                error: Some(format!("{path}: {error}")),
            })?);
        }
        let names: Vec<String> = target
            .signatures
            .iter()
            .map(|path| self.relative(path))
            .collect();
        let files: Vec<environment::File> = target
            .signatures
            .iter()
            .zip(&names)
            .zip(&texts)
            .map(|((path, name), text)| environment::File {
                path,
                name,
                text,
                project: target.project.contains(path),
            })
            .collect();
        let (resolved, entries) =
            environment::load(&files, &mut types).map_err(|problems| Unloaded {
                problems,
                error: None,
            })?;
        let resolver = ConstantResolver::new(&entries, &mut types).map(RefCell::new);
        let mut builder = Builder::new(
            Factory::new(DefinitionBuilder::new(&entries, types)),
            target.implicitly_returns_nil,
        );
        let problems: Vec<Problem> = if validate {
            let own: Vec<usize> = target
                .own
                .iter()
                .filter_map(|path| target.signatures.iter().position(|s| s == path))
                .collect();
            let resolved: Vec<_> = resolved.iter().collect();
            builder
                .with_fresh_caches(|builder| {
                    signature_validation::validate(&resolved, &own, builder)
                })
                .into_iter()
                .flatten()
                .collect()
        } else {
            Vec::new()
        };
        let resolver = match resolver {
            Ok(resolver) => Ok(resolver),
            Err(error) if validate => Err(error.to_string()),
            Err(error) => {
                return Err(Unloaded {
                    problems,
                    error: Some(error.to_string()),
                })
            }
        };
        let descendants = DescendantIndex::new(&builder.factory);
        let reader = Reader::new(&self.stores.specializations);
        then(
            Loaded {
                target,
                builder: &mut builder,
                resolver: resolver.as_ref().map_err(String::as_str),
                descendants: &descendants,
                reader: &reader,
            },
            problems,
        );
        Ok(())
    }

    fn check_sources(
        &self,
        loaded: &mut Loaded,
        sources: &Sources,
        mode: Mode,
        visit: &mut dyn FnMut(Event),
    ) {
        let target = loaded.target;
        for path in target
            .sources
            .iter()
            .filter(|path| !mode.rb_only || path.ends_with(".rb"))
        {
            let prepared = match self.prepare(path, mode, loaded.builder) {
                None => continue,
                Some(Ok(prepared)) => prepared,
                Some(Err(unparsed)) => {
                    visit(Event::Unparsed {
                        path,
                        code: &unparsed.code,
                        diagnostic: unparsed.diagnostic(path),
                    });
                    continue;
                }
            };
            if let Some(file) = self.file(path, &prepared) {
                self.check_file(
                    loaded,
                    sources,
                    &self.stores.contracts,
                    mode,
                    (path, &prepared, &file),
                    &mut |checked| visit(Event::Checked(checked)),
                );
            }
        }
    }

    fn check_file(
        &self,
        loaded: &mut Loaded,
        sources: &Sources,
        contracts: &contracts::Store,
        mode: Mode,
        (path, prepared, file): (&str, &Prepared, &FileSource),
        visit: &mut dyn FnMut(Visit),
    ) {
        let (Some(tree), Ok(resolver)) = (prepared.parsed.node.as_ref(), loaded.resolver) else {
            return;
        };
        let builder = &mut *loaded.builder;
        let mut typing = Typing::default();
        typing.record_branch_envs = mode.record_branch_envs;
        let typing = RefCell::new(typing);
        builder.reset_check_cache();
        builder.push_bounds(0, Vec::new());
        let mut construction = Construction {
            builder,
            resolver,
            folder: self.folder,
            registry: &self.registry,
            bindings: &sources.bindings,
            descendants: loaded.descendants,
            postconditions: &self.stores.postconditions,
            specializations: loaded.reader,
            contracts,
            registries: &sources.registries,
            callbacks: &self.stores.callbacks,
            source: file,
            typing: &typing,
            underscore_casts: loaded.target.underscore_casts,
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
        visit(Visit {
            path,
            code: &prepared.code,
            parsed: &prepared.parsed,
            builder: &mut *loaded.builder,
            typing: &typing.borrow(),
            tree,
            file,
            error: checked.err().map(|error| error.to_string()),
        });
        loaded.builder.pop_bounds(0);
    }

    /// Hands `then` a sweep over `targets`, after the one over `before`: each
    /// is loaded and parsed once, whatever the number of sweeps.
    fn sweep(
        &self,
        targets: &[&Target],
        sources: &Sources,
        failures: &mut Vec<String>,
        before: &mut Sweep,
        then: &mut dyn FnMut(&mut Sweep),
    ) -> Result<(), String> {
        let Some((target, rest)) = targets.split_first() else {
            then(before);
            return Ok(());
        };
        let mut missed = Vec::new();
        let mut inner = Ok(());
        let loaded = self.load_target(target, false, &mut |mut loaded, _| {
            let prepared = self.prepare_all(target, loaded.builder);
            let files: Vec<_> = prepared
                .iter()
                .filter_map(|(path, prepared)| Some((path, prepared, self.file(path, prepared)?)))
                .collect();
            let mut both = |store: &contracts::Store, visit: &mut dyn FnMut(Visit)| {
                before(store, visit);
                for (path, prepared, file) in &files {
                    self.check_file(
                        &mut loaded,
                        sources,
                        store,
                        RUBY_FILES,
                        (path, prepared, file),
                        &mut |checked| match &checked.error {
                            Some(error) => missed.push(format!("{path}: {error}")),
                            None => visit(checked),
                        },
                    );
                }
            };
            inner = self.sweep(rest, sources, failures, &mut both, then);
        });
        failures.append(&mut missed);
        loaded.map_err(|unloaded| unloaded.message(target))?;
        inner
    }

    /// The target's `.rb` sources that parse.
    fn prepare_all<'t>(
        &self,
        target: &'t Target,
        builder: &mut Builder,
    ) -> Vec<(&'t str, Prepared)> {
        target
            .sources
            .iter()
            .filter(|path| path.ends_with(".rb"))
            .filter_map(|path| {
                let prepared = self.prepare(path, RUBY_FILES, builder)?.ok()?;
                Some((path.as_str(), prepared))
            })
            .collect()
    }

    fn files<'f>(&self, prepared: &'f [(&'f str, Prepared)]) -> Vec<(&'f str, FileSource<'f>)> {
        prepared
            .iter()
            .filter_map(|(path, prepared)| Some((*path, self.file(path, prepared)?)))
            .collect()
    }

    /// `None` where the file is gone.
    fn prepare(
        &self,
        path: &str,
        mode: Mode,
        builder: &mut Builder,
    ) -> Option<Result<Prepared, Unparsed>> {
        let entry = path
            .ends_with(".rb")
            .then(|| self.module_self_types.entry_for(path, &self.base))
            .flatten();
        let absolute = self.base_dir.join(path);
        let source = fs::read(&absolute).ok()?;
        let code = match reported::parsed_code(source, path, self.project.erb_convention, entry) {
            Ok(code) => code,
            Err(unparsed) => return Some(Err(unparsed)),
        };
        let parsed_path = if mode.absolute_paths {
            absolute.to_string_lossy().into_owned()
        } else {
            path.to_string()
        };
        let factory = &mut builder.factory;
        let parsed = source::parse(&code, &parsed_path, factory).and_then(|mut parsed| {
            if let Some(entry) = entry {
                source::attach_scope_annotations(&mut parsed, &code, entry, factory)?;
            }
            Ok(parsed)
        });
        Some(match parsed {
            Ok(parsed) => Ok(Prepared {
                code,
                parsed,
                entry: entry.cloned(),
            }),
            Err(error) => Err(Unparsed { error, code }),
        })
    }

    /// The file `prepared` reads as, `None` where it is empty.
    fn file<'f>(&self, path: &str, prepared: &'f Prepared) -> Option<FileSource<'f>> {
        let absolute = self.base_dir.join(path).to_string_lossy().into_owned();
        Some(FileSource::of_parsed(
            prepared.parsed.node.as_ref()?,
            &prepared.parsed,
            &prepared.code,
            absolute,
            prepared.entry.clone(),
        ))
    }

    fn relative(&self, path: &str) -> String {
        Path::new(path)
            .strip_prefix(self.base_dir)
            .map_or_else(|_| path.to_string(), |p| p.to_string_lossy().into_owned())
    }
}

/// Why no source of a target is checked.
struct Unloaded {
    /// The problems of its signatures.
    problems: Vec<Problem>,
    error: Option<String>,
}

impl Unloaded {
    fn message(&self, target: &Target) -> String {
        let problem = self.problems.first().map(|problem| {
            let (line, column) = problem.location.start;
            let message = problem.message.lines().next().unwrap_or_default();
            format!("{}:{line}:{column}: {message}", problem.buffer)
        });
        let reason = self.error.clone().or(problem).unwrap_or_default();
        format!(
            "the signatures of target `{}` do not load: {reason}",
            target.name
        )
    }
}

/// The file `event` checked, or, noted in `failures`, that it could not be. A
/// source that does not parse is not one: `steep check` reports it.
fn checked<'v, 'a>(event: Event<'v, 'a>, failures: &mut Vec<String>) -> Option<Visit<'v, 'a>> {
    match event {
        Event::Checked(visit) => match &visit.error {
            Some(error) => {
                failures.push(format!("{}: {error}", visit.path));
                None
            }
            None => Some(visit),
        },
        Event::Problems(_) | Event::Unchecked(_) | Event::Unparsed { .. } => None,
    }
}
