//! The Rust port as a Ruby extension (felixefelip/steep#818): the RBS reader,
//! and a `Session` that checks sources on demand the way rbs_infer's
//! `SteepBridge` checks them through `TypeCheckService.type_check`
//! (felixefelip/steep#929).

mod inference;

use std::cell::RefCell;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use magnus::{
    function, method, prelude::*, Error, RArray, RHash, RString, Ruby, TryConvert, Value,
};
use steep_check::construction::CallKind;
use steep_check::constructor_bindings::registry::ConstructorBindingRegistry;
use steep_check::environment::{self, File};
use steep_check::literal_method_registry::{LiteralMethodRegistry, Tables};
use steep_check::session::position::{OverloadAt, Owner, Receiver};
use steep_check::session::{self, CallDecl, CheckError, Formatted, Stores};
use steep_check::sidecars;
use steep_rbs::loading::Problem;
use steep_ruby::RubyFolder;
use steep_types::Types;

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn parse_summary(ruby: &Ruby, source: String) -> Result<String, Error> {
    steep_rbs::summarize(&source)
        .map(|summary| steep_rbs::render(&summary))
        .map_err(|message| Error::new(ruby.exception_arg_error(), message))
}

fn marker_name_for(class_name: String, method_name: String) -> String {
    steep_check::marker_naming::marker_name_for(&class_name, &method_name)
}

fn pascal_case(method_name: String) -> String {
    steep_check::marker_naming::pascal_case(&method_name)
}

fn valid_method_name(method_name: String) -> bool {
    steep_check::marker_naming::valid_method_name(&method_name)
}

/// `[[method name, def line, [local]]]` of each `def` in `code`, the locals
/// `AliasResolver.local_aliases` finds in its body.
fn local_aliases(
    ruby: &Ruby,
    code: RString,
    path: String,
) -> Result<Vec<(String, usize, Vec<String>)>, Error> {
    steep_check::contracts::def_local_aliases(&bytes(code), &path)
        .map_err(|message| Error::new(ruby.exception_arg_error(), message))
}

/// A Ruby string's content, whether or not it is valid in its encoding.
fn bytes(string: RString) -> Vec<u8> {
    // SAFETY: the bytes are copied before any Ruby code runs.
    unsafe { string.as_slice() }.to_vec()
}

fn text(bytes: Vec<u8>) -> String {
    String::from_utf8(bytes)
        .unwrap_or_else(|error| String::from_utf8_lossy(error.as_bytes()).into_owned())
}

/// `ModuleSelfTypes.inject(code, annotations:, anchor:)`.
fn inject_annotations(code: String, annotations: Vec<String>, anchor: String) -> String {
    text(steep_check::module_self_types::inject_annotations(
        code.as_bytes(),
        "(inject)",
        &annotations,
        &anchor,
    ))
}

/// `ModuleSelfTypes.inject_defs(code, defs:, anchor:)`, `defs` as
/// `[[method name, self type or nil]]`.
fn inject_defs(code: String, defs: Vec<(String, Option<String>)>, anchor: String) -> String {
    use steep_check::postconditions::Raw;
    let defs = Raw::Hash(
        defs.into_iter()
            .map(|(name, ty)| (Raw::Str(name), ty.map_or(Raw::Nil, Raw::Str)))
            .collect(),
    );
    text(steep_check::module_self_types::inject_defs(
        code.as_bytes(),
        "(inject)",
        &defs,
        &anchor,
    ))
}

fn resolve_type_names(source: String) -> Option<bool> {
    steep_rbs::resolve_type_names(&source)
}

struct Inner {
    session: session::Session,
    folder: RefCell<RubyFolder>,
    base_dir: PathBuf,
}

/// One Ruby VM runs this extension and calls it only while it holds the GVL,
/// so no `Session` is ever reached from two threads, which `Send` asks of
/// every wrapped type.
struct Shared<T>(T);
unsafe impl<T> Send for Shared<T> {}

#[magnus::wrap(class = "SteepRust::Session", free_immediately)]
struct Session(Shared<RefCell<Inner>>);

/// A `LiteralMethodRegistry` a bridge scans its own sources into.
#[magnus::wrap(class = "SteepRust::LiteralRegistry", free_immediately)]
struct Registry(Shared<RefCell<LiteralMethodRegistry>>);

impl Registry {
    fn ingest_source(&self, source: RString, path_name: String) {
        let source = bytes(source);
        self.0 .0.borrow_mut().ingest_source(&source, &path_name);
    }

    /// `LiteralMethodRegistry#to_set`, sorted.
    fn to_a(&self) -> Vec<String> {
        self.0 .0.borrow().to_set().into_iter().collect()
    }
}

#[magnus::wrap(class = "SteepRust::Typing", free_immediately)]
struct Typing(Shared<(Rc<()>, session::Checked)>);

fn error(ruby: &Ruby, message: impl Into<String>) -> Error {
    Error::new(ruby.exception_runtime_error(), message.into())
}

fn stores(base: &Path) -> Stores {
    Stores {
        postconditions: sidecars::postconditions(base).1,
        specializations: sidecars::specializations(base),
        contracts: sidecars::contracts(base),
        callbacks: sidecars::callbacks(base),
    }
}

fn current_dir(ruby: &Ruby) -> Result<String, Error> {
    let dir = std::env::current_dir().map_err(|e| error(ruby, e.to_string()))?;
    Ok(dir.to_string_lossy().into_owned())
}

/// `[buffer, code, [first_line, column, last_line, last_column], message]`
/// of each problem, lines 0-based.
fn problem_rows(ruby: &Ruby, problems: Vec<Problem>) -> Result<RArray, Error> {
    let out = ruby.ary_new();
    for problem in problems {
        let (start, end) = (problem.location.start, problem.location.end);
        let line = |line: u32| line.saturating_sub(1);
        let range = (line(start.0), start.1, line(end.0), end.1);
        out.push((&*problem.buffer, problem.code, range, problem.message))?;
    }
    Ok(out)
}

impl Session {
    /// A session with no signatures, for `reload` to give it some.
    fn unloaded(
        ruby: &Ruby,
        base_dir: String,
        implicitly_returns_nil: bool,
        underscore_casts: bool,
    ) -> Result<Session, Error> {
        Session::new(
            ruby,
            Vec::new(),
            base_dir,
            Vec::new(),
            implicitly_returns_nil,
            underscore_casts,
        )
    }

    /// Replaces the session's `signatures`, each `[path, text, whether it is
    /// the project's]` in the order the environment loads them, keeping what
    /// it read of the project's sources. Answers the problems that keep them
    /// from loading, and then leaves the session as it was.
    ///
    /// The one before is freed here: Ruby's GC does not know its size, and
    /// would let one build up for each edit.
    fn reload(ruby: &Ruby, rb_self: &Session, signatures: RArray) -> Result<RArray, Error> {
        let signatures = signatures
            .into_iter()
            .map(|row| {
                let (path, text, project) = <(String, RString, bool)>::try_convert(row)?;
                Ok((path, bytes(text), project))
            })
            .collect::<Result<Vec<_>, Error>>()?;
        let files: Vec<File> = signatures
            .iter()
            .map(|(path, text, project)| File {
                path,
                name: path,
                text,
                project: *project,
            })
            .collect();
        let mut types = Types::new();
        let (resolved, entries) = match environment::load(&files, &mut types) {
            Ok(loaded) => loaded,
            Err(problems) => return problem_rows(ruby, problems),
        };
        let mut inner = rb_self.0 .0.borrow_mut();
        let base = inner.base_dir.clone();
        inner
            .session
            .reload(
                resolved,
                entries,
                types,
                stores(&base),
                sidecars::module_self_types(&base),
            )
            .map_err(|e| error(ruby, e))?;
        Ok(ruby.ary_new())
    }

    /// The problems of the signature files at `paths`, as `load` gives them.
    fn validate(ruby: &Ruby, rb_self: &Session, paths: Vec<String>) -> Result<RArray, Error> {
        let problems = rb_self.0 .0.borrow_mut().session.validate(&paths);
        problem_rows(ruby, problems)
    }

    /// `signatures`: `[path, text]` in the order the environment loads them;
    /// `sources`: the files the literal method and constructor binding
    /// registries read, as their `from_paths` read them.
    fn new(
        ruby: &Ruby,
        signatures: Vec<(String, String)>,
        base_dir: String,
        sources: Vec<String>,
        implicitly_returns_nil: bool,
        underscore_casts: bool,
    ) -> Result<Session, Error> {
        let folder = RubyFolder::attached(ruby).map_err(|e| error(ruby, e))?;
        let base = Path::new(&base_dir);
        let stores = stores(base);
        let tables = Rc::new(Tables::embedded());
        let mut bindings = ConstructorBindingRegistry::new(
            steep_check::evals_folds::Assumed::default(),
            tables.element_names.clone(),
        );
        bindings.build(&sources);
        let mut registry = LiteralMethodRegistry::new(tables);
        for path in sources.iter().map(Path::new) {
            if path.is_file() && path.extension().is_none_or(|ext| ext != "erb") {
                registry.ingest(path);
            }
        }
        let cwd = current_dir(ruby)?;
        let session = session::Session::new(
            &signatures,
            implicitly_returns_nil,
            underscore_casts,
            stores,
            bindings,
            registry,
            sidecars::module_self_types(base),
            cwd,
        )
        .map_err(|e| error(ruby, e))?;
        Ok(Session(Shared(RefCell::new(Inner {
            session,
            folder: RefCell::new(folder),
            base_dir: base.to_path_buf(),
        }))))
    }

    /// `Session::read_project`, with the string evals the last run folded.
    fn read_project(rb_self: &Session, sources: Vec<String>, literal: Vec<String>) {
        let mut inner = rb_self.0 .0.borrow_mut();
        let folded = steep_check::evals_folds::read(&inner.base_dir).unwrap_or_default();
        inner
            .session
            .read_project(&sources, &literal, folded.into());
    }

    /// `[diagnostics, calls, definitions]` of the file at `path`: each
    /// diagnostic as `[class, range, message]`; how many calls are typed,
    /// untyped and wrong, or nil where the source does not parse; and the
    /// `[name, range]` of each constant and method it defines. A range is
    /// `[first_line, column, last_line, last_column]`, lines 0-based.
    fn report(
        ruby: &Ruby,
        rb_self: &Session,
        source: String,
        path: String,
        registry: &Registry,
    ) -> Result<RArray, Error> {
        let mut inner = rb_self.0 .0.borrow_mut();
        let Inner {
            session, folder, ..
        } = &mut *inner;
        let registry = registry.0 .0.borrow();
        let report = session
            .report(source.as_bytes(), &path, &registry, folder)
            .map_err(|message| error(ruby, message))?;
        let range = |(start, end): session::LspRange| (start.0, start.1, end.0, end.1);
        let diagnostics = ruby.ary_new();
        for diagnostic in report.diagnostics {
            diagnostics.push((
                diagnostic.class,
                range(diagnostic.range),
                diagnostic.message,
            ))?;
        }
        let definitions = ruby.ary_new();
        for (name, at) in report.definitions {
            definitions.push((name, range(at)))?;
        }
        let calls = report
            .calls
            .map(|calls| (calls.typed, calls.untyped, calls.errors));
        let out = ruby.ary_new();
        out.push(diagnostics)?;
        out.push(calls)?;
        out.push(definitions)?;
        Ok(out)
    }

    fn fork_registry(rb_self: &Session) -> Registry {
        Registry(Shared(RefCell::new(
            rb_self.0 .0.borrow().session.fork_registry(),
        )))
    }

    /// The source checked under `path`, or nil where it does not parse.
    fn type_check(
        ruby: &Ruby,
        rb_self: &Session,
        source: String,
        path: String,
        registry: &Registry,
    ) -> Result<Option<Typing>, Error> {
        let mut inner = rb_self.0 .0.borrow_mut();
        let Inner {
            session, folder, ..
        } = &mut *inner;
        let registry = registry.0 .0.borrow();
        let checked = session.check(source.as_bytes(), &path, &registry, folder);
        typing(ruby, session, checked)
    }

    /// `type_check` of what the code at `line`, from 1, and `column`, in
    /// characters, needs, for the `*_at` queries.
    fn check_at(
        ruby: &Ruby,
        rb_self: &Session,
        source: String,
        path: String,
        registry: &Registry,
        line: usize,
        column: usize,
    ) -> Result<Option<Typing>, Error> {
        let mut inner = rb_self.0 .0.borrow_mut();
        let Inner {
            session, folder, ..
        } = &mut *inner;
        let registry = registry.0 .0.borrow();
        let checked = session.check_at(source.as_bytes(), &path, &registry, folder, (line, column));
        typing(ruby, session, checked)
    }

    /// `[locals, ivars, nesting, constant_context, type_params, method]` at
    /// the cursor: a local or an ivar as `[name, type]`, the method as
    /// `[name, [type name, singleton] or nil, method type or nil]`.
    fn scope_at(ruby: &Ruby, rb_self: &Session, typing: &Typing) -> Result<Option<RArray>, Error> {
        let mut inner = rb_self.0 .0.borrow_mut();
        let checked = checked_by(ruby, &inner.session, typing)?;
        let Some(scope) = inner.session.scope_at(checked) else {
            return Ok(None);
        };
        let out = ruby.ary_new();
        out.push(scope.locals)?;
        out.push(scope.ivars)?;
        out.push(scope.nesting)?;
        out.push(scope.constant_context)?;
        out.push(scope.type_params)?;
        out.push(
            scope
                .method
                .map(|method| (method.name, method.defined_on, method.method_type)),
        )?;
        Ok(Some(out))
    }

    /// The type of the node of `kind` at `range`, as `typed_nodes` counts it.
    fn type_at(
        ruby: &Ruby,
        rb_self: &Session,
        typing: &Typing,
        key: (String, [usize; 4]),
    ) -> Result<Option<String>, Error> {
        let mut inner = rb_self.0 .0.borrow_mut();
        let checked = checked_by(ruby, &inner.session, typing)?;
        Ok(inner.session.type_at(checked, &key))
    }

    fn type_names_at(
        ruby: &Ruby,
        rb_self: &Session,
        typing: &Typing,
        key: (String, [usize; 4]),
    ) -> Result<Option<Vec<String>>, Error> {
        let mut inner = rb_self.0 .0.borrow_mut();
        let checked = checked_by(ruby, &inner.session, typing)?;
        Ok(inner.session.type_names_at(checked, &key))
    }

    fn constant_at(
        ruby: &Ruby,
        rb_self: &Session,
        typing: &Typing,
        key: (String, [usize; 4]),
    ) -> Result<Option<String>, Error> {
        let inner = rb_self.0 .0.borrow();
        Ok(checked_by(ruby, &inner.session, typing)?.constant_at(&key))
    }

    /// `[kind, method name, return type, [method type, the type it returns]
    /// or nil, narrowed type or nil, decls, owners]`: the kind as
    /// `MethodCall` names it, the decls as `calls` gives them, the owners each
    /// `[name, singleton]` the receiver is of.
    fn call_at(
        ruby: &Ruby,
        rb_self: &Session,
        typing: &Typing,
        key: (String, [usize; 4]),
    ) -> Result<Option<RArray>, Error> {
        let mut inner = rb_self.0 .0.borrow_mut();
        let checked = checked_by(ruby, &inner.session, typing)?;
        let Some(call) = inner.session.call_at(checked, &key) else {
            return Ok(None);
        };
        let kind = match call.kind {
            CallKind::Typed if call.special => "special",
            CallKind::Typed => "typed",
            CallKind::Error => "error",
            CallKind::NoMethod | CallKind::Untyped | CallKind::Unreachable => "unresolved",
        };
        let out = ruby.ary_new();
        out.push(ruby.to_symbol(kind))?;
        out.push(call.method_name)?;
        out.push(call.return_type)?;
        out.push(call.method_type)?;
        out.push(call.narrowed)?;
        out.push(decls(ruby, call.decls)?)?;
        out.push(call.owners)?;
        Ok(Some(out))
    }

    /// `[[[method type, decls]], owners]`: `Session::call_overloads`.
    fn call_overloads(
        ruby: &Ruby,
        rb_self: &Session,
        typing: &Typing,
        key: (String, [usize; 4]),
        public: bool,
    ) -> Result<(RArray, Vec<Owner>), Error> {
        let mut inner = rb_self.0 .0.borrow_mut();
        let checked = checked_by(ruby, &inner.session, typing)?;
        let found = inner
            .session
            .call_overloads(checked, &key, public)
            .map_err(|e| error(ruby, e.to_string()))?;
        Ok((overloads(ruby, found.overloads)?, found.owners))
    }

    /// `[named, [[name, overloads]], owners]` of the methods `Session::methods_at`
    /// finds from `key`, or from `self` where it is nil.
    fn methods_at(
        ruby: &Ruby,
        rb_self: &Session,
        typing: &Typing,
        key: Option<(String, [usize; 4])>,
        unwrap_optional: bool,
        prefix: String,
        private: bool,
    ) -> Result<Option<(bool, RArray, Vec<Owner>)>, Error> {
        let receiver = match key {
            Some(key) => Receiver::Node {
                key,
                unwrap_optional,
            },
            None => Receiver::SelfType,
        };
        let mut inner = rb_self.0 .0.borrow_mut();
        let checked = checked_by(ruby, &inner.session, typing)?;
        let found = inner
            .session
            .methods_at(checked, &receiver, &prefix, private)
            .map_err(|e| error(ruby, e.to_string()))?;
        let Some(found) = found else { return Ok(None) };
        let methods = ruby.ary_new();
        for (name, of_method) in found.methods {
            methods.push((name, overloads(ruby, of_method)?))?;
        }
        Ok(Some((found.named, methods, found.owners)))
    }

    /// `[kind, first_line, column, last_line, last_column, type, name, method]`
    /// of each typed node, in the order first typed: `type` is `:logic`, the
    /// elements of a tuple as an array, or the text of any other type; `name`
    /// the variable or constant it names, and `method` the `def` it is in.
    fn typed_nodes(ruby: &Ruby, rb_self: &Session, typing: &Typing) -> Result<RArray, Error> {
        let mut inner = rb_self.0 .0.borrow_mut();
        let checked = checked_by(ruby, &inner.session, typing)?;
        let out = ruby.ary_new();
        for node in inner.session.typed_nodes(checked) {
            let row = ruby.ary_new();
            row.push(node.kind)?;
            for at in node.range {
                row.push(at)?;
            }
            row.push(value(ruby, node.answer)?)?;
            row.push(node.name)?;
            row.push(node.method)?;
            out.push(row)?;
        }
        Ok(out)
    }

    /// `[class_name, method_name, singleton, when_true_ivars, when_true_methods]`
    /// of each entry the postconditions inferrer finds, the last two as
    /// `[[name, type]]`.
    /// `[[method name, ivar name]]`: `Session::hash_holders`.
    fn hash_holders(
        ruby: &Ruby,
        rb_self: &Session,
        typing: &Typing,
        class_name: String,
        singleton: bool,
    ) -> Result<Vec<(String, String)>, Error> {
        let inner = rb_self.0 .0.borrow();
        let checked = checked_by(ruby, &inner.session, typing)?;
        Ok(inner.session.hash_holders(checked, &class_name, singleton))
    }

    /// `[confined, stores]`: `Session::hash_uses`.
    fn hash_uses(
        rb_self: &Session,
        registry: &Registry,
        names: Vec<String>,
        singleton: bool,
    ) -> (bool, usize) {
        let inner = rb_self.0 .0.borrow();
        let registry = registry.0 .0.borrow();
        inner.session.hash_uses(&registry, &names, singleton)
    }

    fn postcondition_entries(
        ruby: &Ruby,
        rb_self: &Session,
        typing: &Typing,
    ) -> Result<RArray, Error> {
        let mut inner = rb_self.0 .0.borrow_mut();
        let checked = checked_by(ruby, &inner.session, typing)?;
        let out = ruby.ary_new();
        for entry in inner.session.postcondition_entries(checked) {
            out.push((
                entry.class_name,
                entry.method_name,
                entry.singleton,
                entry.when_true_ivars,
                entry.when_true_methods,
            ))?;
        }
        Ok(out)
    }

    /// The source `typing` checked, annotations in place.
    fn code(ruby: &Ruby, rb_self: &Session, typing: &Typing) -> Result<String, Error> {
        let inner = rb_self.0 .0.borrow();
        let checked = checked_by(ruby, &inner.session, typing)?;
        Ok(steep_check::session::Session::code(checked))
    }

    /// `[kind, first_line, column, last_line, last_column, decls, super_decls]`
    /// of each node with a call, each decls `nil` or `[[name, location]]`,
    /// a location `[buffer, line, column]` or nil.
    fn calls(ruby: &Ruby, rb_self: &Session, typing: &Typing) -> Result<RArray, Error> {
        let inner = rb_self.0 .0.borrow();
        let checked = checked_by(ruby, &inner.session, typing)?;
        let decls = |found: Option<Vec<CallDecl>>| -> Result<Option<RArray>, Error> {
            found.map(|found| decls(ruby, found)).transpose()
        };
        let out = ruby.ary_new();
        for call in steep_check::session::Session::calls(checked) {
            let row = ruby.ary_new();
            row.push(call.kind)?;
            for at in call.range {
                row.push(at)?;
            }
            row.push(decls(call.decls)?)?;
            row.push(decls(call.super_decls)?)?;
            out.push(row)?;
        }
        Ok(out)
    }

    /// `[singleton, owner, name, type, block mismatch, block body]` of each
    /// `def`, in the order first typed: `type` is nil for a `def` with no
    /// body; the last two are the types a body ending on `map`/`collect`
    /// reads.
    fn method_returns(ruby: &Ruby, rb_self: &Session, typing: &Typing) -> Result<RArray, Error> {
        let mut inner = rb_self.0 .0.borrow_mut();
        let checked = checked_by(ruby, &inner.session, typing)?;
        let found = inner
            .session
            .method_returns(checked)
            .map_err(|e| error(ruby, e))?;
        let out = ruby.ary_new();
        for row in found {
            let optional = |formatted: Option<Formatted>| -> Result<Option<Value>, Error> {
                formatted
                    .map(|formatted| value(ruby, formatted))
                    .transpose()
            };
            out.push((
                row.singleton,
                row.owner,
                row.name,
                optional(row.answer)?,
                optional(row.block_mismatch)?,
                optional(row.block_body)?,
            ))?;
        }
        Ok(out)
    }

    /// rbs_infer's `accepts?`, `refinement?` or `literal_refinement?`, named by
    /// `relation`: nil where either type cannot be compared.
    fn relation(
        ruby: &Ruby,
        rb_self: &Session,
        relation: String,
        declared: String,
        value: String,
    ) -> Result<Option<bool>, Error> {
        use steep_check::type_relations::Relation;
        let relation = match relation.as_str() {
            "accepts" => Relation::Accepts,
            "refinement" => Relation::Refinement,
            "literal_refinement" => Relation::LiteralRefinement,
            other => return Err(error(ruby, format!("no relation {other}"))),
        };
        let mut inner = rb_self.0 .0.borrow_mut();
        inner
            .session
            .relation(relation, &declared, &value)
            .map_err(|e| error(ruby, e))
    }

    fn self_method(
        ruby: &Ruby,
        rb_self: &Session,
        typing: &Typing,
    ) -> Result<Option<String>, Error> {
        let inner = rb_self.0 .0.borrow();
        Ok(inner
            .session
            .self_method(checked_by(ruby, &inner.session, typing)?))
    }

    /// `[begin, end]`, in characters, of each branch found unreachable.
    fn unreachable_branches(
        ruby: &Ruby,
        rb_self: &Session,
        typing: &Typing,
    ) -> Result<Vec<(usize, usize)>, Error> {
        let inner = rb_self.0 .0.borrow();
        Ok(inner
            .session
            .unreachable_branches(checked_by(ruby, &inner.session, typing)?))
    }

    /// `{ method => self type }` of each callback refining `self` before it.
    fn callback_self_types(
        ruby: &Ruby,
        rb_self: &Session,
        class_name: String,
    ) -> Result<RHash, Error> {
        let inner = rb_self.0 .0.borrow();
        let out = ruby.hash_new();
        for entry in inner.session.stores().callbacks.entries(&class_name) {
            let Some(applies_self) = &entry.applies_self else {
                continue;
            };
            for method in &entry.runs_before {
                if out.get(method.as_str()).is_none() {
                    out.aset(method.as_str(), applies_self.as_str())?;
                }
            }
        }
        Ok(out)
    }

    /// `{ method => { ivar => type } }` of what each method of the class
    /// always leaves set.
    fn postcondition_established_ivars(
        ruby: &Ruby,
        rb_self: &Session,
        class_name: String,
    ) -> Result<RHash, Error> {
        let inner = rb_self.0 .0.borrow();
        let key = class_name.strip_prefix("::").unwrap_or(&class_name);
        let out = ruby.hash_new();
        for entry in &inner.session.stores().postconditions.entries {
            let Some(branch) = &entry.unconditional else {
                continue;
            };
            if entry.class_name != key
                || branch.ivars.is_empty()
                || out.get(entry.method_name.as_str()).is_some()
            {
                continue;
            }
            let ivars = ruby.hash_new();
            for (ivar, ty) in &branch.ivars {
                ivars.aset(ivar.as_str(), ty.as_str())?;
            }
            out.aset(entry.method_name.as_str(), ivars)?;
        }
        Ok(out)
    }

    /// `{ method => [[param, pattern, [[ivar, type or nil], ...]], ...] }`.
    fn argument_entry_partitions(
        ruby: &Ruby,
        rb_self: &Session,
        class_name: String,
    ) -> Result<RHash, Error> {
        let inner = rb_self.0 .0.borrow();
        let key = class_name.strip_prefix("::").unwrap_or(&class_name);
        let out = ruby.hash_new();
        for ((klass, method), partitions) in
            &inner.session.stores().postconditions.argument_entry_facts
        {
            if klass != key {
                continue;
            }
            for partition in partitions
                .iter()
                .filter(|partition| !partition.ivars.is_empty())
            {
                let rows: RArray = match out.get(method.as_str()) {
                    Some(rows) => RArray::try_convert(rows)?,
                    None => {
                        let rows = ruby.ary_new();
                        out.aset(method.as_str(), rows)?;
                        rows
                    }
                };
                rows.push((
                    partition.param_name.as_str(),
                    partition.pattern.as_str(),
                    partition.ivars.clone(),
                ))?;
            }
        }
        Ok(out)
    }

    fn unreached_definitions(rb_self: &Session) -> Vec<String> {
        let inner = rb_self.0 .0.borrow();
        inner
            .session
            .stores()
            .postconditions
            .unreached_definitions
            .iter()
            .cloned()
            .collect()
    }

    /// `CallSelves.types`, each type as `typed_nodes` writes it.
    fn call_self_types(ruby: &Ruby, rb_self: &Session, typing: &Typing) -> Result<RArray, Error> {
        let mut inner = rb_self.0 .0.borrow_mut();
        let checked = checked_by(ruby, &inner.session, typing)?;
        let found = inner
            .session
            .call_self_types(checked)
            .map_err(|e| error(ruby, e))?;
        rows(ruby, found)
    }
}

fn typing(
    ruby: &Ruby,
    session: &session::Session,
    checked: Result<session::Checked, CheckError>,
) -> Result<Option<Typing>, Error> {
    match checked {
        Ok(checked) => Ok(Some(Typing(Shared((session.identity(), checked))))),
        Err(CheckError::Unparsed(_)) => Ok(None),
        Err(CheckError::Failed(message)) => Err(error(ruby, message)),
    }
}

fn decls(ruby: &Ruby, found: Vec<CallDecl>) -> Result<RArray, Error> {
    let out = ruby.ary_new();
    for decl in found {
        out.push((decl.name, decl.location))?;
    }
    Ok(out)
}

fn overloads(ruby: &Ruby, found: Vec<OverloadAt>) -> Result<RArray, Error> {
    let out = ruby.ary_new();
    for overload in found {
        out.push((overload.method_type, decls(ruby, overload.decls)?))?;
    }
    Ok(out)
}

fn checked_by<'t>(
    ruby: &Ruby,
    session: &session::Session,
    typing: &'t Typing,
) -> Result<&'t session::Checked, Error> {
    let (identity, checked) = &typing.0 .0;
    if !Rc::ptr_eq(identity, &session.identity()) {
        return Err(error(ruby, "a typing of another session"));
    }
    Ok(checked)
}

fn rows(ruby: &Ruby, found: Vec<([usize; 4], Formatted)>) -> Result<RArray, Error> {
    let out = ruby.ary_new();
    for (range, formatted) in found {
        let row = ruby.ary_new();
        for at in range {
            row.push(at)?;
        }
        row.push(value(ruby, formatted)?)?;
        out.push(row)?;
    }
    Ok(out)
}

fn value(ruby: &Ruby, formatted: Formatted) -> Result<Value, Error> {
    Ok(match formatted {
        Formatted::Logic => ruby.to_symbol("logic").as_value(),
        Formatted::Text(text) => ruby.str_new(&text).as_value(),
        Formatted::Tuple(elements) => {
            let array = ruby.ary_new();
            for element in elements {
                array.push(value(ruby, element)?)?;
            }
            array.as_value()
        }
    })
}

#[magnus::init]
fn init(ruby: &Ruby) -> Result<(), Error> {
    let module = ruby.define_module("SteepRust")?;
    module.define_singleton_method("parse_summary", function!(parse_summary, 1))?;
    module.define_singleton_method("resolve_type_names", function!(resolve_type_names, 1))?;
    module.define_singleton_method("marker_name_for", function!(marker_name_for, 2))?;
    module.define_singleton_method("pascal_case", function!(pascal_case, 1))?;
    module.define_singleton_method("valid_method_name?", function!(valid_method_name, 1))?;
    module.define_singleton_method("local_aliases", function!(local_aliases, 2))?;
    module.define_singleton_method("inject_annotations", function!(inject_annotations, 3))?;
    module.define_singleton_method("inject_defs", function!(inject_defs, 3))?;
    inference::define(module)?;
    let session = module.define_class("Session", ruby.class_object())?;
    session.define_singleton_method("new", function!(Session::new, 5))?;
    session.define_singleton_method("unloaded", function!(Session::unloaded, 3))?;
    session.define_method("validate", method!(Session::validate, 1))?;
    session.define_method("reload", method!(Session::reload, 1))?;
    session.define_method("type_check", method!(Session::type_check, 3))?;
    session.define_method("check_at", method!(Session::check_at, 5))?;
    session.define_method("scope_at", method!(Session::scope_at, 1))?;
    session.define_method("type_at", method!(Session::type_at, 2))?;
    session.define_method("type_names_at", method!(Session::type_names_at, 2))?;
    session.define_method("constant_at", method!(Session::constant_at, 2))?;
    session.define_method("call_at", method!(Session::call_at, 2))?;
    session.define_method("call_overloads", method!(Session::call_overloads, 3))?;
    session.define_method("methods_at", method!(Session::methods_at, 5))?;
    session.define_method("read_project", method!(Session::read_project, 2))?;
    session.define_method("report", method!(Session::report, 3))?;
    session.define_method("fork_registry", method!(Session::fork_registry, 0))?;
    session.define_method("typed_nodes", method!(Session::typed_nodes, 1))?;
    session.define_method("self_method", method!(Session::self_method, 1))?;
    session.define_method("code", method!(Session::code, 1))?;
    session.define_method(
        "postcondition_entries",
        method!(Session::postcondition_entries, 1),
    )?;
    session.define_method("calls", method!(Session::calls, 1))?;
    session.define_method("hash_holders", method!(Session::hash_holders, 3))?;
    session.define_method("hash_uses", method!(Session::hash_uses, 3))?;
    session.define_method("relation", method!(Session::relation, 3))?;
    session.define_method("method_returns", method!(Session::method_returns, 1))?;
    session.define_method(
        "unreachable_branches",
        method!(Session::unreachable_branches, 1),
    )?;
    session.define_method(
        "callback_self_types",
        method!(Session::callback_self_types, 1),
    )?;
    session.define_method(
        "postcondition_established_ivars",
        method!(Session::postcondition_established_ivars, 1),
    )?;
    session.define_method(
        "argument_entry_partitions",
        method!(Session::argument_entry_partitions, 1),
    )?;
    session.define_method(
        "unreached_definitions",
        method!(Session::unreached_definitions, 0),
    )?;
    session.define_method("call_self_types", method!(Session::call_self_types, 1))?;
    module.define_class("Typing", ruby.class_object())?;
    let registry = module.define_class("LiteralRegistry", ruby.class_object())?;
    registry.define_method("ingest_source", method!(Registry::ingest_source, 2))?;
    registry.define_method("to_a", method!(Registry::to_a, 0))?;
    Ok(())
}
