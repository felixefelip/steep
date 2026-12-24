//! The Rust port as a Ruby extension (felixefelip/steep#818): the RBS reader,
//! and a `Session` that checks sources on demand the way rbs_infer's
//! `SteepBridge` checks them through `TypeCheckService.type_check`
//! (felixefelip/steep#929).

use std::cell::RefCell;
use std::path::Path;
use std::rc::Rc;

use magnus::{function, method, prelude::*, Error, RArray, Ruby, Value};
use steep_check::constructor_bindings::registry::ConstructorBindingRegistry;
use steep_check::constructor_bindings::uses::ElementNames;
use steep_check::literal_method_registry::LiteralMethodRegistry;
use steep_check::module_self_types::ModuleSelfTypes;
use steep_check::session::{self, CheckError, Formatted, Stores};
use steep_ruby::RubyFolder;

fn parse_summary(ruby: &Ruby, source: String) -> Result<String, Error> {
    steep_rbs::summarize(&source)
        .map(|summary| steep_rbs::render(&summary))
        .map_err(|message| Error::new(ruby.exception_arg_error(), message))
}

fn resolve_type_names(source: String) -> Option<bool> {
    steep_rbs::resolve_type_names(&source)
}

struct Inner {
    session: session::Session,
    folder: RefCell<RubyFolder>,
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
    fn ingest_source(&self, source: String, path_name: String) {
        self.0
             .0
            .borrow_mut()
            .ingest_source(source.as_bytes(), &path_name);
    }
}

#[magnus::wrap(class = "SteepRust::Typing", free_immediately)]
struct Typing(Shared<(Rc<()>, session::Checked)>);

fn error(ruby: &Ruby, message: impl Into<String>) -> Error {
    Error::new(ruby.exception_runtime_error(), message.into())
}

fn strings(ruby: &Ruby, code: &str) -> Result<Vec<String>, Error> {
    steep_ruby::toplevel::<RArray>(ruby, code)?.to_vec()
}

impl Session {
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
        let stores = Stores {
            postconditions: folder.postconditions(base).map_err(|e| error(ruby, e))?.1,
            specializations: folder.specializations(base).map_err(|e| error(ruby, e))?,
            contracts: folder.contracts(base).map_err(|e| error(ruby, e))?,
            callbacks: folder.callbacks(base).map_err(|e| error(ruby, e))?,
        };
        let elements = ElementNames {
            names: strings(ruby, "Steep::ElementReads::NAMES.map(&:to_s)")?
                .into_iter()
                .collect(),
            receiver_names: strings(ruby, "Steep::ElementReads::RECEIVER_NAMES.map(&:to_s)")?
                .into_iter()
                .collect(),
        };
        let mut bindings =
            ConstructorBindingRegistry::new(steep_check::evals_folds::Assumed::default(), elements);
        bindings.build(&sources);
        let tables = Rc::new(folder.tables().map_err(|e| error(ruby, e))?);
        let mut registry = LiteralMethodRegistry::new(tables);
        for path in sources.iter().map(Path::new) {
            if path.is_file() && path.extension().is_none_or(|ext| ext != "erb") {
                registry.ingest(path);
            }
        }
        let module_self_types = folder
            .yaml_file(&base.join(steep_check::module_self_types::SIDECAR_PATH))
            .map_err(|e| error(ruby, e))?;
        let cwd = std::env::current_dir()
            .map_err(|e| error(ruby, e.to_string()))?
            .to_string_lossy()
            .into_owned();
        let session = session::Session::new(
            &signatures,
            implicitly_returns_nil,
            underscore_casts,
            stores,
            bindings,
            registry,
            ModuleSelfTypes::from_raw(module_self_types.as_ref()),
            cwd,
        )
        .map_err(|e| error(ruby, e))?;
        Ok(Session(Shared(RefCell::new(Inner {
            session,
            folder: RefCell::new(folder),
        }))))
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
        let Inner { session, folder } = &mut *inner;
        let registry = registry.0 .0.borrow();
        match session.check(source.as_bytes(), &path, &registry, folder) {
            Ok(checked) => Ok(Some(Typing(Shared((session.identity(), checked))))),
            Err(CheckError::Unparsed) => Ok(None),
            Err(CheckError::Failed(message)) => Err(error(ruby, message)),
        }
    }

    /// `[first_line, column, last_line, last_column, type]` of each typed
    /// expression, in the order first typed: `type` is `:logic`, the
    /// elements of a tuple as an array, or the text of any other type.
    fn expression_types(ruby: &Ruby, rb_self: &Session, typing: &Typing) -> Result<RArray, Error> {
        let mut inner = rb_self.0 .0.borrow_mut();
        let checked = checked_by(ruby, &inner.session, typing)?;
        rows(ruby, inner.session.expression_types(checked))
    }

    /// `CallSelves.types`, as `expression_types` writes each.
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
    let session = module.define_class("Session", ruby.class_object())?;
    session.define_singleton_method("new", function!(Session::new, 5))?;
    session.define_method("type_check", method!(Session::type_check, 3))?;
    session.define_method("fork_registry", method!(Session::fork_registry, 0))?;
    session.define_method("expression_types", method!(Session::expression_types, 1))?;
    session.define_method("call_self_types", method!(Session::call_self_types, 1))?;
    module.define_class("Typing", ruby.class_object())?;
    let registry = module.define_class("LiteralRegistry", ruby.class_object())?;
    registry.define_method("ingest_source", method!(Registry::ingest_source, 2))?;
    Ok(())
}
