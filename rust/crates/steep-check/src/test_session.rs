//! A `Session` over a small core library and sources written to disk, as
//! the extension builds one, with nothing read from Ruby.

use std::cell::RefCell;
use std::path::PathBuf;
use std::rc::Rc;

use crate::constructor_bindings::registry::ConstructorBindingRegistry;
use crate::constructor_bindings::uses::ElementNames;
use crate::literal::NoFolding;
use crate::literal_method_registry::{LiteralMethodRegistry, Tables};
use crate::module_self_types::ModuleSelfTypes;
use crate::session::{Checked, Session, Stores};

pub(crate) const CORE: &str = r#"
class BasicObject
  def initialize: () -> void
  def !: () -> bool
  def ==: (untyped) -> bool
end
class Object < BasicObject
  include Kernel
  def nil?: () -> bool
  def is_a?: (Module) -> bool
end
module Kernel : BasicObject
  def to_s: () -> String
  def puts: (*untyped) -> nil
  def raise: (?String) -> bot
end
class Module
  def name: () -> String?
end
class Class < Module
  def new: () -> untyped
end
class String
  def size: () -> Integer
  def upcase: () -> String
  def +: (String) -> String
end
class Symbol
end
class Integer
  def +: (Integer) -> Integer
  def to_s: () -> String
  def >: (Integer) -> bool
end
class Float
end
class NilClass
end
class TrueClass
end
class FalseClass
end
class Proc
end
module Enumerable[unchecked out E]
end
class Array[unchecked out E]
  include Enumerable[E]
  def first: () -> E?
  def map: [U] () { (E) -> U } -> Array[U]
  def size: () -> Integer
end
class Hash[unchecked out K, unchecked out V]
  include Enumerable[[K, V]]
  def []: (K) -> V?
  def []=: (K, V) -> V
  def store: (K, V) -> V
  def key?: (K) -> bool
end
"#;

pub(crate) struct TestSession {
    pub session: Session,
    pub registry: LiteralMethodRegistry,
    dir: PathBuf,
}

impl TestSession {
    /// `signatures` on top of `CORE`, and `sources` (path and text) as the
    /// project's corpus.
    pub fn new(signatures: &str, sources: &[(&str, &str)]) -> TestSession {
        let dir = std::env::temp_dir().join(format!(
            "steep-check-test-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let paths: Vec<String> = sources
            .iter()
            .map(|(path, text)| {
                let path = dir.join(path);
                std::fs::write(&path, text).unwrap();
                path.to_string_lossy().into_owned()
            })
            .collect();
        let mut bindings = ConstructorBindingRegistry::new(
            crate::evals_folds::Assumed::default(),
            ElementNames::default(),
        );
        bindings.build(&paths);
        let mut registry = LiteralMethodRegistry::new(Rc::new(Tables::default()));
        for path in &paths {
            registry.ingest(std::path::Path::new(path));
        }
        let rbs = vec![
            ("core.rbs".to_string(), CORE.to_string()),
            ("test.rbs".to_string(), signatures.to_string()),
        ];
        let session = Session::new(
            &rbs,
            false,
            false,
            Stores::default(),
            bindings,
            registry.fork(),
            ModuleSelfTypes::from_raw(None),
            dir.to_string_lossy().into_owned(),
        )
        .unwrap_or_else(|e| panic!("session: {e}"));
        TestSession {
            session,
            registry,
            dir,
        }
    }

    /// `code` checked at `cursor`, a line from 1 and a column.
    pub fn check_at(&mut self, path: &str, code: &str, cursor: (usize, usize)) -> Checked {
        match self.session.check_at(
            code.as_bytes(),
            path,
            &self.registry,
            &RefCell::new(NoFolding),
            cursor,
        ) {
            Ok(checked) => checked,
            Err(_) => panic!("{path} did not check"),
        }
    }

    pub fn check(&mut self, path: &str, code: &str) -> Checked {
        match self.session.check(
            code.as_bytes(),
            path,
            &self.registry,
            &RefCell::new(NoFolding),
        ) {
            Ok(checked) => checked,
            Err(_) => panic!("{path} did not check"),
        }
    }
}

impl Drop for TestSession {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}
