//! The Ruby a Rust check calls into, embedded: the fork's literal intrinsics
//! fold a literal by running the Ruby core method itself on its value
//! (`LiteralIntrinsics.fold_values`), and so does the port (#818).

#[cfg(feature = "embed")]
use magnus::embed::Cleanup;
use magnus::{prelude::*, RModule, Ruby};
use std::path::{Path, PathBuf};
use steep_check::literal::{Folder, Value};
use steep_check::literal_method_registry::Tables;
use steep_check::postconditions::{Parsed, Raw, Store, SIDECAR_NAME};
use steep_types::TypeId;

/// Encodes values for the bridge, one space-separated token each: `i<n>`,
/// `s<hex>`, `y<hex>`, `t`, `f`, `n`, `a<count>` followed by its elements,
/// `m<module name>`, `g<first>_<last>_<exclusive>`.
const BRIDGE: &str = r#"
module SteepRustFold
  module_function

  def decode(tokens)
    token = tokens.shift
    case token[0]
    when "i" then Integer(token[1..])
    when "s" then [token[1..]].pack("H*").force_encoding(Encoding::UTF_8)
    when "y" then [token[1..]].pack("H*").force_encoding(Encoding::UTF_8).to_sym
    when "t" then true
    when "f" then false
    when "n" then nil
    when "a" then Array.new(Integer(token[1..])) { decode(tokens) }
    when "e" then ::Set.new(Array.new(Integer(token[1..])) { decode(tokens) })
    when "m" then Object.const_get(token[1..])
    when "h" then Steep::LiteralIntrinsics::Held.new(Integer(token[1..]))
    when "g"
      first, last, exclusive = token[1..].split("_", 3)
      ::Range.new(first.empty? ? nil : Integer(first), last.empty? ? nil : Integer(last), exclusive == "1")
    when "r"
      options, source = token[1..].split("_", 2)
      ::Regexp.new([source].pack("H*").force_encoding(Encoding::UTF_8), Integer(options), timeout: Steep::LiteralIntrinsics::REGEXP_TIMEOUT)
    end
  end

  def encode(value, out)
    case value
    when Integer then out << "i#{value}"
    when String then out << "s#{value.b.unpack1("H*")}"
    when Symbol then out << "y#{value.to_s.b.unpack1("H*")}"
    when true then out << "t"
    when false then out << "f"
    when nil then out << "n"
    when Array
      out << "a#{value.size}"
      value.each { encode(_1, out) }
    when ::Set
      out << "e#{value.size}"
      value.sort_by { Steep::LiteralIntrinsics.send(:folded_type, _1).to_s }.each { encode(_1, out) }
    when ::Regexp then out << "r#{value.options}_#{value.source.b.unpack1("H*")}"
    when Steep::LiteralIntrinsics::Held then out << "h#{value.type}"
    else raise ArgumentError, "no literal for #{value.class}"
    end
  end

  REGISTRY = Steep::Project::LiteralMethodRegistry.new

  def regexp_options(source, flags)
    ::Regexp.new([source].pack("H*").force_encoding(Encoding::UTF_8), Integer(flags)).options.to_s
  rescue RegexpError
    ""
  end

  # `LiteralMethodRegistry::TABLES`, as `Tables::read` reads them.
  def tables
    registry = Steep::Project::LiteralMethodRegistry
    out = []
    registry::TABLES.each do |table|
      out << "T #{table.name}"
      table.watched_keys.sort.each { out << "W #{_1}" }
      table::ENTRIES.keys.sort.each { out << "O #{_1}" }
      registry::CORE_CLASSES.sort.each { |owner| table.method_keys_for(owner).sort.each { out << "M #{owner} #{_1}" } }
      table::ENTRIES.sort.each do |key, entry|
        entry.depends_on.each { out << "X #{key} #{_1}" } if entry.respond_to?(:depends_on) && entry.depends_on
      end
    end
    Steep::ReflectionIntrinsics.dispatched_names.sort.each { out << "D #{_1}" }
    out.join("\n")
  end

  # A sidecar as `YAML.safe_load` reads it, as `decode_yaml` reads it back;
  # "x" where Psych refuses it.
  def yaml(path)
    out = []
    yaml_encode(YAML.safe_load(File.read(path), aliases: true), out)
    out.join(" ")
  rescue Psych::Exception, LoadError
    "x"
  end

  def yaml_encode(value, out)
    case value
    when Hash
      out << "h#{value.size}"
      value.each { |k, v| yaml_encode(k, out); yaml_encode(v, out) }
    when Array
      out << "a#{value.size}"
      value.each { yaml_encode(_1, out) }
    when String then out << "s#{value.b.unpack1("H*")}"
    when Integer then out << "i#{value}"
    when true then out << "t"
    when false then out << "f"
    when nil then out << "n"
    else out << "o#{value.to_s.b.unpack1("H*")}"
    end
  end

  def scan_matches(string, pattern)
    string = decode(string.split(" "))
    pattern = decode(pattern.split(" "))
    found = []
    string.scan(pattern) do
      match = Regexp.last_match or raise
      found << [match.pre_match, match.post_match, *match.to_a]
    end
    return "" if found.size > Steep::LiteralIntrinsics::MAX_COLLECTION_SIZE

    out = []
    encode(found, out)
    "=" + out.join(" ")
  rescue Regexp::TimeoutError
    ""
  end

  def self_independent(key)
    Steep::LiteralIntrinsics.self_independent?(key, override_registry: REGISTRY) ? "1" : ""
  end

  def call(key, receiver, arguments)
    if receiver.empty?
      return "" unless Steep::LiteralIntrinsics::ENTRIES[key]&.module_function
      receiver_value = nil
    else
      receiver_value = decode(receiver.split(" "))
    end
    tokens = arguments.split(" ")
    values = []
    values << decode(tokens) until tokens.empty?
    folded = Steep::LiteralIntrinsics.fold_values(key: key, receiver: receiver_value, arguments: values, override_registry: REGISTRY)
    return "" unless folded

    out = []
    encode(folded.first, out)
    "=" + out.join(" ")
  rescue ArgumentError
    ""
  end
end
"#;

/// `code` evaluated at the top level, whatever Ruby frame calls into Rust:
/// `Ruby#eval` would read and define constants in the caller's scope.
pub fn toplevel<T: magnus::TryConvert>(ruby: &Ruby, code: &str) -> Result<T, magnus::Error> {
    ruby.class_object().funcall("class_eval", (code,))
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(text: &str) -> Option<Vec<u8>> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(text.get(i..i + 2)?, 16).ok())
        .collect()
}

/// `helds`: the types of the `Held` values, each sent as its index.
fn encode(value: &Value, out: &mut Vec<String>, helds: &mut Vec<TypeId>) {
    match value {
        Value::Int(text) => out.push(format!("i{text}")),
        Value::Str(bytes) => out.push(format!("s{}", hex(bytes))),
        Value::Sym(bytes) => out.push(format!("y{}", hex(bytes))),
        Value::Bool(true) => out.push("t".to_string()),
        Value::Bool(false) => out.push("f".to_string()),
        Value::Nil => out.push("n".to_string()),
        Value::Array(values) => {
            out.push(format!("a{}", values.len()));
            for v in values {
                encode(v, out, helds);
            }
        }
        Value::Module(name) => out.push(format!("m{}", name.trim_start_matches("::"))),
        Value::Regexp(source, options) => out.push(format!("r{options}_{}", hex(source))),
        Value::Range(first, last, exclusive) => out.push(format!(
            "g{}_{}_{}",
            first.as_deref().unwrap_or(""),
            last.as_deref().unwrap_or(""),
            u8::from(*exclusive)
        )),
        Value::Held(ty) => {
            out.push(format!("h{}", helds.len()));
            helds.push(*ty);
        }
        Value::Set(values) => {
            out.push(format!("e{}", values.len()));
            for v in values {
                encode(v, out, helds);
            }
        }
    }
}

fn decode<'t>(tokens: &mut impl Iterator<Item = &'t str>, helds: &[TypeId]) -> Option<Value> {
    let token = tokens.next()?;
    let (tag, rest) = token.split_at(1);
    Some(match tag {
        "i" => Value::Int(rest.to_string()),
        "s" => Value::Str(unhex(rest)?),
        "y" => Value::Sym(unhex(rest)?),
        "t" => Value::Bool(true),
        "f" => Value::Bool(false),
        "n" => Value::Nil,
        "a" => {
            let count: usize = rest.parse().ok()?;
            Value::Array(
                (0..count)
                    .map(|_| decode(tokens, helds))
                    .collect::<Option<_>>()?,
            )
        }
        "e" => {
            let count: usize = rest.parse().ok()?;
            Value::Set(
                (0..count)
                    .map(|_| decode(tokens, helds))
                    .collect::<Option<_>>()?,
            )
        }
        "g" => {
            let mut bounds = rest.splitn(3, '_');
            let mut bound = || {
                bounds
                    .next()
                    .map(|b| (!b.is_empty()).then(|| b.to_string()))
            };
            let (first, last) = (bound()?, bound()?);
            Value::Range(first, last, bounds.next()? == "1")
        }
        "r" => {
            let (options, source) = rest.split_once('_')?;
            Value::Regexp(unhex(source)?, options.parse().ok()?)
        }
        "h" => Value::Held(*helds.get(rest.parse::<usize>().ok()?)?),
        _ => return None,
    })
}

/// `Dir.glob("**/.steep_postconditions.yml")` below `dir`: no hidden
/// directory, and no symlinked one followed.
fn sidecars(dir: &Path, found: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        let Ok(kind) = entry.file_type() else {
            continue;
        };
        if kind.is_dir() && !name.to_string_lossy().starts_with('.') {
            sidecars(&path, found);
        } else if !kind.is_dir() && name == SIDECAR_NAME {
            found.push(path);
        }
    }
}

fn decode_yaml<'t>(tokens: &mut impl Iterator<Item = &'t str>) -> Option<Raw> {
    let token = tokens.next()?;
    let (tag, rest) = token.split_at(1);
    Some(match tag {
        "h" => {
            let size: usize = rest.parse().ok()?;
            let mut pairs = Vec::with_capacity(size);
            for _ in 0..size {
                let key = decode_yaml(tokens)?;
                pairs.push((key, decode_yaml(tokens)?));
            }
            Raw::Hash(pairs)
        }
        "a" => {
            let size: usize = rest.parse().ok()?;
            Raw::Array(
                (0..size)
                    .map(|_| decode_yaml(tokens))
                    .collect::<Option<_>>()?,
            )
        }
        "s" => Raw::Str(String::from_utf8(unhex(rest)?).ok()?),
        "i" => Raw::Int(rest.parse().ok()?),
        "t" => Raw::Bool(true),
        "f" => Raw::Bool(false),
        "n" => Raw::Nil,
        "o" => Raw::Other(String::from_utf8(unhex(rest)?).ok()?),
        _ => return None,
    })
}

/// A Ruby with the fork's `steep` loaded: embedded in this process, or the
/// one an extension is loaded into.
pub struct RubyFolder {
    #[cfg(feature = "embed")]
    _cleanup: Option<Cleanup>,
}

impl RubyFolder {
    /// Starts Ruby, sets up the bundle of the repository `steep_lib` is the
    /// `lib` of, and loads `steep` from it.
    ///
    /// # Safety
    /// Call once, from the main thread, before any other Ruby call.
    #[cfg(feature = "embed")]
    pub unsafe fn start(steep_lib: &str) -> Result<RubyFolder, String> {
        let cleanup = unsafe { magnus::embed::init() };
        let ruby = Ruby::get().map_err(|e| e.to_string())?;
        let gemfile = format!("{steep_lib}/../Gemfile");
        let setup = format!(
            "ENV['BUNDLE_GEMFILE'] = {gemfile:?}; require 'bundler/setup'; $LOAD_PATH.unshift({steep_lib:?}); require 'steep'; {BRIDGE}; true"
        );
        toplevel::<bool>(&ruby, &setup).map_err(|e| e.to_string())?;
        Ok(RubyFolder {
            _cleanup: Some(cleanup),
        })
    }

    /// The Ruby this extension is loaded into, which has loaded `steep`.
    pub fn attached(ruby: &Ruby) -> Result<RubyFolder, String> {
        let once = format!("unless defined?(::SteepRustFold)\n{BRIDGE}\nend; true");
        toplevel::<bool>(ruby, &once).map_err(|e| e.to_string())?;
        Ok(RubyFolder {
            #[cfg(feature = "embed")]
            _cleanup: None,
        })
    }

    /// The intrinsic tables the fork's Ruby declares, for a
    /// `LiteralMethodRegistry`.
    pub fn tables(&self) -> Result<Tables, String> {
        let ruby = Ruby::get().map_err(|e| e.to_string())?;
        let module: RModule = toplevel(&ruby, "SteepRustFold").map_err(|e| e.to_string())?;
        let text: String = module.funcall("tables", ()).map_err(|e| e.to_string())?;
        Ok(Tables::read(&text))
    }

    /// `Postconditions.load(base_dir)`: every `sig/**/.steep_postconditions.yml`
    /// under `base_dir`, read by Psych in the order of their sorted paths.
    pub fn postconditions(&self, base_dir: &Path) -> Result<(Vec<PathBuf>, Store), String> {
        let ruby = Ruby::get().map_err(|e| e.to_string())?;
        let module: RModule = toplevel(&ruby, "SteepRustFold").map_err(|e| e.to_string())?;
        let mut paths = Vec::new();
        sidecars(&base_dir.join("sig"), &mut paths);
        paths.sort_by(|a, b| {
            a.as_os_str()
                .as_encoded_bytes()
                .cmp(b.as_os_str().as_encoded_bytes())
        });
        let mut files = Vec::new();
        for path in &paths {
            let text: String = module
                .funcall("yaml", (path.to_string_lossy().to_string(),))
                .map_err(|e| e.to_string())?;
            if text == "x" {
                continue;
            }
            let mut tokens = text.split(' ').filter(|t| !t.is_empty());
            files.push(decode_yaml(&mut tokens).ok_or("a sidecar's YAML")?);
        }
        let mut types = steep_types::Types::new();
        let mut parse = |text: &str| match steep_rbs::fragment::parse_type(text, false, &mut types)
        {
            Ok(Some(_)) => Parsed::Type,
            Ok(None) => Parsed::Empty,
            Err(_) => Parsed::Error,
        };
        Ok((paths, Store::load(&files, &mut parse)))
    }

    /// `YAML.safe_load(path, aliases: true)`, as a `Raw`: `None` where the
    /// file is missing or does not parse.
    pub fn yaml_file(&self, path: &Path) -> Result<Option<Raw>, String> {
        if !path.is_file() {
            return Ok(None);
        }
        let ruby = Ruby::get().map_err(|e| e.to_string())?;
        let module: RModule = toplevel(&ruby, "SteepRustFold").map_err(|e| e.to_string())?;
        let text: String = module
            .funcall("yaml", (path.to_string_lossy().to_string(),))
            .map_err(|e| e.to_string())?;
        if text == "x" {
            return Ok(None);
        }
        let mut tokens = text.split(' ').filter(|t| !t.is_empty());
        Ok(decode_yaml(&mut tokens))
    }

    /// `Specializations.load(base_dir)`: the sidecar and the harvested
    /// bodies.
    pub fn specializations(
        &self,
        base_dir: &Path,
    ) -> Result<steep_check::specializations::Store, String> {
        let sidecar = self.yaml_file(&base_dir.join(steep_check::specializations::SIDECAR_PATH))?;
        let harvested =
            self.yaml_file(&base_dir.join(steep_check::specializations::HARVESTED_PATH))?;
        Ok(steep_check::specializations::Store::from_raw(
            sidecar.as_ref(),
            harvested.as_ref(),
            &base_dir.to_string_lossy(),
        ))
    }

    /// `Contracts.load(base_dir)`.
    pub fn contracts(&self, base_dir: &Path) -> Result<steep_check::contracts::Store, String> {
        let path = std::path::absolute(base_dir.join(steep_check::contracts::SIDECAR_PATH))
            .map_err(|e| e.to_string())?;
        let sidecar = self.yaml_file(&path)?;
        Ok(sidecar
            .as_ref()
            .map(|raw| steep_check::contracts::Store::from_raw(raw, &path.to_string_lossy()))
            .unwrap_or_default())
    }

    /// `Callbacks.load(base_dir)`: every `sig/**/.steep_callbacks.yml`, in
    /// path order.
    pub fn callbacks(&self, base_dir: &Path) -> Result<steep_check::callbacks::Store, String> {
        let ruby = Ruby::get().map_err(|e| e.to_string())?;
        let pattern = base_dir
            .join("sig/**")
            .join(steep_check::callbacks::SIDECAR_NAME);
        let paths: Vec<String> = toplevel::<magnus::RArray>(
            &ruby,
            &format!("Dir.glob({:?}).sort", pattern.to_string_lossy()),
        )
        .and_then(|paths| paths.to_vec())
        .map_err(|e| e.to_string())?;
        let mut raws = Vec::new();
        for path in paths {
            if let Some(raw) = self.yaml_file(Path::new(&path))? {
                raws.push(raw);
            }
        }
        Ok(steep_check::callbacks::Store::from_raws(&raws))
    }

    /// `rust/crates/steep-ruby/../../../lib`: the fork this crate is built in.
    pub fn repository_lib() -> String {
        format!("{}/../../../lib", env!("CARGO_MANIFEST_DIR"))
    }
}

impl Folder for RubyFolder {
    fn self_independent(&mut self, key: &str) -> bool {
        let Ok(ruby) = Ruby::get() else { return false };
        let Ok(module) = toplevel::<RModule>(&ruby, "SteepRustFold") else {
            return false;
        };
        module
            .funcall::<_, _, String>("self_independent", (key,))
            .is_ok_and(|answer| answer == "1")
    }

    fn regexp_options(&mut self, source: &[u8], flags: u32) -> Option<u32> {
        let ruby = Ruby::get().ok()?;
        let module: RModule = toplevel(&ruby, "SteepRustFold").ok()?;
        let answer: String = module
            .funcall("regexp_options", (hex(source), flags.to_string()))
            .ok()?;
        answer.parse().ok()
    }

    fn scan_matches(&mut self, string: &Value, pattern: &Value) -> Option<Vec<Value>> {
        let ruby = Ruby::get().ok()?;
        let module: RModule = toplevel(&ruby, "SteepRustFold").ok()?;
        let (mut string_tokens, mut pattern_tokens) = (Vec::new(), Vec::new());
        let mut helds = Vec::new();
        encode(string, &mut string_tokens, &mut helds);
        encode(pattern, &mut pattern_tokens, &mut helds);
        let answer: String = module
            .funcall(
                "scan_matches",
                (string_tokens.join(" "), pattern_tokens.join(" ")),
            )
            .ok()?;
        let encoded = answer.strip_prefix('=')?;
        match decode(&mut encoded.split(' '), &helds)? {
            Value::Array(found) => Some(found),
            _ => None,
        }
    }

    fn fold(&mut self, key: &str, receiver: Option<&Value>, arguments: &[Value]) -> Option<Value> {
        let ruby = Ruby::get().ok()?;
        let module: RModule = toplevel(&ruby, "SteepRustFold").ok()?;
        let mut helds = Vec::new();
        let mut receiver_tokens = Vec::new();
        if let Some(receiver) = receiver {
            encode(receiver, &mut receiver_tokens, &mut helds);
        }
        let mut argument_tokens = Vec::new();
        for argument in arguments {
            encode(argument, &mut argument_tokens, &mut helds);
        }
        let answer: String = module
            .funcall(
                "call",
                (key, receiver_tokens.join(" "), argument_tokens.join(" ")),
            )
            .ok()?;
        let encoded = answer.strip_prefix('=')?;
        decode(&mut encoded.split(' '), &helds)
    }
}
