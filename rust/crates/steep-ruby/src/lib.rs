//! The Ruby a Rust check calls into: a literal is folded by running the core
//! method itself on its value (#818). Only Ruby is needed, none of Steep's
//! code.

#[cfg(feature = "embed")]
use magnus::embed::Cleanup;
use magnus::{prelude::*, RModule, Ruby};
use steep_check::literal::{Folder, Value};
use steep_types::TypeId;

/// Encodes values for the bridge, one space-separated token each: `i<n>`,
/// `s<hex>`, `y<hex>`, `t`, `f`, `n`, `a<count>` followed by its elements,
/// `e<count>` the same for a set, `m<module name>`,
/// `g<first>_<last>_<exclusive>`, `r<options>_<hex source>`, `h<index>`.
const BRIDGE: &str = r#"
require "set"

module SteepRustFold
  # The budgets of `LiteralIntrinsics`.
  MAX_LITERAL_WIDTH = 64
  MAX_COLLECTION_SIZE = 64
  MAX_OPERAND_WIDTH = 4096
  REGEXP_TIMEOUT = 0.05

  # An element the fold has no value for, by its index among the call's.
  Held = Struct.new(:index) do
    def inspect = index.to_s
  end

  module_function

  def decode(tokens)
    token = tokens.shift
    case token[0]
    when "i" then Integer(token[1..])
    when "s" then text(token[1..])
    when "y" then text(token[1..]).to_sym
    when "t" then true
    when "f" then false
    when "n" then nil
    when "a" then Array.new(Integer(token[1..])) { decode(tokens) }
    when "e" then ::Set.new(Array.new(Integer(token[1..])) { decode(tokens) })
    when "h" then Held.new(Integer(token[1..]))
    when "m" then Object.const_get(token[1..])
    when "g"
      first, last, exclusive = token[1..].split("_", 3)
      ::Range.new(first.empty? ? nil : Integer(first), last.empty? ? nil : Integer(last), exclusive == "1")
    when "r"
      options, source = token[1..].split("_", 2)
      ::Regexp.new(text(source), Integer(options), timeout: REGEXP_TIMEOUT)
    end
  end

  def text(hex) = [hex].pack("H*").force_encoding(Encoding::UTF_8)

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
      value.sort_by(&:inspect).each { encode(_1, out) }
    when ::Regexp then out << "r#{value.options}_#{value.source.b.unpack1("H*")}"
    when Held then out << "h#{value.index}"
    else raise ArgumentError, "no literal for #{value.class}"
    end
  end

  def regexp_options(source, flags)
    ::Regexp.new(text(source), Integer(flags)).options.to_s
  rescue RegexpError
    ""
  end

  def scan_matches(string, pattern)
    string = decode(string.split(" "))
    pattern = decode(pattern.split(" "))
    found = []
    string.scan(pattern) do
      match = Regexp.last_match or raise
      found << [match.pre_match, match.post_match, *match.to_a]
    end
    found.size > MAX_COLLECTION_SIZE ? "" : encoded(found)
  rescue Regexp::TimeoutError
    ""
  end

  # `LiteralIntrinsics.fold_values`, for operands its preflight took.
  def call(key, receiver, arguments)
    receiver = decode(receiver.split(" ")) unless receiver.empty?
    tokens = arguments.split(" ")
    values = []
    values << decode(tokens) until tokens.empty?
    return "" unless [receiver, *values].all? { affordable?(_1) }

    method = core_method(key) or return ""
    budget = [MAX_LITERAL_WIDTH, width(receiver) + width(values)].max
    value = method.bind_call(receiver, *values)
    width(value) > budget ? "" : encoded(value)
  rescue ArgumentError, EncodingError, RangeError, ZeroDivisionError, Regexp::TimeoutError
    ""
  rescue StandardError => error
    warn "steep: unexpected failure folding #{key}: #{error.class}: #{error.message}"
    ""
  end

  # nil for a method this process has replaced: Ruby's own is not what the
  # call would run. `Set` is written in Ruby until 3.5.
  def core_method(key)
    owner, dot, name = key.delete_prefix("::").match(/\A(\w+)([#.])(.+)\z/).captures
    owner = Object.const_get(owner)
    method = (dot == "." ? owner.singleton_class : owner).instance_method(name)
    file, = method.source_location
    method if file.nil? || file.start_with?("<internal:") || owner == ::Set
  end

  def encoded(value)
    out = []
    encode(value, out)
    "=" + out.join(" ")
  end

  def affordable?(value)
    return value.size <= MAX_COLLECTION_SIZE && width(value) <= MAX_OPERAND_WIDTH if collection?(value)

    width(value) <= (value.is_a?(String) || value.is_a?(::Regexp) ? MAX_OPERAND_WIDTH : MAX_LITERAL_WIDTH)
  end

  def collection?(value) = value.is_a?(Array) || value.is_a?(::Set)

  def width(value)
    collection?(value) ? value.sum { width(_1) + 2 } : value.inspect.bytesize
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

/// The Ruby whose core methods fold: embedded in this process, or the one an
/// extension is loaded into.
pub struct RubyFolder {
    #[cfg(feature = "embed")]
    _cleanup: Option<Cleanup>,
}

impl RubyFolder {
    /// Starts Ruby, without the setup `bundle exec` leaves for the project's
    /// own, which may be another version.
    ///
    /// # Safety
    /// Call once, from the main thread, before any other Ruby call.
    #[cfg(feature = "embed")]
    pub unsafe fn start() -> Result<RubyFolder, String> {
        for name in ["RUBYOPT", "RUBYLIB", "BUNDLER_SETUP"] {
            std::env::remove_var(name);
        }
        let cleanup = unsafe { magnus::embed::init() };
        let ruby = Ruby::get().map_err(|e| e.to_string())?;
        let mut folder = RubyFolder::attached(&ruby)?;
        folder._cleanup = Some(cleanup);
        Ok(folder)
    }

    /// The Ruby this extension is loaded into.
    pub fn attached(ruby: &Ruby) -> Result<RubyFolder, String> {
        let once = format!("unless defined?(::SteepRustFold)\n{BRIDGE}\nend; true");
        toplevel::<bool>(ruby, &once).map_err(|e| e.to_string())?;
        Ok(RubyFolder {
            #[cfg(feature = "embed")]
            _cleanup: None,
        })
    }
}

impl Folder for RubyFolder {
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
