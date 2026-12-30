# Checks a source through `SteepRust::Session` against the core library and
# compares what it typed with Steep's own `RubyTypeCheckService.type_check`.
#
# usage: ruby session.rb <steep_rust, or path to a built steep_ext.so>
require ARGV[0]
require "rbs"
require "tmpdir"

SOURCE = <<~RUBY
  a = 1 + 2
  b = [a, "s"]
  c = b.first
  d = [1, 2].map { |x| x.to_s }
  e = c if a > 1
  é = "multibyte"
  f = é.size

  class String
    # @type method shout: (Integer count) -> String
    def shout(count)
      upcase * count
    end
  end

  # Each core method a literal folds through, and calls that must not fold.
  words = ["b", "a", "b"].freeze
  mixed = [:x, "y", nil, [1, ["z"]]]
  [
    "aBc".upcase, "aBc".downcase, "aBc".capitalize, "abc".reverse, " a ".strip, "é".length, "".empty?, "a b".to_sym, "a".to_s,
    "a" + "b", "ab" * 3, "ab" * 60, "a.b".sub(".", "-"), "aab".sub(/a+/, "<\\\\0>"), "aa".gsub("a", "é"), "a" == "a", "abc"[1], "abc"[0, 2], "abc"[1..],
    "abc"[9], "Foos".delete_suffix("s"), "a-b".tr("-", "_"), "a::b".split("::"), "a::b::c".rindex("::"), "abc".start_with?("x", "a"),
    "abc".match?("b."), "abc" =~ /c/, "abc" =~ /x/, :abc.match?(/a/), :abc =~ /b/, :abc.to_s, /b/.match?("abc", 2), /é/.match?("é"), Regexp.escape("a.b")
  ]
  [
    7 + 2, 7 - 9, 7 * 2, 7 / 2, 7 % 4, 7 / 0, 2 ** 10, 2 ** 200, 2 ** 300, 2 ** -1, 7 > 2, 7 < 2, 7 >= 7, 7 <= 6, -7.abs, 7.succ, 7.to_s
  ]
  [
    words.length, words.size, words.last, [].empty?, words.join("-"), [:a, "b"].join(", "), [1, 2].join(","), words.include?("a"),
    words.intersect?(["a"]), words + [1], words - ["b"], words.uniq, [1, nil].compact, words.to_set, words.to_set.include?("a"), [3, 4, 5][0, 2],
    [3, 4, 5][1..], mixed.flatten, [["a"], [:b, ["c"]]].flatten, [["a", ["b"]]].flatten(1), Array(nil), Array("a"), Array([1]), words.freeze, "a".freeze
  ]
RUBY

env = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
signatures = env.sources.grep(RBS::Source::RBS).map { [_1.buffer.name.to_s, _1.buffer.content] }

# `steep_rust` needs none of Steep's Ruby code: a session is created, and folds,
# before `steep` is loaded.
folded = Dir.mktmpdir do |dir|
  session = SteepRust::Session.new(signatures, dir, [], false, false)
  checked = session.type_check('"a".upcase', "alone.rb", session.fork_registry)
  session.typed_nodes(checked).any? { _1[5] == '"A"' }
end
puts "folds without steep=#{folded}"
exit 1 unless folded && !defined?(Steep::Source)

require "steep/ruby_checker"

def answer(type)
  return :logic if type.is_a?(Steep::AST::Types::Logic::Base)

  type = Steep::Specializations.rbs_writable(type)
  return type.types.map { answer(_1) } if type.is_a?(Steep::AST::Types::Tuple)

  variables = type.free_variables
  unless variables.empty?
    type = type.subst(Steep::Interface::Substitution.new(
      dictionary: variables.to_h { [_1, Steep::AST::Types::Any.instance] },
      instance_type: Steep::AST::Types::Instance.instance,
      module_type: Steep::AST::Types::Class.instance,
      self_type: Steep::AST::Types::Self.instance
    ))
  end
  type.to_s
end

builder = RBS::DefinitionBuilder.new(env: env)
factory = Steep::AST::Types::Factory.new(builder: builder)
subtyping = Steep::Subtyping::Check.new(
  builder: Steep::Interface::Builder.new(factory, implicitly_returns_nil: false, underscore_casts: false)
)
typing = Steep::Services::RubyTypeCheckService.type_check(
  source: Steep::Source.parse(SOURCE, path: Pathname("session.rb"), factory: factory),
  subtyping: subtyping,
  constant_resolver: RBS::Resolver::ConstantResolver.new(builder: builder),
  cursor: nil,
  contracts: Steep::Contracts::Store.empty,
  postconditions: Steep::Postconditions::Store.empty,
  callbacks: Steep::Callbacks::Store.empty,
  specializations: Steep::Specializations::Store.empty,
  literal_method_registry: Steep::Project::LiteralMethodRegistry.new,
  delegation_registry: Steep::Project::DelegationRegistry.new,
  constructor_bindings: Steep::Project::ConstructorBindingRegistry.new,
  return_forwarding: Steep::Project::ReturnForwardingRegistry.new,
  return_alias: Steep::Project::ReturnAliasRegistry.new
)
expected = typing.each_typing.filter_map do |node, type|
  loc = node.loc&.expression or next
  [loc.first_line, loc.column, loc.last_line, loc.last_column, answer(type)]
end

REOPEN = "class String\n  def upcase = 1\nend\n"

got, blocked = Dir.mktmpdir do |dir|
  session = SteepRust::Session.new(signatures, dir, [], false, false)
  checked = session.type_check(SOURCE, "session.rb", session.fork_registry)
  registry = session.fork_registry
  registry.ingest_source(REOPEN, "reopen.rb")
  [session.typed_nodes(checked).map { _1[1, 5] }, registry.to_a]
end

missing = expected - got
extra = got - expected
puts "expressions=#{expected.size} missing=#{missing.size} extra=#{extra.size}"
missing.first(5).each { warn "missing #{_1.inspect}" }
extra.first(5).each { warn "extra   #{_1.inspect}" }

expected_blocked = Steep::Project::LiteralMethodRegistry.new.tap { _1.ingest_source(REOPEN) }.to_set.sort
registry_matches = !blocked.empty? && blocked == expected_blocked
puts "registry=#{blocked.size} matches=#{registry_matches}"
exit 1 unless missing.empty? && extra.empty? && registry_matches

warned = []
Warning.singleton_class.prepend(Module.new { define_method(:warn) { |message, **| warned << message } })
Dir.mktmpdir { |dir| SteepRust::Session.new(signatures, dir, [], false, false) }
puts "warnings of a second session=#{warned.size}"
exit 1 unless warned.empty?
