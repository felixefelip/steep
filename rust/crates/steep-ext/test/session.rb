# Checks a source through `SteepRust::Session` against the core library and
# compares the type of every expression, and the core methods a reopening keeps
# from folding, with `session_expected.txt`.
#
# usage: ruby session.rb <steep_rust, or path to a built steep_ext.so>
#   UPDATE_EXPECTATIONS=1  writes the file instead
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

REOPEN = "class String\n  def upcase = 1\nend\n"
EXPECTED = File.join(__dir__, "session_expected.txt")

env = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
signatures = env.sources.grep(RBS::Source::RBS).map { [_1.buffer.name.to_s, _1.buffer.content] }

typed, blocked = Dir.mktmpdir do |dir|
  session = SteepRust::Session.new(signatures, dir, [], false, false)
  checked = session.type_check(SOURCE, "session.rb", session.fork_registry)
  registry = session.fork_registry
  registry.ingest_source(REOPEN, "reopen.rb")
  [session.typed_nodes(checked).map { _1[1, 5] }, registry.to_a]
end

got = [
  *typed.map { |line, column, end_line, end_column, type| "#{line}:#{column}-#{end_line}:#{end_column} #{type.inspect}" }.uniq.sort,
  *blocked.map { "blocked #{_1.inspect}" }
]
File.write(EXPECTED, got.map { "#{_1}\n" }.join) if ENV["UPDATE_EXPECTATIONS"]
expected = File.readlines(EXPECTED, chomp: true, encoding: "UTF-8")
puts "lines=#{expected.size} missing=#{(expected - got).size} extra=#{(got - expected).size}"
(expected - got).first(5).each { warn "missing #{_1}" }
(got - expected).first(5).each { warn "extra   #{_1}" }
exit 1 unless got == expected

warned = []
Warning.singleton_class.prepend(Module.new { define_method(:warn) { |message, **| warned << message } })
Dir.mktmpdir { |dir| SteepRust::Session.new(signatures, dir, [], false, false) }
puts "warnings of a second session=#{warned.size}"
exit 1 unless warned.empty?
