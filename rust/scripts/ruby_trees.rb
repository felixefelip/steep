# Parses every Ruby file a listing names the way Steep::Source does (Prism,
# translated to the `parser` gem's tree by Steep's builder) and writes the
# CRC32 and size of each tree's canonical text: `(type child …)`, where a
# child is a node, `:symbol`, `"string"` (escaped as `Canon.escape`), an
# integer, a float as Ruby's `Float#inspect` writes it, `r:` / `c:` for a
# rational or complex, `nil`, `true` or `false`.
#
# With LOCATIONS=1 each node also writes its source map right after its
# type: `{Class|name=begin-end,…}`, the map's class below `Parser::Source::Map`
# and every component that is set, by name, in character offsets.
#
# usage: ruby ruby_trees.rb <listing> <out.tsv> [passes]
#   listing: one path per line
#   DUMP=<path>  also prints that one file's tree
# out.tsv lines: <path> <crc32> <bytes>, or <path> error <class>
require "steep"
require "zlib"
require_relative "canon"

module Trees
  module_function

  def child(value, out)
    case value
    when ::Parser::AST::Node then node(value, out)
    when Symbol then out << ":" << Canon.escape(value.to_s)
    when String then out << "\"" << Canon.escape(value) << "\""
    when Integer then out << value.to_s
    when Float then out << value.inspect
    when Rational then out << "r:" << value.to_s
    when Complex then out << "c:" << value.to_s
    when nil then out << "nil"
    when true, false then out << value.to_s
    else raise "unexpected child #{value.class}"
    end
  end

  LOCATIONS = ENV["LOCATIONS"] == "1"

  def node(node, out)
    out << "(" << node.type.to_s
    map(node.location, out) if LOCATIONS
    node.children.each { |c| out << " "; child(c, out) }
    out << ")"
  end

  def map(map, out)
    return out << "{}" unless map
    parts = map.instance_variables.filter_map do |ivar|
      range = map.instance_variable_get(ivar)
      "#{ivar.to_s.delete_prefix("@")}=#{range.begin_pos}-#{range.end_pos}" if range.is_a?(::Parser::Source::Range)
    end
    out << "{" << map.class.name.delete_prefix("Parser::Source::Map").delete_prefix("::") << "|" << parts.sort.join(",") << "}"
  end
end

paths = File.readlines(ARGV[0], chomp: true).reject(&:empty?)
OUT = File.open(ARGV[1], "w")
PASSES = Integer(ARGV[2] || "1")
parse = lambda do |path, source|
  buffer = ::Parser::Source::Buffer.new(path, 1, source: source)
  Steep::Source.new_parser.parse(buffer)
end
sources = paths.map { [_1, File.read(_1)] }
sources.each do |path, source|
  tree = parse.(path, source)
  text = +""
  tree ? Trees.node(tree, text) : text << "nil"
  OUT.write("#{path}\t#{Zlib.crc32(text)}\t#{text.bytesize}\n")
  print text, "\n" if ENV["DUMP"] == path
rescue StandardError, SyntaxError => e
  OUT.write("#{path}\terror\t#{e.class}\n")
end
OUT.close
times = PASSES.times.map do
  t = Process.clock_gettime(Process::CLOCK_MONOTONIC)
  sources.each { |path, source| parse.(path, source) rescue nil }
  Process.clock_gettime(Process::CLOCK_MONOTONIC) - t
end
warn "files=#{paths.size} ruby parse passes(s)=#{times.map { _1.round(2) }.inspect}"
