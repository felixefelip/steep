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
# With LEGACY=1 it parses as the fork's project indexes do instead:
# `Parser::Ruby33` with the default builder, every error fatal.
#
# usage: ruby ruby_trees.rb <listing> <out.tsv> [passes]
#   listing: one path per line
#   DUMP=<path>  also prints that one file's tree
# out.tsv lines: <path> <crc32> <bytes>, or <path> error <class>
require "steep/ruby_checker"
require "zlib"
require_relative "tree_canon"

paths = File.readlines(ARGV[0], chomp: true).reject(&:empty?)
OUT = File.open(ARGV[1], "w")
PASSES = Integer(ARGV[2] || "1")
parse = lambda do |path, source|
  buffer = ::Parser::Source::Buffer.new(path, 1, source: source)
  if ENV["LEGACY"] == "1"
    parser = ::Parser::Ruby33.new
    parser.diagnostics.all_errors_are_fatal = true
    parser.diagnostics.ignore_warnings = true
    parser.parse(buffer)
  else
    Steep::Source.new_parser.parse(buffer)
  end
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
