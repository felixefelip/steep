# Writes what `TypeInference::ConstructorBindingAnalyzer.scan` reads from each
# Ruby file a listing names, parsed as `ConstructorBindingRegistry` parses it,
# for `binding_scans_check` to compare.
#
# usage: ruby steep_binding_scans.rb <listing> <out.txt> [project dir]
#   project dir: whose folded string evals (`Specializations::Evals::Folds`)
#   the scan takes, as `Project#folded_evals` reads them; none without it
# out.txt: `E <site>` for each folded eval, `N <name>` / `R <name>` for
# `ElementReads::NAMES` / `RECEIVER_NAMES`, then per file `F <path>`, then
# `S <canonical Scan>` or `S -` where the registry skips it (it does not
# parse).
#
# The canonical text: `nil`, `true`, `false`, an integer in decimal, `:name`
# for a symbol and `"text"` for a string (both escaped as below), `[a b]` for
# an array, `{a b}` for a set and `{k=>v …}` for a hash, both sorted by their
# text, and `Name(field=value …)` for a struct, in member order. A node is
# `@<type>:<line>:<column>` of its expression, a Steep type `T` and its
# `SteepCanon` text. Escaped: `\`, space, `(`, `)`,
# `[`, `]`, `{`, `}`, `=`, `>`, `"`, newline and tab, as `\` + one letter.
$LOAD_PATH.unshift File.expand_path("../../lib", __dir__)
require "steep"
require_relative "steep_canon"

module ScanCanon
  ESCAPES = { "\\" => "\\\\", " " => "\\s", "(" => "\\o", ")" => "\\c", "[" => "\\a", "]" => "\\z", "{" => "\\b",
              "}" => "\\e", "=" => "\\q", ">" => "\\g", "\"" => "\\d", "\n" => "\\n", "\t" => "\\t" }.freeze

  module_function

  def escape(text) = text.gsub(/[\\ ()\[\]{}=>"\n\t]/) { ESCAPES.fetch(_1) }

  def write(value)
    case value
    when nil then "nil"
    when true, false, Integer then value.to_s
    when Symbol then ":#{escape(value.to_s)}"
    when String then "\"#{escape(value)}\""
    when Array then "[#{value.map { write(_1) }.join(" ")}]"
    when Set then "{#{value.map { write(_1) }.sort.join(" ")}}"
    when Hash then "{#{value.map { |k, v| "#{write(k)}=>#{write(v)}" }.sort.join(" ")}}"
    when Struct
      fields = value.each_pair.map { |name, field| "#{name}=#{write(field)}" }
      "#{value.class.name.split("::").last}(#{fields.join(" ")})"
    when ->(v) { v.class.name.to_s.start_with?("Steep::AST::Types::") }
      "T#{escape(SteepCanon.type(value))}"
    when ::Parser::AST::Node
      expression = value.loc.expression
      "@#{value.type}:#{expression&.line}:#{expression&.column}"
    else
      raise "no canonical form for #{value.class}"
    end
  end
end

paths = File.readlines(ARGV[0], chomp: true).reject(&:empty?)
folded = ARGV[2] ? Steep::Specializations::Evals::Folds.read(Pathname(ARGV[2])) : Set[]
registry = Steep::Project::ConstructorBindingRegistry.new
File.open(ARGV[1], "w") do |out|
  folded.sort.each { out.puts "E #{_1}" }
  Steep::ElementReads::NAMES.each { out.puts "N #{_1}" }
  Steep::ElementReads::RECEIVER_NAMES.each { out.puts "R #{_1}" }
  paths.each do |path|
    out.puts "F #{path}"
    node = registry.send(:parse, File.read(path), path)
    if node
      out.puts "S #{ScanCanon.write(Steep::TypeInference::ConstructorBindingAnalyzer.scan(node, folded_evals: folded))}"
    else
      out.puts "S -"
    end
  end
end
