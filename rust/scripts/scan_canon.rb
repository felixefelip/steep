# The canonical text the binding oracles write (`steep_binding_scans.rb`,
# `steep_binding_registry.rb`), as `steep_check::constructor_bindings::canon`
# writes it.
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
