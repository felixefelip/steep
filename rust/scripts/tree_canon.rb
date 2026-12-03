# The canonical text of a `parser` gem tree, as `Tree::render_with` writes
# it: see `ruby_trees.rb`. An `:assertion` or `:tapp` node's comment child
# writes as `#begin-end`, its location in character offsets.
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
    when Steep::AST::Node::TypeAssertion, Steep::AST::Node::TypeApplication
      out << "#" << value.location.start_pos.to_s << "-" << value.location.end_pos.to_s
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
