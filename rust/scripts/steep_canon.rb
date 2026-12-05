# The canonical text of Steep's types and interface values, the rendering
# `steep-check` writes byte for byte: `(kind atom kid kid …)` as in `Canon`,
# where a kind is the class's name below `Steep::AST::Types` or
# `Steep::Interface`. A function's parameters, a keyword and a record field
# render as nodes of their own.
require_relative "canon"

module SteepCanon
  T = Steep::AST::Types
  I = Steep::Interface
  Node = Struct.new(:kind, :atom, :kids)
  module_function

  def flag(bool) = Canon.flag(bool)

  def positionals(params)
    kinds = +""
    types = []
    node = params
    while node
      kinds << case node.head
               when I::Function::Params::PositionalParams::Required then "r"
               when I::Function::Params::PositionalParams::Optional then "o"
               else "*"
               end
      types << node.head.type
      node = node.tail
    end
    [kinds, types]
  end

  def describe(type)
    case type
    when Node then [type.kind, type.atom, type.kids]
    when T::Name::Singleton then ["Name::Singleton", type.name.to_s, []]
    when T::Name::Instance then ["Name::Instance", type.name.to_s, type.args]
    when T::Name::Interface then ["Name::Interface", type.name.to_s, type.args]
    when T::Name::Alias then ["Name::Alias", type.name.to_s, type.args]
    when T::Var then ["Var", type.name.to_s, []]
    when T::Literal then ["Literal", Canon.value(type.value), []]
    when T::MethodObject then ["MethodObject", "#{flag(type.unbound)}#{flag(type.singleton)}|#{type.type_name}|#{Canon.escape(type.method_name.to_s)}", []]
    when T::FiniteSet then ["FiniteSet", "", type.types]
    when T::AnonymousClass then ["AnonymousClass", type.name.to_s, []]
    when T::ObjectState then ["ObjectState", "#{flag(type.contents)}|#{type.ivars.keys.join(",")}", [type.back_type, *type.contents, *type.ivars.values]]
    when T::MetaClass then ["MetaClass", type.name.to_s, []]
    when T::RegexpLiteral then ["RegexpLiteral", "#{type.value.options}:#{Canon.escape(type.value.source)}", []]
    when T::Union, T::Intersection, T::Tuple then [type.class.name.split("::").last, "", type.types]
    when T::Record
      fields = type.elements.map { |key, value| Node.new(type.required?(key) ? "Field" : "OptionalField", key.is_a?(RBS::TypeName) ? "c:#{key}" : Canon.value(key), [value]) }
      ["Record", "", fields]
    when T::ClosedProc then ["ClosedProc", "#{flag(type.block)}#{flag(type.self_type)}|#{type.digest}", [type.type, *type.block, *type.self_type]]
    when T::Proc then ["Proc", "#{flag(type.block)}#{flag(type.self_type)}", [type.type, *type.block, *type.self_type]]
    when I::Function
      next_kids = type.params ? [params(type.params), type.return_type] : [type.return_type]
      ["Function", type.params ? "" : "-", next_kids]
    when I::Block then ["Block", "#{flag(type.optional?)}#{flag(type.self_type)}", [type.type, *type.self_type]]
    when I::MethodType
      ["MethodType", "#{type.type_params.map(&:name).join(",")}|#{flag(type.block)}", [*type.type_params, type.type, *type.block]]
    when I::TypeParam
      bounds = [type.upper_bound, type.default_type]
      ["TypeParam", "#{type.name}|#{type.variance}|#{flag(type.unchecked)}|#{bounds.map { flag(_1) }.join}", bounds.compact]
    when T::Logic::Env then raise "unexpected type #{type.class}"
    when T::Logic::Base then ["Logic::#{type.class.name.split("::").last}", "", []]
    when T::Any, T::Class, T::Instance, T::Self, T::Top, T::Bot, T::Boolean, T::Void, T::Nil
      [type.class.name.split("::").last, "", []]
    else raise "unexpected type #{type.class}"
    end
  end

  def params(params)
    kinds, types = positionals(params.positional_params)
    keywords = params.keyword_params
    keys = keywords.requireds.map { |name, type| Node.new("Key", name.to_s, [type]) } +
           keywords.optionals.map { |name, type| Node.new("OptionalKey", name.to_s, [type]) }
    Node.new("Params", kinds, [*types, Node.new("Keywords", flag(keywords.rest), [*keys, *keywords.rest])])
  end

  # Writes `type` to `out`, adding each `Name::Alias` it holds to `aliases`.
  def type(type, out = +"", aliases = nil)
    kind, atom, kids = describe(type)
    aliases << type if aliases && kind == "Name::Alias"
    out << "(" << kind << " " << atom
    kids.each { |kid| out << " "; type(kid, out, aliases) }
    out << ")"
  end

  def optional(type, aliases = nil) = type ? type(type, +"", aliases) : "-"
end
