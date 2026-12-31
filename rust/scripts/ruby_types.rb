# The type the Ruby checker gives each expression of a source, written as the
# extension writes it.
module RubyTypes
  def self.answer(type)
    return :logic if type.is_a?(Steep::AST::Types::Logic::Base)

    type = Steep::Specializations.rbs_writable(type)
    return type.types.map { answer(_1) } if type.is_a?(Steep::AST::Types::Tuple)

    free = type.free_variables
    type = type.subst(untyped(free)) unless free.empty?
    type.to_s
  end

  def self.untyped(variables)
    Steep::Interface::Substitution.new(
      dictionary: variables.to_h { [_1, Steep::AST::Types::Any.instance] },
      instance_type: Steep::AST::Types::Instance.instance,
      module_type: Steep::AST::Types::Class.instance,
      self_type: Steep::AST::Types::Self.instance
    )
  end

  def self.nodes(node)
    [].tap { |all| each_node(node) { all << _1 } if node }
  end

  def self.of(service, path, target)
    service.typecheck_source(path: path, target: target)
    typing = service.source_files.fetch(path).typing or return []
    written = Set.new.compare_by_identity.merge(nodes(typing.source.node))
    typing.each_typing.filter_map do |node, type|
      at = node.loc&.expression or next
      # The array it makes of the values of `return a, b`.
      next if node.type == :array && !written.include?(node)

      [at.first_line, at.column, at.last_line, at.last_column, answer(type)]
    end
  end
end
