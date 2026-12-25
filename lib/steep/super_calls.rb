module Steep
  # A `super` is a call on `self` of the method above the enclosing one.
  module SuperCalls
    class << self
      def entry(constr)
        context = constr.method_context!
        super_def = context.super_method or raise
        overloads = super_def.defs.map do |type_def|
          Interface::Shape::MethodOverload.new(constr.checker.factory.method_type(type_def.type), [type_def])
        end
        Interface::Shape::Entry.new(method_name: context.name || raise, private_method: true, overloads: overloads)
      end

      # `node` is the block a `super` is called with.
      def with_block(constr, node, block_params:, block_body:, tapp:, hint:)
        super_node = node.children[0]
        method_name = constr.method_context&.name
        unless method_name && constr.method_context&.super_method
          return constr.fallback_to_any(super_node) { Diagnostic::Ruby::UnexpectedSuper.new(node: super_node, method: method_name) }
        end

        constr = AssignedLiterals.widen_changed_in(constr, block_body, shadowed: StringMutation.block_parameter_names(block_params)) if block_body
        block = { block_params: block_params, block_body: block_body, tapp: tapp, hint: hint }
        arguments = arguments(constr, super_node)
        type, constr = arguments ? call(constr, node, arguments, **block) : unnamed_arguments_call(constr, node, **block)
        receiver_type = AST::Types::Self.instance
        TypeConstruction::Pair.new(
          type: type,
          constr: ObjectStates.after_call(constr, node: node, method_name: method_name, receiver: nil, receiver_type: receiver_type, arguments: arguments || [])
        )
      end

      # Whether the call recorded at `node` is a `super`'s, with a block or without.
      def super_call?(node)
        node.type == :super || (Accumulators::LAMBDA_BODIES.include?(node.type) && %i[super zsuper].include?(node.children[0].type))
      end

      private

      # The arguments the call passes, a bare `super`'s being the enclosing
      # method's parameters; nil where one of those has no name to pass. The
      # block written at the call is passed in place of the method's.
      def arguments(constr, super_node)
        return super_node.children if super_node.type == :super

        explicit = constr.explicit_super(super_node, constr.method_context!.node) or return
        explicit = explicit.updated(nil, explicit.children.reject { |argument| argument.type == :block_pass })
        constr.typing.add_explicit_super(super_node, explicit)
        explicit.children
      end

      def call(constr, node, arguments, **block)
        entry = entry(constr)
        methods = Interface::Shape::Methods.new(substs: [], methods: { entry.method_name => entry })
        constr.type_send_interface(
          node,
          interface: Interface::Shape.new(type: constr.self_type, private: true, methods: methods),
          receiver: nil, receiver_type: AST::Types::Self.instance, method_name: entry.method_name,
          arguments: arguments, send_dispatch: nil, **block
        )
      end

      # The arguments are not known, so nothing is recorded as the call's: the
      # block is checked against the one the method declares, where it has a
      # single overload to declare it.
      def unnamed_arguments_call(constr, node, **block)
        entry = entry(constr)
        return unhinted(constr, node, entry, **block) unless entry.overloads.size == 1

        call, constr = constr.type_method_call(
          node, method: without_parameters(entry), method_name: entry.method_name, arguments: [], receiver_type: AST::Types::Self.instance, **block
        )
        call.errors.each { |error| constr.typing.add_error(error) } if call.is_a?(TypeInference::MethodCall::Error)
        constr.add_typing(node, type: call.return_type)
      end

      def without_parameters(entry)
        overloads = entry.overloads.map do |overload|
          method_type = overload.method_type
          type = method_type.type
          type = type.with(params: Interface::Function::Params.empty) if type.params
          Interface::Shape::MethodOverload.new(method_type.with(type: type), overload.method_defs)
        end
        Interface::Shape::Entry.new(method_name: entry.method_name, private_method: true, overloads: overloads)
      end

      def unhinted(constr, node, entry, block_params:, block_body:, **)
        annotations = constr.source.annotations(block: node, factory: constr.checker.factory, context: constr.nesting)
        constr.type_block_without_hint(
          node: node, block_annotations: annotations, block_body: block_body,
          block_params: TypeInference::BlockParams.from_node(block_params, annotations: annotations)
        )
        constr.add_typing(node, type: constr.union_type(*entry.method_types.map { |method_type| method_type.type.return_type }))
      end
    end
  end
end
