module Steep
  module Services
    # What the language server asks of the code around a position, answered by
    # the Ruby checker's `Typing`. `ExtensionTyping` answers the same.
    class CursorTyping
      # An overload a method has where it is called, its type written in RBS.
      Overload = _ = Struct.new(:method_type, :method_decls) do
        # @implements Overload

        def method_def
          method_decls.first&.method_def
        end
      end

      # The methods of a receiver by name, and whether `type` is of one class,
      # module or interface.
      Methods = _ = Struct.new(:type, :named, :overloads, keyword_init: true)

      attr_reader :typing, :subtyping

      def initialize(typing:, subtyping:)
        @typing = typing
        @subtyping = subtyping
      end

      def source
        typing.source
      end

      def type_of(node:)
        typing.type_of(node: node)
      end

      def type_names_of(node:)
        each_type_name(type_of(node: node)).uniq
      end

      def call_of(node:)
        typing.call_of(node: node)
      end

      # The type the facts at the cursor give a call, where the type its
      # method declares does not say it.
      def narrowed_type_of(node:)
        call = call_of(node: node)
        typed = call.is_a?(TypeInference::MethodCall::Typed)
        declared = call.actual_method_type.type.return_type if typed

        narrowed = context.type_env[node]
        return narrowed if narrowed && narrowed != declared

        call.return_type if typed && call.return_type != declared
      end

      def constant_name(node:)
        typing.source_index.reference(constant_node: node)
      end

      def variable_type(name)
        context.type_env[name]
      end

      def local_variable_types
        context.type_env.local_variable_types.transform_values(&:first)
      end

      def instance_variable_types
        context.type_env.instance_variable_types
      end

      def constant_env
        context.type_env.constant_env
      end

      def method_context
        context.method_context
      end

      def nesting
        context.module_context.nesting
      end

      def type_param_names
        context.variable_context.type_params.map(&:name)
      end

      # The overloads of the method the call at `node` names, only a public
      # one's with `public`.
      def call_overloads(node:, public:)
        call = call_of(node: node)
        config = Interface::Builder::Config.new(self_type: context.self_type, variable_bounds: context.variable_context.upper_bounds)
        shape = subtyping.builder.shape(call.receiver_type, config) or return []
        shape = shape.public_shape if public

        overloads(call.method_name, shape.methods[call.method_name])
      end

      # The methods starting with `prefix` of what `node` is, or of `self`.
      def methods_of(node:, prefix:, include_private:, unwrap_optional: false)
        type = node ? type_of(node: node) : context.self_type
        if type.is_a?(AST::Types::Self)
          type = context.self_type
        elsif unwrap_optional
          type = without_nil(type)
        end

        shape = subtyping.builder.shape(type, shape_config) or return
        shape = shape.public_shape unless include_private

        found = {} #: Hash[Symbol, Array[Overload]]
        shape.methods.each do |name, entry|
          found[name] = overloads(name, entry) if name.to_s.start_with?(prefix)
        end

        named = [AST::Types::Name::Instance, AST::Types::Name::Interface, AST::Types::Name::Singleton].any? { type.is_a?(_1) }
        Methods.new(type: type, named: named, overloads: found)
      end

      private

      def context
        typing.cursor_context.context or raise
      end

      def shape_config
        module_type = context.module_context&.module_type
        instance_type = context.module_context&.instance_type
        bounds = context.variable_context.upper_bounds
        return Interface::Builder::Config.new(self_type: context.self_type, variable_bounds: bounds) unless module_type && instance_type

        Interface::Builder::Config.new(self_type: context.self_type, class_type: module_type, instance_type: instance_type, variable_bounds: bounds)
      end

      def overloads(name, entry)
        return [] unless entry

        entry.overloads.map do |overload|
          Overload.new(subtyping.factory.method_type_1(overload.method_type), overload.method_decls(name))
        end
      end

      def without_nil(type)
        return type unless type.is_a?(AST::Types::Union) && type.types.include?(AST::Builtin.nil_type)

        AST::Types::Union.build(types: type.types.reject { |t| t == AST::Builtin.nil_type })
      end

      def each_type_name(type, &block)
        return enum_for(:each_type_name, type) unless block

        case type
        when AST::Types::Name::Instance, AST::Types::Name::Alias, AST::Types::Name::Singleton, AST::Types::Name::Interface
          yield type.name
        when AST::Types::Literal
          yield type.back_type.name
        when AST::Types::Nil
          yield RBS::TypeName.new(name: :NilClass, namespace: RBS::Namespace.root)
        when AST::Types::Boolean
          yield RBS::BuiltinNames::TrueClass.name
          yield RBS::BuiltinNames::FalseClass.name
        end

        type.each_child { each_type_name(_1, &block) }
      end
    end
  end
end
