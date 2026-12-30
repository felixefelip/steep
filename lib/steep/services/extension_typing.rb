module Steep
  module Services
    # What the language server asks of the code around a position, answered by
    # the Rust extension. It names types and methods as text; what an RBS file says of a method comes from the environment.
    class ExtensionTyping
      Type = _ = Struct.new(:text) do
        # @implements Type

        def to_s = text
      end

      Function = _ = Struct.new(:return_type)

      MethodType = _ = Struct.new(:text, :type) do
        # @implements MethodType

        def to_s = text
      end

      MethodContext = _ = Struct.new(:name, :method, :method_type, keyword_init: true)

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

      METHOD_NAME = /\A(?<type>[^#.]+)(?<separator>[#.])(?<name>.+)\z/m

      # RBS parses no `void` inside another type; the extension writes this
      # type variable for it.
      VOID = :Void__

      # Names the local the checker keeps the subject of a `case` in.
      CASE_SUBJECT_PREFIX = "__case_when:"

      attr_reader :source, :factory

      # `checked` is what `session` answered of `source` at the cursor.
      def initialize(source:, factory:, session:, checked:)
        @source = source
        @factory = factory
        @session = session
        @checked = checked
        @locals, @ivars, @nesting, @constant_context, @type_params, @method = session.scope_at(checked)
      end

      def type_of(node:)
        Type.new(known(:type, node, @session.type_at(@checked, key(node))))
      end

      def type_names_of(node:)
        known(:type, node, @session.type_names_at(@checked, key(node))).uniq.map { type_name(_1) }
      end

      def call_of(node:)
        kind, method_name, return_type, method_type, _, decls, owners = known(:call, node, @session.call_at(@checked, key(node)))
        call = { node: node, context: nil, method_name: method_name.to_sym, receiver_type: nil, return_type: Type.new(return_type) }
        method_decls = method_decls(decls, owners)

        case kind
        when :typed, :special
          text, declared = method_type
          type = MethodType.new(text, Function.new(Type.new(declared)))
          typed = kind == :special ? TypeInference::MethodCall::Special : TypeInference::MethodCall::Typed
          typed.new(**call, actual_method_type: type, method_decls: method_decls)
        when :error
          TypeInference::MethodCall::Error.new(**call, method_decls: method_decls, errors: [])
        else
          TypeInference::MethodCall::Untyped.new(node: node, context: nil, method_name: method_name.to_sym)
        end
      end

      def narrowed_type_of(node:)
        narrowed = known(:call, node, @session.call_at(@checked, key(node)))[4]
        Type.new(narrowed) if narrowed
      end

      def constant_name(node:)
        name = @session.constant_at(@checked, key(node))
        type_name(name) if name
      end

      def variable_type(name)
        local_variable_types[name] || instance_variable_types[name]
      end

      def local_variable_types
        types(@locals)
      end

      def instance_variable_types
        types(@ivars)
      end

      def constant_env
        TypeInference::ConstantEnv.new(
          factory: factory,
          context: context_of(@constant_context),
          resolver: RBS::Resolver::ConstantResolver.new(builder: builder)
        )
      end

      def method_context
        name, (defined_on, singleton), method_type = @method
        name or return

        if defined_on
          type_name = type_name(defined_on)
          definition = singleton ? builder.build_singleton(type_name) : builder.build_instance(type_name)
        end
        MethodContext.new(name: name.to_sym, method: definition&.methods&.[](name.to_sym), method_type: method_type && Type.new(method_type))
      end

      def nesting
        context_of(@nesting)
      end

      def type_param_names
        @type_params.map(&:to_sym)
      end

      def call_overloads(node:, public:)
        overloads(*@session.call_overloads(@checked, key(node), public))
      end

      def methods_of(node:, prefix:, include_private:, unwrap_optional: false)
        type = node && type_of(node: node)
        named, methods, owners = @session.methods_at(@checked, node && key(node), unwrap_optional, prefix, include_private)
        methods or return

        Methods.new(
          type: type,
          named: named,
          overloads: methods.to_h { |name, found| [name.to_sym, overloads(found, owners)] }
        )
      end

      private

      def builder
        factory.definition_builder
      end

      def key(node)
        range = node.location.expression
        [node.type.to_s, range ? [range.line, range.column, range.last_line, range.last_column] : [0, 0, 0, 0]]
      end

      def known(op, node, answer)
        answer or raise Typing::UnknownNodeError.new(op, node: node)
      end

      def types(variables)
        variables.to_h { |name, type| [name.to_sym, Type.new(type)] }
      end

      def type_name(name)
        RBS::TypeName.parse(name)
      end

      def context_of(names)
        names.inject(nil) { |context, name| [context, name ? type_name(name) : false] } #$ RBS::Resolver::context, RBS::Resolver::context
      end

      def overloads(found, owners)
        found.map do |text, decls|
          type = RBS::Parser.parse_method_type(text, variables: [*type_param_names, VOID]) or raise
          Overload.new(type.sub(voids), method_decls(decls, owners))
        end
      end

      def voids
        @voids ||= RBS::Substitution.build([VOID], [RBS::Types::Bases::Void.new(location: nil)])
      end

      def method_decls(decls, owners)
        decls.filter_map { |name, location| method_decl(name, location, owners) }
      end

      # The definition whose method type is written at `location`, as one of
      # the receiver's `owners` has it, or the type that defines it.
      def method_decl(name, location, owners)
        match = METHOD_NAME.match(name) or raise
        type_name = type_name(match[:type])
        method_name = match[:name].to_sym
        singleton = match[:separator] == "."

        found = [*owners.map { |owner, of_singleton| [type_name(owner), of_singleton] }, [type_name, singleton]].flat_map do |owner, of_singleton|
          definition(owner, of_singleton).methods[method_name]&.defs || []
        end
        method_def = found.find { |defn| written_at(defn.type.location) == location } || found.last or return

        TypeInference::MethodCall::MethodDecl.new(
          method_name: (singleton ? SingletonMethodName : InstanceMethodName).new(type_name: type_name, method_name: method_name),
          method_def: method_def
        )
      end

      def definition(type_name, singleton)
        case
        when singleton
          builder.build_singleton(type_name)
        when type_name.interface?
          builder.build_interface(type_name)
        else
          builder.build_instance(type_name)
        end
      end

      def written_at(location)
        [location.buffer.name.to_s, location.start_line, location.start_column] if location
      end
    end
  end
end
