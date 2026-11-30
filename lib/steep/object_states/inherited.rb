module Steep
  module ObjectStates
    # Ruby runs `Superclass.inherited(subclass)` where `class Sub < Superclass`
    # creates the class, before its body. Where the project defines that hook,
    # the body is checked as if it started with the call, so what the hook
    # leaves the new class holding is what the body starts with.
    module Inherited
      # The class body of `node` checked from `constr`, its constructor, under
      # what `outer` knew; nil for a class with nothing to check.
      def self.body_exit(constr, outer, node)
        _, super_node, body = node.children
        runs = runs?(constr, super_node)
        entered = ClassStates.entered(constr, outer, inherited_runs: runs)
        entered = left_by_hook(entered.synthesize(hook = hook_call(super_node)).constr, hook) if runs
        body ? entered.synthesize(body).constr : (entered if runs)
      end

      # The new class holding what the hook's check left it holding.
      def self.left_by_hook(constr, hook)
        ivars = ObjectStates.exit_of(constr, hook, under: :stateful?)&.classes&.[](constr.self_type.name)
        ivars ? constr.update_type_env { |env| env.refine_types(instance_variable_types: ivars) } : constr
      end

      # Whether the hook runs here: the class is created by this body, the
      # one the project writes, under a superclass whose ancestry defines
      # `inherited` in the project.
      def self.runs?(constr, super_node)
        singleton = constr.self_type
        return false unless super_node&.type == :const && singleton.is_a?(AST::Types::Name::Singleton)

        registry = constr.constructor_bindings
        return false unless registry.class_bodies(singleton.name.to_s) <= 1

        ancestors = constr.checker.factory.definition_builder.build_singleton(singleton.name).ancestors.ancestors
        ancestors.drop(1).any? { |ancestor| registry.defines?(ancestor.name.to_s, :inherited, singleton: true) }
      rescue RBS::BaseError
        false
      end

      # Whether `node` hands the class its body creates to `inherited`, which
      # finds it holding nothing yet.
      def self.hook_call?(constr, node)
        receiver, name, method, argument = node.children
        node.type == :send && name == :send && receiver&.type == :const && method&.type == :sym && method.children[0] == :inherited &&
          argument&.type == :self && node.children.size == 4 && !constr.method_context
      end

      # The ivars the `inherited` hooks of a class's ancestors set on it
      # (`param_births`), and those a method that runs only while the class
      # is created writes (`while_created?`).
      def self.births(constr, singleton)
        ObjectStates.class_side_bodies(constr, singleton).flat_map do |_, name, body|
          next [] unless body

          (name == :inherited && body.param_births ? body.param_births.keys : []) + (while_created?(constr, singleton, name) ? body.writes.to_a : [])
        end.uniq
      end

      # Whether `name` runs on a class only as that class is created: every
      # call of it is made by an `inherited` hook on the class it is handed,
      # or on `self` by a method that runs only so, and nothing calls the
      # hook but Ruby and a `super`.
      def self.while_created?(constr, singleton, name, visiting = Set[])
        return false if name == :inherited || !visiting.add?(name) || hook_called?(constr)

        calls = Specializations::Receivers.calls_on(constr, name, singleton)
        !calls.empty? && calls.all? do |call|
          (call.enclosing == :inherited && call.on_param == 0) || (call.on_self && !call.enclosing.nil? && while_created?(constr, singleton, call.enclosing, visiting))
        end
      end

      # Whether a call of the hook may be other than Ruby's own: one an
      # `initialize` makes handing `self`, the class it builds
      # (`Class#initialize`), is the class being created.
      def self.hook_called?(constr)
        constr.constructor_bindings.calls_of(:inherited).any? do |call|
          !(Project::ConstructorBindingRegistry::INITIALIZERS.include?(call.enclosing) && call.hands_self)
        end
      end

      # The ivars a body sets on what its first parameter holds, with
      # `instance_variable_set`, each to `:hash` (an empty one) or `:object`
      # (a new one).
      def self.param_births(args_node, body)
        param = args_node&.children&.first
        return {} unless param&.type == :arg

        born = {} #: Hash[Symbol, Symbol]
        LocalReach.each_node(body) do |node|
          receiver, method, ivar, value, *rest = node.children
          next unless node.type == :send && method == :instance_variable_set && receiver&.type == :lvar && receiver.children[0] == param.children[0]
          next unless rest.empty? && ivar&.type == :sym && value

          kind = if value.type == :hash && value.children.empty? then :hash
                 elsif TypeInference::ConstructorBindingAnalyzer::HandedBack.fresh_object?(value) then :object
                 end
          born[ivar.children[0]] = kind if kind
        end
        born
      end

      # The methods a body calls on what its first parameter holds.
      def self.param_sends(args_node, body)
        param = args_node&.children&.first
        return Set[] unless param&.type == :arg

        sends = Set[] #: Set[Symbol]
        LocalReach.each_node(body) do |node|
          receiver = node.children[0] if node.type == :send
          sends << node.children[1] if receiver&.type == :lvar && receiver.children[0] == param.children[0]
        end
        sends
      end

      # The ivars a body sets to an empty hash, `@x = {}` or `@x = local = {}`.
      def self.hash_births(body)
        born = Set[] #: Set[Symbol]
        LocalReach.each_node(body) do |node|
          next unless node.type == :ivasgn

          value = node.children[1]
          value = value.children[1] while value&.type == :lvasgn
          born << node.children[0] if value&.type == :hash && value.children.empty?
        end
        born
      end

      # `Superclass.send(:inherited, self)`, written where the superclass is.
      def self.hook_call(super_node)
        range = super_node.location.expression
        map = ::Parser::Source::Map.new(range)
        name = ::Parser::AST::Node.new(:sym, [:inherited], location: map)
        new_class = ::Parser::AST::Node.new(:self, [], location: map)
        ::Parser::AST::Node.new(:send, [super_node, :send, name, new_class], location: ::Parser::Source::Map::Send.new(nil, range, nil, nil, range))
      end
    end
  end
end
