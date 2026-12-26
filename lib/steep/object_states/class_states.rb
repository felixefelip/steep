module Steep
  module ObjectStates
    # What a class body leaves its class object holding, for the code that runs
    # after it (felixefelip/steep#246):
    #
    #   class Inflector
    #     def self.rules = @rules ||= Rules.new
    #     rules.singular(/s\z/, "")      # Inflector{@rules: Rules{@singulars: [[/s\z/, ""]]}}
    #   end
    #
    #   class Model
    #     has_many_like :posts           # checked under that state
    #   end
    #
    # A class ivar keeps its state only while no method of the class may
    # rewrite it (`rewritable?`); a memo `ClassMemos` follows already knows its
    # one writer. A method runs whenever it is called, so it is entered with
    # the states its call site knew (`of_call`), not the ones around its
    # definition.
    module ClassStates
      # A value computed the first time it is asked for.
      class Lazy
        def initialize(&block)
          @block = block
        end

        def value
          return @value if defined?(@value)

          @value = @block.call
        end
      end

      class << self
        # A `class`/`module` body entered from `outer`, knowing what `outer`
        # knew of other classes. Its own state is `self`'s ivars there.
        def entered(constr, outer, inherited_runs: false)
          states = outer.context.type_env.class_states
          states = states.except(constr.self_type.name) if constr.self_type.is_a?(AST::Types::Name::Singleton)
          constr = constr.update_type_env { |env| env.update(class_states: states) } unless states.empty?
          ClassMemos.entered_class(constr, inherited_runs: inherited_runs)
        end

        # `outer` once a body that ended as `exit` has run.
        def left(outer, exit, node)
          return outer unless exit

          ClassMemos.record_hash_exits(exit)
          states = exit.context.type_env.class_states
          singleton = exit.self_type
          if singleton.is_a?(AST::Types::Name::Singleton)
            exit.typing.defined_classes << singleton.name
            exit.typing.coded_classes << singleton.name unless TypeInference::ConstructorBindingAnalyzer::BodyCode.inert?(node, exit.typing, exit.constructor_bindings)
            memos = ClassMemos.memo_values(exit).select { |_, type| type.is_a?(AST::Types::Nil) || type.is_a?(AST::Types::Record) }
            ivars = held(exit, singleton).merge(memos)
            states = ivars.empty? ? states.except(singleton.name) : states.merge(singleton.name => ivars)
          end
          outer.update_type_env { |env| env.update(class_states: states) }
        end

        # The class states a call hands its callee: those of the classes its
        # receiver and arguments reach (`reached_classes`), and those of the
        # classes its body, or a method it calls on `self` or on a constant,
        # names. `self`'s own include the memos whose value the env knows,
        # for a callee it is handed to.
        def of_call(constr, call)
          known = constr.context.type_env.class_states
          singleton = constr.self_type
          if singleton.is_a?(AST::Types::Name::Singleton)
            own = held(constr, singleton).merge(ClassMemos.memo_values(constr))
            known = known.merge(singleton.name => own) unless own.empty? && !Inherited.hook_call?(constr, call.node)
          end
          return known if known.empty? && constr.specialization_arguments(constr.method_context&.node)

          names, reached = reached_by(constr, call)
          constr.typing.asked_classes.merge(names).merge(reached.filter_map { |name| class_name(name) })
          known.select { |name, _| reached.include?(name) || names.include?(RelativeNames.of(name)) }
        end

        # The classes a call's body names (`named_classes`) and the class
        # objects its receiver and arguments reach (`reached_classes`).
        def reached_by(constr, call)
          receiver = call.is_a?(TypeInference::MethodCall::Typed) ? call.receiver_type : nil
          receiver = constr.self_type if receiver.is_a?(AST::Types::Self) && !constr.self_type.is_a?(AST::Types::Name::Singleton)
          [named_classes(constr, call), reached_classes(constr, [receiver, *argument_types(constr, call_arguments(constr.typing, call.node))])]
        end

        # A cached pure call stands for a later one written the same way only
        # while no class it reaches has moved since.
        def invalidate_reaching(constr, moved)
          stale = constr.context.type_env.pure_method_calls.filter_map do |node, (call, _)|
            names, reached = reached_by(constr, call)
            node if moved.any? { |name| reached.include?(name) || names.include?(RelativeNames.of(name)) }
          end
          stale.empty? ? constr : constr.update_type_env { |env| env.invalidate_pure_nodes(stale) }
        end

        # The class objects a callee can reach through what it is handed: a
        # class object itself, an instance's own class, and the values an
        # object holds, as its state knows them or its class declares them.
        def reached_classes(constr, types)
          Set[].tap { |found| types.each { |type| reach_classes(constr, type, found, Set[]) } }
        end

        def argument_types(constr, arguments)
          LocalReach.argument_values(arguments).filter_map do |argument|
            next unless constr.typing.has_type?(argument)

            type = constr.typing.type_of(node: argument)
            type.is_a?(AST::Types::Self) ? constr.self_type : type
          end
        end

        # The method body `arguments` keys, entered with the class states its
        # caller knew, and with `self`'s ivars as they were, but an object
        # the body reaches some other way than through calls made on it
        # (`TypeInference::HeldIvars#escapes?`) only with what holds under any
        # name. One checked for no call runs after the program has loaded.
        def entered_method(constr, method_context, self_type, env, arguments)
          unless arguments
            states = constr.specializations.loaded
            return env if states.empty?

            constr.typing.started_loaded = true

            own = self_type.is_a?(AST::Types::Name::Singleton) && states[self_type.name]
            env = env.refine_types(instance_variable_types: own) if own
            return env.update(class_states: own ? states.except(self_type.name) : states)
          end

          ivars = arguments.self_ivars
          if self_type.is_a?(AST::Types::Name::Instance)
            held = method_context.held_ivars(taken: constr.constructor_bindings.method(:answer_taken?)) { |name| ObjectStates::HeldIvar.reader_ivar(constr, self_type, name) }
            ivars = ivars.to_h { |ivar, type| [ivar, held.escapes?(ivar) ? HashMutation.flatten(ObjectStates.settled(constr, type)) : type] }
          end
          env.refine_types(instance_variable_types: ivars).update(class_states: arguments.class_states)
        end

        # The classes, as `named_classes` spells them, whose entering state a
        # check of a file may have read: those its calls asked for, any class
        # object a node was typed as, and those it left otherwise than it
        # entered them. Any other one it passed on as it got it.
        def observed(typing, entered, left)
          names = typing.asked_classes.dup
          typing.each_typing { |_, type| singletons(type, names) }
          entered.each { |name, ivars| names << class_name(name) unless left[name] == ivars }
          names
        end

        # The ivars of a class object whose state a call may carry: none a
        # method of the class may rewrite.
        def carried(constr, ivars)
          singleton = constr.self_type
          return ivars unless singleton.is_a?(AST::Types::Name::Singleton) && !ivars.empty?

          ivars.reject { |ivar, _| rewritable?(constr, singleton.name, ivar) }
        end

        # A call made in a class body may reach a method that rewrites one of
        # the class's ivars, by whatever path: those it held are known no
        # longer.
        def after_call(constr)
          singleton = constr.self_type
          return constr unless singleton.is_a?(AST::Types::Name::Singleton) && !constr.method_context

          env = constr.context.type_env
          stale = env.instance_variable_types.keys.select do |ivar|
            ObjectStates.state_in(env[ivar]) && rewritable?(constr, singleton.name, ivar)
          end
          return constr if stale.empty?

          constr.update_type_env do |current|
            current.refine_types(instance_variable_types: stale.to_h { |ivar| [ivar, ObjectStates.declared_ivar(constr, ivar)] })
          end
        end

        # Whether `arguments` hand `self` on: `self` itself, or the class
        # object `self` is among `handed`.
        def hands_self?(constr, arguments, handed)
          singleton = constr.self_type
          return handed.include?(singleton.name) if singleton.is_a?(AST::Types::Name::Singleton)

          LocalReach.argument_values(arguments).any? do |value|
            constr.typing.has_type?(value) && constr.typing.type_of(node: value).is_a?(AST::Types::Self)
          end
        end

        def call_arguments(typing, node)
          case node.type
          when *Accumulators::LAMBDA_BODIES then SuperCalls.super_call?(node) ? call_arguments(typing, node.children[0]) : []
          when :zsuper then typing.explicit_super_of(node: node)&.children || []
          when :send, :csend then node.children.drop(2)
          when :super then node.children
          else []
          end
        end

        # The class objects among `arguments`, `self` included.
        def handed_classes(constr, arguments)
          LocalReach.argument_values(arguments).filter_map do |argument|
            next unless constr.typing.has_type?(argument)

            type = constr.typing.type_of(node: argument)
            type = constr.self_type if type.is_a?(AST::Types::Self)
            type.name if type.is_a?(AST::Types::Name::Singleton)
          end
        end

        # A call made on a class object whose state the env knows, or handed
        # one, leaves it holding what the call's own check left it, and where
        # nothing says so, only what no call can change. One that may store
        # into another class's hash memo, or, carrying the class to its callee
        # (`of_call`), change one of its other memos, leaves it as its check
        # left it there (`ClassMemos.stored_through`).
        def moved(constr, node, receiver_type, handed)
          states = constr.context.type_env.class_states
          receiver = receiver_type.name if receiver_type.is_a?(AST::Types::Name::Singleton)
          return constr unless states.any? { |name, ivars| name == receiver || handed.include?(name) || ivars.each_value.any? { |type| type.is_a?(AST::Types::Record) || type.is_a?(AST::Types::Nil) || ObjectStates.state_in(type) } }

          call = ObjectStates.recorded_call(constr, node)
          exit = Lazy.new { ObjectStates.exit_of(constr, node, under: :stateful?) }
          carried = Lazy.new { call.is_a?(TypeInference::MethodCall::Typed) ? of_call(constr, call).keys : [] }
          left = states.to_h do |name, ivars|
            singleton = AST::Types::Name::Singleton.new(name: name)
            next [name, ClassMemos.stored_through(constr, singleton, ivars, call, -> { exit.value&.classes&.[](name) }, carried: -> { carried.value.include?(name) })] unless name == receiver || handed.include?(name)

            next [name, ivars] if (name == receiver && ClassMemos.builds_only?(constr, call)) || (CollectionMutation.resolved?(call) && CollectionMutation.reflects_only?(call, constr, receiver_type, handed: (singleton if handed.include?(name))))

            moved = ObjectStates.moved_ivars(constr, singleton, ivars, name == receiver ? exit.value&.ivars : exit.value&.classes&.[](name))
            [name, moved.merge(ivars.select { |ivar, type| type.is_a?(AST::Types::Nil) && Allocated.kept_unset?(constr, singleton, ivar) })]
          end
          return constr if left == states

          moved = (states.keys | left.keys).reject { |name| states[name] == left[name] }
          invalidate_reaching(constr.update_type_env { |env| env.update(class_states: left.reject { |_, ivars| ivars.empty? }) }, moved)
        end

        # What a call's body may reach on its receiver, following the calls it
        # makes on `self`: the ivars it names, whether it observes which class
        # it runs on — by handing `self` on, or by calling on it a method the
        # project does not write (`const_set`, `name`) — and the methods it runs.
        Reach = Struct.new(:ivars, :observes_self, :methods)

        # Each method is the one the receiver's ancestry runs (`resolved_body`).
        def reach(constr, call)
          reach = Reach.new(Set[], false, Set[])
          return reach unless call.is_a?(TypeInference::MethodCall::Typed)

          receiver = call.receiver_type
          receiver = constr.self_type if receiver.is_a?(AST::Types::Self)
          receiver = ObjectStates.state_in(receiver)&.back_type || receiver
          receiver = receiver.back_type if receiver.is_a?(AST::Types::Literal)
          return reach unless receiver.is_a?(AST::Types::Name::Singleton) || receiver.is_a?(AST::Types::Name::Instance)

          reach.methods << call.method_name
          owner, body = ObjectStates.resolved_body(constr, receiver, call.method_name)
          visit_reach(constr, receiver, owner, body, reach, reach.methods) if body
          reach
        end

        private

        def visit_reach(constr, receiver, owner, body, reach, seen)
          reach.ivars.merge(body.ivars || []).merge(body.writes).merge([body.returns].compact)
          reach.observes_self ||= body.exposes_self
          body.self_sends.each do |sent|
            next unless seen.add?(sent)

            sent_owner, callee = ObjectStates.resolved_body(constr, receiver, sent)
            reach.observes_self ||= overridden?(constr, receiver, owner, sent, sent_owner)
            callee ? visit_reach(constr, receiver, sent_owner, callee, reach, seen) : reach.observes_self = true
          end
        end

        # Whether `sent`, called on `self` in a method `owner` defines, runs
        # another body on `receiver`, a subclass of `owner` or a class that
        # mixes it in, than on `owner` itself: the body then depends on which
        # class it runs on.
        def overridden?(constr, receiver, owner, sent, sent_owner)
          return false unless owner && owner != receiver.name

          on_owner =
            case constr.checker.factory.env.class_decls[owner]
            when RBS::Environment::ModuleEntry then AST::Types::Name::Instance.new(name: owner, args: [])
            when RBS::Environment::ClassEntry then receiver.is_a?(AST::Types::Name::Singleton) ? AST::Types::Name::Singleton.new(name: owner) : AST::Types::Name::Instance.new(name: owner, args: [])
            else return false
            end
          ObjectStates.resolved_body(constr, on_owner, sent)&.first != sent_owner
        end

        # `self`'s ivars a body leaves known: its memos' objects as they stand,
        # any other with what holds under any name.
        def held(constr, singleton)
          memos = memo_ivars(constr, singleton.name)
          ObjectStates.self_ivars(constr).filter_map do |ivar, type|
            kept = memos.include?(ivar) || ClassMemos.born_object(constr, singleton, ivar, ObjectStates.state_in(type)&.back_type)
            value = kept ? type : ObjectStates.settled(constr, type)
            [ivar, value] if ObjectStates.state_in(value)
          end.to_h
        end

        def rewritable?(constr, name, ivar)
          return false if memo_ivars(constr, name).include?(ivar)

          postconditions = constr.postconditions
          return true if postconditions.empty?

          constr.checker.factory.definition_builder.build_singleton(name).ancestors.ancestors.any? do |ancestor|
            postconditions.may_write?(ancestor.name.to_s, ivar)
          end
        rescue RBS::BaseError
          true
        end

        def singletons(type, names)
          case type
          when AST::Types::Name::Singleton then names << class_name(type)
          when AST::Types::Union, AST::Types::Intersection then type.types.each { |member| singletons(member, names) }
          end
        end

        def class_name(name)
          name = name.name if name.is_a?(AST::Types::Name::Singleton)
          RelativeNames.of(name) if name.is_a?(RBS::TypeName)
        end

        def memo_ivars(constr, name)
          ObjectStates.class_side_bodies(constr, AST::Types::Name::Singleton.new(name: name)).filter_map { |_, _, body| body&.memo&.first }.to_set
        end

        def reach_classes(constr, type, found, seen)
          case type
          when AST::Types::Name::Singleton
            found << type.name
          when AST::Types::Name::Instance
            return unless seen.add?(type)

            found << type.name
            type.args.each { |arg| reach_classes(constr, arg, found, seen) }
            declared_ivar_types(constr, type.name).each { |held| reach_classes(constr, held, found, seen) }
          when AST::Types::ObjectState
            reach_classes(constr, type.back_type, found, seen)
            type.ivars.each_value { |held| reach_classes(constr, held, found, seen) }
          when AST::Types::Union, AST::Types::Intersection, AST::Types::Tuple
            type.types.each { |member| reach_classes(constr, member, found, seen) }
          when AST::Types::Record
            type.elements.each_value { |member| reach_classes(constr, member, found, seen) }
          end
        end

        def declared_ivar_types(constr, name)
          by_checker = (DECLARED_IVAR_TYPES[constr.checker] ||= {})
          by_checker[name] ||= begin
            factory = constr.checker.factory
            factory.definition_builder.build_instance(name).instance_variables.each_value.map { |variable| factory.type(variable.type) }.freeze
          rescue RBS::BaseError
            [].freeze
          end
        end

        # Fixed by the environment, like `NAMED_CLASSES`.
        DECLARED_IVAR_TYPES = ObjectSpace::WeakKeyMap.new

        def named_classes(constr, call)
          names = Set[] #: Set[String]
          return names unless call.is_a?(TypeInference::MethodCall::Typed) && call.method_decls.size == 1

          method_name = call.method_decls.first.method_name
          singleton = method_name.is_a?(SingletonMethodName)
          owner = RelativeNames.of(method_name.type_name)
          by_registry = ((NAMED_CLASSES[constr.checker] ||= ObjectSpace::WeakKeyMap.new)[constr.constructor_bindings] ||= {})
          by_registry[[owner, method_name.method_name, singleton]] ||=
            Set[].tap { |found| visit_named(constr, owner, method_name.method_name, singleton, found, Set[]) }.freeze
        end

        # Fixed by the environment and the constructor bindings, which a run
        # replaces rather than changes: kept per checker and per registry, out
        # of the store's reads (felixefelip/steep#763). Both are weak keys: a
        # registry reaches its project's checker, so held by a value it would
        # keep that checker's environment alive.
        NAMED_CLASSES = ObjectSpace::WeakKeyMap.new

        # A call on `self` runs the body the class of `self` resolves, which is
        # `owner` or one of its subclasses; one on a constant, the body that
        # class object resolves; one on anything else, any body of that name.
        def visit_named(constr, owner, method_name, singleton, names, seen)
          return unless seen.add?([owner, method_name, singleton])

          registry = constr.constructor_bindings
          body = singleton ? registry.singleton_body_of(owner, method_name) : registry.body_of(owner, method_name)
          return unless body

          names.merge(body.consts)
          selves = [owner, *subclasses(constr, owner)]
          callees = body.self_sends.flat_map { |sent| selves.flat_map { |name| resolved_owners(constr, name, singleton, sent) } }
          callees += body.const_sends.flat_map { |constants, sent| constants.flat_map { |name| resolved_owners(constr, name, true, sent) } }
          callees += (body.other_sends || []).flat_map { |sent| registry.owners_of(sent).map { |name, on_class| [name, on_class, sent] } }
          callees.uniq.each { |name, on_class, sent| visit_named(constr, name, sent, on_class, names, seen) }
        end

        def subclasses(constr, owner)
          (constr.checker.factory.descendant_index.descendants(RBS::TypeName.parse("::#{owner}"), limit: ReflectionIntrinsics::MAX_DESCENDANTS) || []).map { |name| name.to_s.delete_prefix("::") }
        rescue RBS::BaseError, RuntimeError
          []
        end

        # Where `name`'s instances, or with `singleton` its class object,
        # find `sent` among their ancestors, as `[owner, on_class, sent]`.
        def resolved_owners(constr, name, singleton, sent)
          type_name = RBS::TypeName.parse("::#{name}")
          builder = constr.checker.factory.definition_builder
          definition = singleton ? builder.build_singleton(type_name) : builder.build_instance(type_name)
          definition.ancestors.ancestors.filter_map do |ancestor|
            on_class = ancestor.is_a?(RBS::Definition::Ancestor::Singleton)
            owner = RelativeNames.of(ancestor.name)
            [owner, on_class, sent] if constr.constructor_bindings.defines?(owner, sent, singleton: on_class)
          end
        rescue RBS::BaseError, RuntimeError
          []
        end
      end
    end
  end
end
