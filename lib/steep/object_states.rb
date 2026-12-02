module Steep
  # Where an `AST::Types::ObjectState` comes from and what it answers
  # (felixefelip/steep#205, stage 1).
  #
  #   reflection = Reflection.new(:posts)   # ::Reflection{@name: :posts}
  #   reflection.name                       # :posts
  #
  # Both are read off the call the checker already typed, against the method it
  # resolved to, and only ever narrow it: the declared return is the bound.
  #
  # An ivar no method but `initialize` writes holds under any name. One another
  # method writes holds only while a single local owns the object
  # (`TypeInference::HeldLocals`), and each call made through it moves it.
  module ObjectStates
    # `reads_only`: the method leaves the object as it was. It only answers an
    # ivar (`attr_reader`, `def x = @x`: a `reader`, which names it), or writes
    # none and only reads what they hold (`ClassMemos.reading_uses?`), which a
    # record in a record does not see.
    Effect = Struct.new(:bindings, :writes, :reads_only, :reader, keyword_init: true)

    # What a body left its receiver holding (`ivars`), each class object it
    # was handed the state of (`classes`), each record it was handed, by
    # position or keyword (`params`), and whether it kept `self` where its
    # text may hand it on (`keeps_self`, `KeptSelf`).
    # `name_error`: whether the body raises `NameError` for these arguments
    # (`NameErrors`), which a stateless body leaves alone.
    Exit = Struct.new(:ivars, :classes, :params, :keeps_self, :name_error, keyword_init: true)

    class << self
      # The locals handed on are settled here, ahead of the callee's
      # postconditions, so a fact one states about them (`unconditional.params`)
      # is not dropped by the settling.
      def answered(constr, call, node:, receiver_type:, arguments:)
        keyed = KeyedMemo.answered(constr, call, node) and return [keyed, constr]
        call = KeyedMemo.stored(constr, call, arguments) || call
        memo, constr = ClassMemos.remembered(constr, call, node)
        call = read(constr, memo || built(constr, call, node: node, arguments: arguments), receiver_type: receiver_type, arguments: arguments)
        call = HashMutation.entered_read(constr, HashMutation.handed_out(Yields.called(constr, Yields.block_given(constr, call, node), node), node, constr, receiver_type), node)
        call = Aliases.reminted_call(constr, call, node, receiver_type, arguments)
        [call, Aliases.spread_answer(handed_on(constr, arguments, Aliases.followed(constr, node, call)), call.return_type, receiver_type)]
      end

      # What a body checked under its receiver's contents, or handed records,
      # leaves the receiver and the records holding, of what it was entered
      # with: what it holds alike where it falls off and at each `return`.
      # Records handed to a body that returns early are left out.
      def record_exit(constr, def_node, pair)
        arguments = constr.specialization_arguments(def_node) or return
        jumps = Exits.returned(constr.typing, pair_body(def_node)) or return
        env = pair.context.type_env
        params = HashMutation.param_exits(constr, def_node, arguments, env)
        if Constructed.constructor?(constr, def_node) ? arguments.class_states.empty? : !arguments.stateful? && params.empty?
          return NameErrors.record(constr, def_node, pair) if jumps.empty? && !Constructed.constructor?(constr, def_node) && NameErrors.of_body(constr, pair_body(def_node), pair.type)
          return jumps.empty? ? Constructed.record(constr, def_node, pair, params: params) : nil
        end
        return unless jumps.empty? || params.empty?

        envs = pair.type.is_a?(AST::Types::Bot) ? jumps : [env, *jumps]
        ivars = Exits.common(envs.map { |left| Exits.left_values(left, arguments) })
        classes = arguments.class_states.keys.to_h { |name| [name, Exits.common(envs.map { |left| left.class_states.fetch(name, {}) })] }
        root = constr.typing
        root = root.parent while root.parent
        root.add_exit_ivars(def_node, Exit.new(ivars: ivars, classes: classes, params: params, keeps_self: KeptSelf.kept?(constr, def_node), name_error: NameErrors.of_body(constr, pair_body(def_node), pair.type)))
      end

      def pair_body(def_node)
        def_node.type == :defs ? def_node.children[3] : def_node.children[2]
      end

      # A value a state may hold: one nothing can change, or the contents of an
      # array, kept only where nothing else reaches it (`collection_confined?`).
      def state_value?(type)
        fixed?(type) || HashMutation.contents_state?(type) || type.is_a?(AST::Types::Tuple) || type.is_a?(AST::Types::RegexpLiteral) || type.is_a?(AST::Types::Name::Singleton) || type.is_a?(AST::Types::ClosedProc) ||
          (type.is_a?(AST::Types::Record) && type.elements.each_value.all? { |value| HashMutation.held_value?(value) || state_in(value) })
      end

      # A method runs whenever it is called, not where it is written: nothing
      # the class body around it cached about a call answers one there.
      def entered_method(env)
        env.pure_method_calls.empty? && env.class_states.empty? ? env : env.update(pure_method_calls: {}, class_states: {})
      end

      # The ivars of `self` whose object the env knows the state of, for a body
      # this one calls on `self` to start from.
      def self_ivars(constr)
        ClassStates.carried(constr, constr.context.type_env.instance_variable_types.select { |_, type| state_in(type) })
      end

      # `self_ivars` for `call`, with the ivars the body making it was entered
      # with, as they stand, and the memos whose value the env knows that its
      # body may read: all of them where it may hand `self` on.
      def call_ivars(constr, call)
        def_node = constr.method_context&.node
        entered = def_node && constr.specialization_arguments(def_node)
        ivars = entered ? Exits.left_values(constr.context.type_env, entered).merge(self_ivars(constr)) : self_ivars(constr)
        memos = ClassMemos.memo_values(constr)
        return ivars if memos.empty?

        reach = ClassStates.reach(constr, call)
        ivars.merge(memos.select { |ivar, _| reach.observes_self || reach.ivars.include?(ivar) })
      end

      # A `.new` call whose `initialize` binds an ivar from one of the values
      # it was passed, answering the object with that ivar known. Any other
      # call that answers a state answers the ivars that hold under any name,
      # since only `.new` hands back an object nothing else has, unless it
      # read them under a class state the caller hands on.
      def built(constr, call, node:, arguments:)
        unless initialize_call?(call)
          returned = state_in(call.return_type) && !ClassStates.of_call(constr, call).empty? ? call.return_type : settled(constr, call.return_type)
          return returned == call.return_type ? call : call.with_return_type(returned)
        end
        constructed = state_in(call.return_type)
        instance = constructed&.back_type || call.return_type
        return call unless instance.is_a?(AST::Types::Name::Instance)

        call = call.with_return_type(instance) if constructed
        chain = initialize_chain(constr, instance) or return call
        held = (fresh = contents_kept?(constr, node, instance, chain, Specializations.call_site_arguments(constr, node, call)&.key)) && held_value?(constr, node)
        rewritten = chain.flat_map { |_, body| body ? callee_writes(constr, instance, body, [:initialize]).to_a : [] }
        bindings = compose(chain).select do |ivar, _|
          held ? declared?(constr, instance, ivar) && !rewritten.include?(ivar) : never_rewritten?(constr, instance, ivar)
        end
        bound = arguments.all? { |argument| plain_argument?(argument) } ? bound_values(constr, instance, bindings, arguments, followed: held) : {}
        ivars = bound.merge(Constructed.kept(constr, constructed, held: held, contents: fresh, records: fresh && !held && kept_by_its_call?(constr, node, instance)))
        return call.with_return_type(Specializations.overrides(constr).exact(instance)) if ivars.empty?

        call.with_return_type(Aliases.labeled(constr, node, Aliases.bound(constr, AST::Types::ObjectState.new(back_type: instance, ivars: ivars), compose(chain), arguments)))
      end

      # What the locals a call touched hold once it returns: the receiver as
      # the method left it, met with the markers its postcondition refined it
      # by; and each local handed on as an argument with only the ivars that
      # hold under any name, since the callee may change or keep it
      # (`TypeInference::HeldLocals` keeps such a local out of anything it
      # cannot follow). `answered` settled those already on a typed call without
      # a block; this covers a block, an untyped receiver and the correlated
      # paths.
      def after_call(constr, node:, method_name:, receiver:, receiver_type:, arguments:)
        handed = ClassStates.handed_classes(constr, arguments)
        on_self = (receiver.nil? || receiver.type == :self || names_self?(constr, receiver)) && !Yields.frame_reader(constr, node)
        reaches_self = on_self || ClassStates.hands_self?(constr, arguments, handed)
        constr = BlockRun.after(constr, node, receiver_type, method_name) unless reaches_self
        if (variable = receiver && HeldIvar.variable(constr, receiver)) && holds_state?(receiver_type)
          left = Aliases.relabeled(receiver_type, left(constr, receiver_type, constr.context.type_env[variable], method_name, arguments, node))
          left = settled(constr, left) if ReturnedSelf.aliased?(constr, node, receiver_type, method_name)
          constr = Aliases.spread(HeldIvar.refine_variable(constr, receiver, left), left)
        end
        constr = Aliases.spread(constr, Aliases.relabeled(receiver_type, left(constr, receiver_type, nil, method_name, arguments, node))) if !variable && receiver && Aliases.labeled?(receiver_type)
        constr = ClassMemos.remembered_after(constr, receiver, receiver_type, method_name, arguments, node) if receiver
        exit = self_exit_or_unchanged(constr, node, on_self) if reaches_self
        constr = HeldIvar.moved(self_moved(constr, exit), exit) if reaches_self
        call = recorded_call(constr, node)
        constr = ClassMemos.after_class_call(constr, call, exit, (ClassStates.reach(constr, call) if reaches_self), hands_self: reaches_self && !on_self) unless !reaches_self && ClassMemos.builds_only?(constr, call)
        constr = ClassStates.moved(constr, node, receiver_type, handed)
        constr = ReflectionIntrinsics::Constants.named_by(ClassStates.after_call(constr), call, arguments)
        HashMutation.answer_taken(HashMutation.handed_back(handed_on(constr, arguments, Aliases.followed(constr, node, call)), node, arguments), node)
      end

      # The ivars of `self` a call's own check left, made on `self` or handed
      # it, or nil where it was not checked under them.
      def self_exit(constr, node, on_self)
        exit = exit_of(constr, node, under: :stateful?) or return
        on_self ? exit.ivars : (exit.classes[constr.self_type.name] if constr.self_type.is_a?(AST::Types::Name::Singleton))
      end

      # `self_exit`, or every ivar as it stands where the call evaluates a
      # string that only defines methods, is a core method that reaches no ivar
      # (`CollectionMutation.reaches_no_ivar?`) or a reflection `self` is handed
      # to, or a `super` reaching a core class's `initialize` (`initialize_chain`).
      def self_exit_or_unchanged(constr, node, on_self)
        exit = self_exit(constr, node, on_self)
        return exit if exit

        call = recorded_call(constr, node)
        constr.context.type_env.instance_variable_types if Specializations::Evals.defines_only?(constr.typing, node) || Supers.core_initializer?(call, node) || (on_self ? CollectionMutation.reaches_no_ivar?(call, constr) : CollectionMutation.keeps_handed?(call, constr, constr.self_type))
      end

      # A call on `self`, or one handed `self`, from a body checked under its
      # receiver's contents leaves them as that call's own check left them, and
      # where nothing says so, keeps only what no call can change.
      def self_moved(constr, exit)
        def_node = constr.method_context&.node or return constr
        arguments = constr.specialization_arguments(def_node) or return constr
        entered = arguments.self_ivars

        env = constr.context.type_env
        held = Exits.left_values(env, arguments).keys | entered.keys
        left = moved_ivars(constr, constr.self_type, held.to_h { |ivar| [ivar, env[ivar]] }, exit)
        constr.update_type_env do |current|
          (held | left.keys.select { |ivar| state_value?(left.fetch(ivar)) }).reduce(current) do |result, ivar|
            result.refine_types(instance_variable_types: { ivar => left.fetch(ivar) { declared_ivar(constr, ivar) } })
          end
        end
      end

      # What a call that may reach an object holding `ivars` leaves it holding:
      # what the call's own check left (`exit`), or only what no call can
      # change.
      def moved_ivars(constr, self_type, ivars, exit)
        return exit if exit

        ivars.reject do |ivar, type|
          !type || !fixed?(type) || state_in(type) || (type.is_a?(AST::Types::Nil) && ClassMemos.value_memo?(constr, self_type, ivar))
        end
      end

      def declared_ivar(constr, ivar)
        constr.context.type_env.declared_instance_variable_types[ivar] || AST::Builtin.any_type
      end

      # What the body a call reached left its receiver holding, where it was
      # checked under the contents this call's receiver holds (`:stateful?`),
      # or the records it was handed (`:hands_records?`).
      def exit_of(constr, node, under:)
        return unless %i[send csend super].include?(node.type) || Accumulators::LAMBDA_BODIES.include?(node.type)

        call = recorded_call(constr, node)
        return unless call.is_a?(TypeInference::MethodCall::Typed) && Specializations.method_key(call.method_decls)

        arguments = Specializations::Arguments.recorded(node, constr.typing) or return
        return unless arguments.public_send(under)

        key = Specializations.exit_key(constr, call, node, arguments) or return
        recorded_exit(constr, key, arguments)
      end

      def recorded_exit(constr, key, arguments)
        def_node = constr.method_context&.node
        in_checked_body = def_node ? !constr.specialization_arguments(def_node).nil? : false
        constr.specializations.exit_ivars(key, arguments, in_checked_body: in_checked_body, factory: constr.checker.factory)
      end

      # The type an ivar takes after an assignment, or nil to leave it at its
      # declaration: the value assigned where the declaration is a union (the
      # branch it selects, felixefelip/steep#16), where the value is a state,
      # or where the env held a refined view — a state's contents are no
      # longer what it holds.
      def assigned_ivar(current, declared_type, rhs_type, passed:)
        refined = declared_type && current != declared_type
        return rhs_type if passed && (declared_type.is_a?(AST::Types::Union) || refined || state_in(rhs_type))

        declared_type if refined
      end

      # A constant that is the class object `self` is, `Inflector` in
      # `Inflector`'s own body.
      def names_self?(constr, receiver)
        receiver.type == :const && constr.typing.has_type?(receiver) && constr.typing.type_of(node: receiver) == constr.self_type
      end

      def on_self?(node)
        %i[send csend].include?(node.type) && (node.children[0].nil? || node.children[0].type == :self)
      end

      def recorded_call(constr, node)
        constr.typing.call_of(node: node)
      rescue Typing::UnknownNodeError
        nil
      end

      def handed_on(constr, arguments, answer) = Aliases.handed_on(constr, handed_locals(arguments), arguments, answer)

      # `type` with every state reduced to the ivars no method but
      # `initialize` writes.
      def settled(constr, type)
        case type
        when AST::Types::ObjectState
          ivars = type.ivars.filter_map do |ivar, value|
            value = HashMutation.flatten(value)
            value = fixed?(value) ? value : HashMutation.held(constr, type.back_type, ivar, value, followed: false) || ArrayMutation.held(constr, type.back_type, ivar, value)
            [ivar, value] if value && never_rewritten?(constr, type.back_type, ivar)
          end.to_h
          ivars.empty? ? type.back_type : AST::Types::ObjectState.new(back_type: type.back_type, ivars: ivars)
        when AST::Types::Union, AST::Types::Intersection
          members = type.types.map { |member| settled(constr, member) }
          members == type.types ? type : type.class.build(types: members)
        else
          type
        end
      end

      # A reader called on an object whose ivar is known, answering what the
      # object holds. `call` unchanged for any other call. An object it holds
      # comes out with what holds under any name: only `self`'s are followed
      # (`HeldIvars`), and a second name for one would not be.
      def read(constr, call, receiver_type:, arguments:)
        value = held_value(constr, call, receiver_type, arguments) or return call
        # The checker cannot bind a block's parameters to the elements of `[]`.
        return call if (value.is_a?(AST::Types::Tuple) && value.types.empty?) || !constr.check_relation(sub_type: value, super_type: call.return_type).success?

        call.with_return_type(value)
      end

      # What `call`, a reader on an object whose ivar is known, answers, or nil.
      def held_value(constr, call, receiver_type, arguments)
        state = (held = state_in(receiver_type)) || EnteredSelf.state(constr, receiver_type, call)
        ivar = state && arguments.empty? && reader_ivar(constr, state, call)
        value = ivar && state.ivar_type(ivar) or return
        held ? settled(constr, value) : value
      end

      # The ivar `call`, a reader on an object in `state`, answers.
      def reader_ivar(constr, state, call)
        constr.attr_method_backing_ivar(call.method_decls) || bound_reader_ivar(constr, state, call)
      end

      # The state `type` is, alone or met with the markers a postcondition
      # refined it by (`Reflection{@name: :articles} & Reflection::AfterRename`).
      def state_in(type)
        case type
        when AST::Types::ObjectState then type
        when AST::Types::Intersection then type.types.grep(AST::Types::ObjectState).first
        end
      end

      # The `initialize` methods `Klass.new` runs, from the one it calls to the
      # last one a `super` reaches (felixefelip/steep#230), as
      # `[owner, initializer]` pairs. Which one runs, and which one a `super`
      # reaches, is the RBS definition's answer, so an inherited `initialize`
      # and one from an included module are found the way any other method
      # is. Nil when the chain cannot be read whole:
      #
      # - a Ruby `initialize` the RBS does not place there would run first;
      # - one the project defines twice, or that could not be read;
      # - a `super` that may not run, or reaches a body with no source but a
      #   core class's (`BasicObject#initialize`, `Array#initialize`: C, which
      #   writes no ivar, and ends the chain).
      #
      # One the class body defines only in a branch it never takes is not
      # there to run, whatever the RBS declares.
      # The key `Klass.new` is recorded under: the class whose `initialize` the
      # chain starts at.
      def constructor_key(chain) = "#{RelativeNames.of(chain.first[0])}.new"

      def initialize_chain(constr, instance)
        registry = constr.constructor_bindings
        definition = constr.checker.factory.definition_builder.build_instance(instance.name)
        ancestors = definition.ancestors.ancestors.map(&:name)
        method = definition.methods[:initialize] or return nil

        chain = [] #: Array[[RBS::TypeName, TypeInference::ConstructorBindingAnalyzer::Body?]]
        passed = 0
        loop do
          owner = method.implemented_in or return nil
          index = ancestors.index(owner) or return nil
          return nil if index < passed
          skipped = ancestors[passed...index] || []
          return nil if skipped.any? { |name| !registry.initializers_for(name.to_s).empty? }

          initializers = registry.initializers_for(owner.to_s)
          if initializers.empty? && registry.unreached?("#{RelativeNames.of(owner)}#initialize")
            method = method.super_method or return nil
            next
          end
          if initializers.empty?
            return nil unless Project::LiteralMethodRegistry::CORE_CLASSES.include?(RelativeNames.of(owner))
            chain << [owner, nil]
            return chain
          end
          initializer = initializers.first
          return nil unless initializers.size == 1 && initializer

          chain << [owner, initializer]
          passed = index + 1
          case initializer.super_args
          when nil then return chain
          when :opaque then return nil
          end
          method = method.super_method or return nil
        end
      rescue RBS::BaseError
        nil
      end

      # Whether `self` may reach anything but a call made on it, here or in a
      # method this calls on `self`. One with no body to read may: `itself`,
      # `tap` and `define_singleton_method` hand it on.
      def exposes_self?(constr, instance, body, visiting)
        return true if body.exposes_self && !BlockRun.in_place?(constr, instance, body.iterations)

        body.self_sends.any? do |name|
          next false if visiting.include?(name)

          _, callee = resolved_body(constr, instance, name)
          callee ? exposes_self?(constr, instance, callee, [*visiting, name]) : !LiteralIntrinsics.answers_from_arguments?(constr, instance, name)
        end
      end

      # What `method_name` does to an instance of `instance`: the ivars it may
      # write, from `may_write` (closed over the methods it calls on `self`),
      # and the ones its body binds to an argument and nothing it calls on
      # `self` may write after. Nil when the body cannot be read, calls
      # `super`, or may hand `self` on; and until `steep check` has written a
      # sidecar, since nothing then says what any method writes.
      def method_effect(constr, instance, method_name, visiting = [])
        return nil if constr.postconditions.empty?

        owner, body = resolved_body(constr, instance, method_name)
        return KeyedMemo.effect(constr, instance, body) if body&.keyed_memo
        return nil if owner.nil? || body.nil? || body.super_args || exposes_self?(constr, instance, body, [method_name])

        rewritten = callee_writes(constr, instance, body, [method_name])
        writes = may_write(constr, owner, method_name) | rewritten
        reads_only = writes.empty? && body.self_sends.empty? &&
                     (!body.returns.nil? || body.ivar_uses.all? { |ivar, uses| Nested.reads_ivar?(constr, instance, ivar, uses, [*visiting, [instance, method_name]]) })
        Effect.new(bindings: body.bindings.reject { |ivar, _| rewritten.include?(ivar) }, writes: writes, reads_only: reads_only, reader: body.returns)
      end

      # `[owner, body]` for the `method_name` an instance of `type` runs, or
      # the class object `type` names when it is a singleton. Which one runs is
      # the RBS definition's answer, as for `initialize`
      # (felixefelip/steep#230), down to the ancestor whose source defines it
      # where the RBS places it on a class that inherits it. Nil when a Ruby
      # method of that name the RBS does not place would run first.
      def resolved_body(constr, type, method_name)
        registry = constr.constructor_bindings
        singleton = type.is_a?(AST::Types::Name::Singleton)
        builder = constr.checker.factory.definition_builder
        definition = singleton ? builder.build_singleton(type.name) : builder.build_instance(type.name)
        owner = definition.methods[method_name]&.implemented_in or return nil
        ancestors = definition.ancestors.ancestors
        index = ancestors.index { |ancestor| ancestor.name == owner } or return nil
        return nil if defining_ancestor(registry, ancestors.take(index), method_name)

        source = defining_ancestor(registry, ancestors.drop(index), method_name) or return nil
        sole_body(registry, source, method_name)
      rescue RBS::BaseError
        nil
      end

      # The first of `ancestors` whose source defines `method_name`.
      def defining_ancestor(registry, ancestors, method_name)
        ancestors.find { |ancestor| ancestor_defines?(registry, ancestor, method_name) }
      end

      # `[ancestor's name, body]` where `ancestor` defines `method_name` once.
      def sole_body(registry, ancestor, method_name)
        bodies = ancestor_bodies(registry, ancestor)[method_name]
        [ancestor.name, bodies.first] if bodies&.size == 1
      end

      # The bodies an ancestor contributes to the methods of the object it is
      # an ancestor of: a class's `def self.` methods on a class object's side,
      # the instance methods of a module it extends, or of a class or module
      # on an instance's side.
      def ancestor_bodies(registry, ancestor)
        ancestor.is_a?(RBS::Definition::Ancestor::Singleton) ? registry.singleton_method_bodies(ancestor.name) : registry.method_bodies(ancestor.name)
      end

      def ancestor_defines?(registry, ancestor, method_name)
        ancestor_bodies(registry, ancestor).key?(method_name)
      end

      # `[owner, method name, body]` for every body on the class object's side
      # of `singleton`'s ancestors.
      def class_side_bodies(constr, singleton)
        registry = constr.constructor_bindings
        ((CLASS_SIDE_BODIES[constr.checker] ||= ObjectSpace::WeakKeyMap.new)[registry] ||= {})[singleton.name] ||= begin
          constr.checker.factory.definition_builder.build_singleton(singleton.name).ancestors.ancestors.flat_map do |ancestor|
            ancestor_bodies(registry, ancestor).flat_map { |method_name, bodies| bodies.map { |body| [ancestor.name, method_name, body] } }
          end.freeze
        rescue RBS::BaseError
          [].freeze
        end
      end

      # Fixed by the environment and the constructor bindings, like
      # `ClassStates::NAMED_CLASSES`.
      CLASS_SIDE_BODIES = ObjectSpace::WeakKeyMap.new

      # A method whose body this cannot read leaves only what holds under any
      # name.
      # What a call leaves the object it was made on holding: what its own
      # check under the object's contents left (`exit_of`); otherwise what its
      # effect binds, and only the ivars no call can change — an array crosses a
      # call only through a check that followed it.
      def changed(constr, state, method_name, arguments, node)
        if (exit = exit_of(constr, node, under: :stateful?)&.ivars)
          kept = exit.select { |ivar, value| !value.is_a?(AST::Types::Tuple) || ClassMemos.collection_confined?(constr, state.back_type, ivar) }
          return kept.empty? ? state.back_type : AST::Types::ObjectState.new(back_type: state.back_type, ivars: kept)
        end

        effect = MethodEffects.of(constr, state.back_type, method_name) or return settled(constr, state)
        plain = arguments.all? { |argument| plain_argument?(argument) }
        rebound = plain ? bound_values(constr, state.back_type, effect.bindings, arguments, followed: false) : {} #: Hash[Symbol, AST::Types::t]
        ivars = (effect.reader ? Nested.handed_out(constr, state, effect.reader) : HashMutation.flatten(state)).ivars.reject { |ivar, value| effect.writes.include?(ivar) || (!fixed?(value) && !effect.reads_only) }
        ivars.merge!(rebound)
        ivars.empty? ? state.back_type : AST::Types::ObjectState.new(back_type: state.back_type, ivars: ivars)
      end

      # A value nothing can change afterwards, or one of several. A String
      # literal names a value that can (felixefelip/steep#216), and so does an
      # array.
      def fixed?(type)
        case type
        when AST::Types::Literal then !type.value.is_a?(::String)
        when AST::Types::Nil, AST::Types::ObjectState then !HashMutation.contents_state?(type)
        when AST::Types::Union then type.types.all? { |member| fixed?(member) }
        else false
        end
      end

      # One argument, one position: a splat, keywords or a block pass move what
      # lands where.
      def plain_argument?(argument)
        !%i[splat kwargs block_pass forwarded_args forwarded_restarg].include?(argument.type)
      end

      # `Klass.new` resolved to the class's own `initialize`: a `def self.new`
      # answers whatever it likes.
      def initialize_call?(call)
        !call.method_decls.empty? &&
          call.method_decls.all? { |decl| decl.method_def&.member.respond_to?(:name) && decl.method_def.member.name == :initialize }
      end

      def refine_local(constr, name, type)
        return constr if constr.context.type_env[name] == type

        constr.update_type_env do |env|
          env.invalidate_pure_node(::Parser::AST::Node.new(:lvar, [name])).refine_types(local_variable_types: { name => type })
        end
      end

      # What the methods `body` calls on `self` may write, each resolved on
      # `instance`. `may_write` alone is closed in the class that defines the
      # caller, so it misses a subclass's override.
      def callee_writes(constr, instance, body, visiting)
        body.self_sends.each_with_object(Set[]) do |name, writes|
          next if visiting.include?(name)

          owner, callee = resolved_body(constr, instance, name)
          next unless owner

          writes.merge(may_write(constr, owner, name))
          writes.merge(callee_writes(constr, instance, callee, [*visiting, name])) if callee
        end
      end

      def held_value?(constr, node)
        constr.method_context&.held_locals&.held_value?(node) || HeldIvar.held_ivars(constr)&.held_value?(node) || false
      end

      private

      def bound_values(constr, instance, bindings, arguments, followed:)
        bindings.filter_map do |ivar, index|
          argument = arguments[index] or next
          next unless constr.typing.has_type?(argument)
          record = HashMutation.held_record(constr, instance, ivar, argument, followed: followed) and next [ivar, record]

          type = settled(constr, constr.literal_operand_type(argument, constr.typing.type_of(node: argument)))
          [ivar, type] if fixed?(type) || frozen_literal?(constr, argument, type)
        end.to_h
      end

      # A string written in a source under `# frozen_string_literal: true`,
      # which no name can change. Only as written: an interpolation builds a
      # string that is not frozen.
      def frozen_literal?(constr, node, type)
        return false unless node.type == :str && type.is_a?(AST::Types::Literal) && type.value.is_a?(::String)

        frozen_source?(constr.source)
      end

      def frozen_source?(source)
        @frozen_sources ||= ObjectSpace::WeakKeyMap.new
        return @frozen_sources[source] if @frozen_sources.key?(source)

        comments = Prism.parse(source.buffer.content).magic_comments
        @frozen_sources[source] = comments.any? { |comment| comment.key == "frozen_string_literal" && comment.value == "true" }
      end

      # Only a state alone keeps the markers the postcondition left in
      # `current`: a union member cannot tell which of them is its own.
      def left(constr, receiver_type, current, method_name, arguments, node)
        if receiver_type.is_a?(AST::Types::Union)
          return AST::Types::Union.build(types: receiver_type.types.map { |member| left(constr, member, nil, method_name, arguments, node) })
        end
        state = state_in(receiver_type) or return receiver_type

        changed = changed(constr, state, method_name, arguments, node)
        markers = markers_in(current, state)
        markers.empty? ? changed : AST::Types::Intersection.build(types: [changed, *markers])
      end

      def holds_state?(type)
        state_in(type) || (type.is_a?(AST::Types::Union) && type.types.any? { |member| state_in(member) })
      end

      def markers_in(current, state)
        return [] unless current.is_a?(AST::Types::Intersection)

        current.types.reject { |member| member.is_a?(AST::Types::ObjectState) || member == state.back_type }
      end

      def handed_locals(arguments)
        LocalReach.argument_values(arguments).filter_map { |value| value.children[0] if value.type == :lvar }
      end

      def may_write(constr, owner, method_name)
        constr.postconditions.lookup_instance(owner, method_name)&.may_write_ivars || Set[]
      end

      # `@ivar => call-site position` for the object `chain` leaves behind,
      # composed from the last `initialize` up. A `super` hands an ancestor's
      # binding on through the argument it passed at that position; an ivar
      # one level writes and another level also writes is bound by neither,
      # since which write lands last is a question of order this does not ask.
      def compose(chain)
        bindings = {} #: Hash[Symbol, Integer]
        writes = Set[] #: Set[Symbol]
        chain.reverse_each do |_, initializer|
          next unless initializer

          super_args = initializer.super_args
          inherited = {} #: Hash[Symbol, Integer]
          if super_args.is_a?(Array)
            bindings.each do |ivar, position|
              source = super_args[position]
              inherited[ivar] = source if source && !initializer.writes.include?(ivar)
            end
          end
          own = initializer.bindings.reject { |ivar, _| writes.include?(ivar) }
          bindings = inherited.merge(own)
          writes |= initializer.writes
        end
        bindings
      end

      # Nothing but an `initialize` writes `ivar`: no other method of the class
      # or of any ancestor has it in `may_write`. An `initialize` runs on the
      # object only while it is built, and the ones that do are the chain
      # `compose` already read; the others never run on it at all. That answer comes
      # from the postconditions sidecar, so with none loaded yet nothing is
      # fixed; and `may_write` only records ivars the RBS declares, so an
      # undeclared one is not either.
      #
      # Writes `may_write` does not see yet: felixefelip/steep#219 (a scoped
      # reopen, `define_method`, a constant-receiver `class_eval`) and #220
      # (writes from outside the class).
      def never_rewritten?(constr, instance, ivar)
        postconditions = constr.postconditions
        return false if postconditions.empty? || !declared?(constr, instance, ivar)

        definition = constr.checker.factory.definition_builder.build_instance(instance.name)
        definition.ancestors.ancestors.none? do |ancestor|
          postconditions.may_write_methods(ancestor.name.to_s, ivar).any? { |method| !HashMutation.built_only?(constr, instance, method) }
        end
      rescue RBS::BaseError
        false
      end

      def declared?(constr, instance, ivar)
        constr.checker.factory.definition_builder.build_instance(instance.name).instance_variables.key?(ivar)
      rescue RBS::BaseError
        false
      end

      # A reader written as `def name = @name` rather than `attr_reader`, in
      # the class or in the ancestor that defines it (felixefelip/steep#230).
      def bound_reader_ivar(constr, receiver_type, call)
        method_name = call.method_name or return nil
        resolved_body(constr, receiver_type.back_type, method_name)&.last&.returns
      end
    end
  end
end
