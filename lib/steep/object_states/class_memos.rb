module Steep
  module ObjectStates
    # The objects a class keeps in an ivar of its own through a memo
    # (`TypeInference::ConstructorBindingAnalyzer::Body#memo`), followed through
    # the class body that sets them up (felixefelip/steep#205, stage 3), and the
    # arrays such an object starts empty and only pushes onto.
    module ClassMemos
      EMPTY_HASH = AST::Types::Record.new(elements: {}, required_keys: Set[])

      class << self
        # A memo called on `self` hands back the object its ivar holds, as the
        # state the env knows it in (`TypeInference::ClassMemoAnalyzer`); or,
        # where the ivar is still `nil`, the one it builds.
        def remembered(constr, call, node)
          element = HashElements.answered(constr, call, node) and return [element, constr]
          return [settled_memo(constr, call), constr] unless ObjectStates.on_self?(node)
          hash_ivar = tracked_hash(constr, call)
          return remembered_hash(constr, call, hash_ivar) if hash_ivar

          return [call, constr] if handed_back?(constr, call)

          ivar, instance, wrappers = tracked_memo(constr, call)
          current = ivar && constr.context.type_env[ivar]
          state = ObjectStates.state_in(current) || (current.is_a?(AST::Types::Nil) && built(constr, call, node, ivar, instance, wrappers)) or return [settled_memo(constr, call), constr]
          [call.with_return_type(state), constr.update_type_env { |env| env.refine_types(instance_variable_types: { ivar => state }) }]
        end

        # A memo of a hash answers what the env knows it holds, or, where the
        # ivar is still `nil`, the empty hash it stores there. A method keyed on
        # one class reads what that class's body, and its subclasses' bodies,
        # left it holding (`stored_by_class_bodies`).
        def remembered_hash(constr, call, ivar)
          current = constr.context.type_env[ivar]
          state = current.is_a?(AST::Types::Nil) ? EMPTY_HASH : current
          state = stored_by_class_bodies(constr, call, ivar) || state unless state.is_a?(AST::Types::Record)
          return [nil, constr] unless state.is_a?(AST::Types::Record)

          [call.with_return_type(state), constr.update_type_env { |env| env.refine_types(instance_variable_types: { ivar => state }) }]
        end

        # What the hash holds in a method body run on one class, where every
        # store into it is made by a class body on its own class
        # (`ConstructorBindingRegistry#class_body_storing`) and no storing
        # method is one the runtime may call by itself: under each
        # key, what the bodies of the class and of each subclass left there. A
        # key some of them never store is optional, since a subclass's hash is
        # its own.
        def stored_by_class_bodies(constr, call, ivar)
          return unless constr.method_context

          singleton = Specializations.exact_self(constr) or return
          storing = constr.specializations.memoize(:"class_body_storing #{call.method_name} #{ivar}") do
            constr.constructor_bindings.class_body_storing(call.method_name, ivar, reaching: reaching(constr), in_place: in_place(constr))
          end
          return unless storing
          return if overrides_class_method?(constr, storing)

          descendants = constr.checker.factory.descendant_index.descendants(singleton.name, limit: ReflectionIntrinsics::MAX_DESCENDANTS) or return
          records = [singleton.name, *descendants].map do |name|
            return unless constr.constructor_bindings.class_bodies(name.to_s) <= 1

            left = constr.specializations.class_exit(name, ivar)
            left = EMPTY_HASH if left.nil? || left.is_a?(AST::Types::Nil)
            return unless left.is_a?(AST::Types::Record)

            left
          end
          merged_records(records)
        end

        # Every method the runtime calls on a class object by itself (a hook,
        # an operator, `const_missing`, ...) is one `Class` already has.
        def overrides_class_method?(constr, names)
          class_methods = constr.checker.factory.definition_builder.build_instance(AST::Builtin::Class.module_name).methods
          names.any? { |name| class_methods.key?(name) }
        end

        def merged_records(records)
          keys = records.flat_map { |record| record.elements.keys }.uniq
          elements = keys.to_h { |key| [key, AST::Types::Union.build(types: records.filter_map { |record| record.elements[key] })] }
          required = keys.select { |key| records.all? { |record| record.required_keys.include?(key) } }
          AST::Types::Record.new(elements: elements, required_keys: required.to_set)
        end

        # What each hash memo of the class holds where its body ends, for a
        # method run after it.
        def record_hash_exits(exit)
          singleton = exit.self_type
          return unless singleton.is_a?(AST::Types::Name::Singleton)

          ivars = ObjectStates.class_side_bodies(exit, singleton).filter_map { |_, _, body| body&.memoized_hash }.uniq
          return if ivars.empty?

          env = exit.context.type_env
          exit.typing.add_class_exit(singleton.name, ivars.to_h { |ivar| [ivar, env[ivar]] })
        end

        # The ivar of a call on `self` to a memo of an empty hash
        # (`Body#memoized_hash`) only the memo writes, and whose hash, and the
        # memo answering it, the project only stores into or reads from
        # (`HashMutation.confined?`).
        def tracked_hash(constr, call)
          singleton = constr.self_type
          return unless call.is_a?(TypeInference::MethodCall::Typed) && singleton.is_a?(AST::Types::Name::Singleton)

          tracked_hash_named(constr, singleton, call.method_name)
        end

        def tracked_hash_named(constr, singleton, method_name)
          return born_hash(constr, singleton, method_name) || forwarded_hash(constr, singleton, method_name) if method_name.start_with?("@")

          owner, body = ObjectStates.resolved_body(constr, singleton, method_name)
          ivar = body&.memoized_hash or return
          return unless MemoSlots.written_only_by?(constr, singleton, ivar, owner, method_name)
          uses = [method_name, ivar].flat_map { |name| Specializations::Receivers.uses_on(constr, name, singleton) }
          return unless HashMutation.confined?(constr.literal_method_registry, uses)

          ivar
        end

        # A hash a statement of the class body sets `ivar` to, reached through
        # the ivar itself: no method writes it, and the project only stores
        # into it or reads from it.
        def born_hash(constr, singleton, ivar)
          return unless constr.constructor_bindings.born_hashes(singleton.name).key?(ivar) && MemoSlots.written_only_by?(constr, singleton, ivar, nil, nil)

          ivar if HashMutation.confined?(constr.literal_method_registry, Specializations::Receivers.uses_on(constr, ivar, singleton))
        end

        # An object a statement of the class body sets `ivar` to with
        # `Klass.new`, reached through the ivar itself, kept on the terms
        # `tracked` keeps a memo's; or, where it forwards to a hash it keeps
        # (`ForwardedHash`), on the terms `born_hash` keeps a hash's.
        def born_object(constr, singleton, ivar, instance)
          return unless instance.is_a?(AST::Types::Name::Instance) && (constr.constructor_bindings.born_objects(singleton.name).key?(ivar) || Inherited.births(constr, singleton).include?(ivar))
          return unless fresh?(constr, instance) && MemoSlots.written_only_by?(constr, singleton, ivar, nil, nil)

          nested = ForwardedHash.nested(constr, instance)
          ivar if confined?(constr, singleton, instance, ivar, stores: nested ? ForwardedHash.store_names(constr, instance, nested) : Set[])
        end

        # The ivar of an object `born_object` keeps, where it holds a hash
        # the object forwards to.
        def forwarded_hash(constr, singleton, ivar)
          env = constr.context.type_env
          type = singleton == constr.self_type ? env[ivar] : env.class_states[singleton.name]&.[](ivar)
          ivar if ForwardedHash.record(constr, type) && born_object(constr, singleton, ivar, ObjectStates.state_in(type)&.back_type)
        end

        # Whether `type`, what `ivar` holds, is a hash memo's record: itself,
        # or kept by the object a class body set `ivar` to (`forwarded_hash`).
        def hash_held?(constr, singleton, ivar, type)
          type.is_a?(AST::Types::Record) || (ObjectStates.state_in(type) && !forwarded_hash(constr, singleton, ivar).nil?)
        end

        # What a memo still `nil` builds: the object `Klass.new` does, or, where
        # calls are made on it first, what the memo's own check, entered with
        # the ivar `nil`, left the ivar holding.
        def built(constr, call, node, ivar, instance, wrappers)
          return fresh_state(constr, instance) if wrappers.empty?

          key = Specializations.body_key(constr, call, node) or return
          arguments = Specializations.call_site_arguments(constr, node, call) or return
          ObjectStates.state_in(ObjectStates.recorded_exit(constr, key, arguments)&.ivars&.[](ivar))
        end

        # What `Klass.new` holds when its `initialize` chain is done: each array
        # it starts empty and only pushes onto afterwards, and each object it
        # builds and keeps, as its own `Klass.new` left it.
        def fresh_state(constr, instance)
          chain = ObjectStates.initialize_chain(constr, instance) or return
          empties = chain.flat_map { |_, body| body ? body.empties.to_a : [] }
          ivars = empties.select { |ivar| collection_confined?(constr, instance, ivar) }.to_h { |ivar| [ivar, AST::Types::Tuple.new(types: [])] }
          AST::Types::ObjectState.new(back_type: instance, ivars: built_objects(constr, instance, chain).merge(ivars))
        end

        # The objects, the values no call can change and the hashes the checker
        # follows that `Klass.new` called with nothing leaves in its ivars, as
        # its check recorded them (`Constructed`).
        def built_objects(constr, instance, chain)
          constructed = ObjectStates.state_in(constr.specializations.return_type(ObjectStates.constructor_key(chain), "()", factory: constr.checker.factory))
          constructed&.ivars&.select do |ivar, value|
            ObjectStates.state_in(value) || ObjectStates.fixed?(value) || HashMutation.held(constr, instance, ivar, value, followed: true) || ArrayMutation.held(constr, instance, ivar, value)
          end || {}
        end

        # The memos' ivars start `nil` in the one class body that runs code,
        # where no `inherited` of the project's has run on the class first,
        # unless that hook is checked ahead of the body (`Inherited`).
        def entered_class(constr, inherited_runs: false)
          singleton = constr.self_type
          return constr unless singleton.is_a?(AST::Types::Name::Singleton)

          registry = constr.constructor_bindings
          return constr unless registry.class_bodies(singleton.name.to_s) <= 1

          definition = constr.checker.factory.definition_builder.build_singleton(singleton.name)
          ancestors = definition.ancestors.ancestors.map { |ancestor| ancestor.name.to_s }
          return constr if !inherited_runs && ancestors.any? { |name| registry.defines?(name, :inherited, singleton: true) }

          memos = ObjectStates.class_side_bodies(constr, singleton).filter_map { |_, _, body| body&.memoizes }
          memos += [registry.born_hashes(singleton.name), registry.born_objects(singleton.name)].flat_map { |born| born.filter_map { |ivar, how| ivar if how == :or_asgn } }
          memos += Inherited.births(constr, singleton) if inherited_runs
          return constr if memos.empty?

          constr.update_type_env { |env| env.refine_types(instance_variable_types: memos.to_h { |ivar| [ivar, AST::Builtin.nil_type] }) }
        rescue RBS::BaseError
          constr
        end

        # The memos of `self`'s class that hold no object state and whose value
        # the env knows: still `nil`, or a class or module, which nothing but
        # the memo writes and the memo writes only while it is `nil`.
        def memo_values(constr)
          singleton = constr.self_type
          return {} unless singleton.is_a?(AST::Types::Name::Singleton)

          env = constr.context.type_env
          value_memos(constr, singleton).filter_map do |ivar, owner, method_name|
            type = env[ivar]
            next unless type.is_a?(AST::Types::Nil) || type.is_a?(AST::Types::Name::Singleton) || hash_held?(constr, singleton, ivar, type)
            next if type == env.declared_instance_variable_types[ivar]

            [ivar, type] if written_only_through?(constr, singleton, ivar, owner, method_name)
          end.to_h
        end

        # Whether every method that may write `ivar` does so only by calling
        # the memo: none but the memo writes it itself, and every other one's
        # body is readable.
        def written_only_through?(constr, singleton, ivar, owner, method_name)
          bodies = ObjectStates.class_side_bodies(constr, singleton).group_by { |name, method, _| [name, method] }
          constr.checker.factory.definition_builder.build_singleton(singleton.name).ancestors.ancestors.all? do |ancestor|
            constr.postconditions.may_write_methods(ancestor.name.to_s, ivar).all? do |writer|
              next true if (ancestor.name == owner && writer == method_name) || (owner.nil? && Inherited.while_created?(constr, singleton, writer))

              found = bodies[[ancestor.name, writer]] || []
              found.size == 1 && found.first[2] && !found.first[2].writes.include?(ivar)
            end
          end
        rescue RBS::BaseError
          false
        end

        def value_memo?(constr, singleton, ivar)
          singleton.is_a?(AST::Types::Name::Singleton) && value_memos(constr, singleton).any? { |memo, _, _| memo == ivar }
        end

        # `[ivar, owner, method name]` for each `def self.m = @ivar ||= value`
        # on the class's ancestors, and `[ivar, nil, ivar]` for each hash or
        # object the class body (`born_hash`, `born_object`), or an
        # `inherited` hook of its ancestors, sets an ivar to.
        # One whose `Klass.new` they follow holds no object state only while it
        # is `nil`.
        def value_memos(constr, singleton)
          constr.specializations.memoize(:"value_memos #{singleton.name}") do
            memos = ObjectStates.class_side_bodies(constr, singleton).filter_map do |owner, method_name, body|
              [body.memoizes, owner, method_name] if body&.memoizes
            end
            registry = constr.constructor_bindings
            born = registry.born_hashes(singleton.name).keys | registry.born_objects(singleton.name).keys | Inherited.births(constr, singleton)
            memos + born.map { |ivar| [ivar, nil, ivar] }
          end
        end

        # `@x ||= value` where the env knows more of `@x` than its declaration:
        # known `nil`, the value is assigned; known set, it is not evaluated,
        # and the arm left is recorded for what reads the body's flow.
        def or_assigned(constr, node, hint)
          asgn, rhs = node.children
          env = constr.context.type_env
          current = env[asgn.children[0]]
          declared = env.declared_instance_variable_types[asgn.children[0]]
          arm = or_arm(current, declared) if node.type == :or_asgn
          settled = arm.nil? && SettledMemo.answers?(constr, node)
          arm = :then if settled
          constr.typing.add_arm(node, arm)

          type, after = constr.synthesize(rhs, hint: declared || hint)
          type = SettledMemo.value(after, rhs, type) if settled
          return [current, constr] if arm == :else

          pair = after.ivasgn(asgn, type)
          arm == :then ? born(pair, asgn.children[0], rhs) : pair
        end

        # A class body setting a hash it keeps (`born_hash`) to `{}` leaves it
        # holding the empty record; one setting an object it keeps
        # (`born_object`) to `Klass.new`, what `Klass.new` holds.
        def born(pair, ivar, value)
          constr = pair.constr
          singleton = constr.self_type
          return pair unless !constr.method_context && singleton.is_a?(AST::Types::Name::Singleton)

          state = born_state(constr, singleton, ivar, value, pair.type) or return pair
          pair.with(constr: constr.update_type_env { |env| env.refine_types(instance_variable_types: { ivar => state }) })
        end

        def born_state(constr, singleton, ivar, value, type)
          return EMPTY_HASH if value.type == :hash && value.children.empty? && born_hash(constr, singleton, ivar)
          return unless TypeInference::ConstructorBindingAnalyzer::HandedBack.fresh_object?(value)

          instance = ObjectStates.state_in(type)&.back_type || type
          fresh_state(constr, instance) if born_object(constr, singleton, ivar, instance)
        end

        def or_arm(current, declared)
          return nil if current.nil? || current == declared

          case current
          when AST::Types::Nil then :then
          when AST::Types::Name::Singleton, AST::Types::ObjectState, AST::Types::Record then :else
          end
        end

        # In a class body, a call that may run a memo still `nil`
        # (`may_set?`) leaves it holding what the call's own check left it, or
        # what its declaration says. So does a memo whose object a method the
        # call runs (`reach`, `ClassStates.reach`) yields to a block.
        def after_class_call(constr, call, exit, reach, hands_self:)
          reached = reach&.methods
          return constr if constr.method_context

          singleton = constr.self_type #: AST::Types::Name::Singleton
          moved = memo_values(constr).select do |ivar, type|
            type.is_a?(AST::Types::Nil) ? may_set?(constr, singleton, call, ivar, reach, hands_self) : hash_held?(constr, singleton, ivar, type) && may_store?(constr, singleton, call, ivar, type)
          end
          moved = moved.merge(yielded_memos(constr, reached)) if reached
          moved = moved.merge(yielded_elsewhere(constr, singleton, call))
          return constr if moved.empty?

          exit ||= (call.is_a?(TypeInference::MethodCall::Typed) && ObjectStates.exit_of(constr, call.node, under: :stateful?)&.classes&.[](singleton.name)) || {}
          constr.update_type_env do |env|
            env.invalidate_self_pure_calls.refine_types(instance_variable_types: moved.to_h { |ivar, _| [ivar, exit.fetch(ivar) { ObjectStates.declared_ivar(constr, ivar) }] })
          end
        end

        # What a call that may change a memo of `singleton`, without reaching
        # the class object, leaves the class holding: what its check left
        # there (`left`), or none. Only one `carried` to the class
        # (`ClassStates.of_call`) may, by storing into a hash memo, running a
        # memo still unset or a method yielding a memo's object; one not
        # carried to it is followed only by name, which is not precise enough
        # to say it does.
        def stored_through(constr, singleton, ivars, call, left, carried:)
          return ivars unless carried.call

          ivars.filter_map do |ivar, type|
            unset = type.is_a?(AST::Types::Nil)
            held = !unset && hash_held?(constr, singleton, ivar, type)
            changes = if held then may_store?(constr, singleton, call, ivar, type) || may_rewrite?(constr, singleton, call, ivar)
                      elsif unset then may_set?(constr, singleton, call, ivar, nil, false)
                      else ObjectStates.state_in(type) && may_yield?(constr, singleton, call, ivar)
                      end
            next [ivar, type] unless changes && !(unset && Allocated.kept_unset?(constr, singleton, ivar))

            value = left.call&.[](ivar)
            [ivar, value] if value && ((unset && value.is_a?(AST::Types::Nil)) || hash_held?(constr, singleton, ivar, value) || (!held && ObjectStates.state_in(value)))
          end.to_h
        end

        # Whether `call` may run a method of `singleton`'s that assigns `ivar`
        # anew: not one that runs only while the class is created, which its
        # known state says is done.
        def may_rewrite?(constr, singleton, call, ivar) = !call.is_a?(TypeInference::MethodCall::Typed) || ObjectStates.class_side_bodies(constr, singleton).any? { |_, writer, body| (body.nil? || body.writes.include?(ivar)) && !Inherited.while_created?(constr, singleton, writer) && closure_runs?(constr, call, running_closure(constr, writer)) }

        # Whether `call` may run a store into the hash a memo of `singleton`
        # keeps in `ivar` (`ConstructorBindingRegistry#storing_closure`).
        def may_store?(constr, singleton, call, ivar, type) = !call.is_a?(TypeInference::MethodCall::Typed) || value_memos(constr, singleton).any? { |held, _, method_name| held == ivar && closure_runs?(constr, call, storing_closure(constr, ivar, method_name, type)) }

        # Whether `call` may run the memo that writes `ivar`, the one method
        # that does (`written_only_through?`): by name, or through a `self` it
        # or a body it runs hands on, which is followed only by type.
        def may_set?(constr, singleton, call, ivar, reach, hands_self)
          return true if !call.is_a?(TypeInference::MethodCall::Typed) || hands_self || reach&.observes_self

          value_memos(constr, singleton).any? do |held, owner, method_name|
            next false unless held == ivar

            owner.nil? || closure_runs?(constr, call, running_closure(constr, method_name))
          end
        end

        # Whether `call` may run a method that yields the object a memo of
        # `singleton` keeps in `ivar` to a block (`Yields`), which may change it
        # from another class's body.
        def may_yield?(constr, singleton, call, ivar)
          return true unless call.is_a?(TypeInference::MethodCall::Typed)

          value_memos(constr, singleton).any? do |held, _, method_name|
            held == ivar && constr.constructor_bindings.uses_of(method_name).any? do |use|
              use.kind == :yielded && closure_runs?(constr, call, running_closure(constr, use.called))
            end
          end
        end

        def running_closure(constr, method_name)
          constr.specializations.keep([:running_closure, method_name]) do
            constr.constructor_bindings.running_closure(method_name, reaching: reaching(constr), in_place: in_place(constr))
          end
        end

        # Whether `call` is one of `closure`'s, or the runtime may run one of
        # them with no send written for it; any call may where there is none.
        def closure_runs?(constr, call, closure)
          closure.nil? || closure.methods.include?(call.method_name) || (closure.constructs && call.method_name == :new) ||
            called_implicitly?(constr, closure.methods)
        end

        # The methods that may store into the hash a memo keeps in `ivar`: by
        # the hash's own methods, or by those of the object `ivar` holds that
        # forward to it.
        def storing_closure(constr, ivar, method_name, type)
          registry = constr.constructor_bindings
          state = ObjectStates.state_in(type)
          nested = state && ForwardedHash.nested(constr, state.back_type)
          unless state && nested
            return constr.specializations.keep([:storing_closure, method_name, ivar]) do
              registry.storing_closure(method_name, ivar, reaching: reaching(constr), in_place: in_place(constr))
            end
          end

          constr.specializations.keep([:forwarded_storing_closure, ivar]) do
            registry.forwarded_storing_closure(ivar, reaching: reaching(constr), in_place: in_place(constr))
          end
        end

        def reaching(constr) = ->(call, owners) { Specializations::Receivers.reaches?(constr, call, owners) }

        def in_place(constr) = ->(call) { call.blocks.last.all? { |site, method_name| BlockRun.runs_in_place?(constr, site, method_name) } }

        # A method the runtime may call with no send written for it: one of
        # `Class`'s, or of a protocol declared as a top-level interface
        # (`_ToA`, `_ToInt`, `_Each`, ...).
        def called_implicitly?(constr, names)
          overrides_class_method?(constr, names) || names.any? { |name| protocol_methods(constr).include?(name) }
        end

        # Asked for at nearly every call, and fixed by the environment alone:
        # kept per checker rather than in the store, whose reads it would only
        # fill (felixefelip/steep#763).
        PROTOCOL_METHODS = ObjectSpace::WeakKeyMap.new

        def protocol_methods(constr)
          builder = constr.checker.factory.definition_builder
          PROTOCOL_METHODS[constr.checker] ||= builder.env.interface_decls.each_key.select { |name| name.namespace.empty? }.flat_map { |name| builder.build_interface(name).methods.keys }.to_set.freeze
        end

        # `Klass.new` whose `initialize` chain only binds or stores what it is
        # handed, making no call and no `yield`: it reaches no class's memo,
        # whatever block or callable it was given.
        def builds_only?(constr, call)
          return false unless call.is_a?(TypeInference::MethodCall::Typed) && ObjectStates.initialize_call?(call)

          instance = call.return_type
          instance = ObjectStates.state_in(instance)&.back_type || instance
          return false unless instance.is_a?(AST::Types::Name::Instance)

          chain = ObjectStates.initialize_chain(constr, instance) or return false
          chain.all? { |_, body| body.nil? || !body.calls }
        end

        # The memos of `self` holding an object that a call not made on `self`
        # may hand to a block, by a method it reaches that yields it
        # (`may_yield?`): `Other.boot` running `Inflector.inflections { … }`.
        def yielded_elsewhere(constr, singleton, call)
          return {} unless singleton.is_a?(AST::Types::Name::Singleton)

          env = constr.context.type_env
          value_memos(constr, singleton).filter_map do |ivar, _, _|
            [ivar, env[ivar]] if ObjectStates.state_in(env[ivar]) && may_yield?(constr, singleton, call, ivar)
          end.to_h
        end

        def yielded_memos(constr, reached)
          singleton = constr.self_type
          return {} unless singleton.is_a?(AST::Types::Name::Singleton)

          env = constr.context.type_env
          value_memos(constr, singleton).filter_map do |ivar, _, method_name|
            yielders = constr.constructor_bindings.uses_of(method_name).filter_map { |use| use.called if use.kind == :yielded }
            [ivar, env[ivar]] if ObjectStates.state_in(env[ivar]) && reached.intersect?(yielders)
          end.to_h
        end

        # A call made on what a memo answered moves the object its ivar holds.
        # Where nothing was known yet, it is still that one object, so what the
        # call binds is known from here.
        def remembered_after(constr, receiver, receiver_type, method_name, arguments, node)
          constr = HashElements.after(constr, receiver, method_name, arguments, node)
          return constr unless ObjectStates.on_self?(receiver)

          memo_call = ObjectStates.recorded_call(constr, receiver)
          ivar, instance = tracked_memo(constr, memo_call) if memo_call
          return constr unless ivar && instance

          state = ObjectStates.state_in(receiver_type) || AST::Types::ObjectState.new(back_type: instance, ivars: {})
          remembered_as(constr, receiver, ivar, ObjectStates.changed(constr, state, method_name, arguments, node))
        end

        # The memo `receiver` called left holding `left`.
        def remembered_as(constr, receiver, ivar, left)
          constr.update_type_env do |env|
            env = env.refine_types(instance_variable_types: { ivar => left })
            # The memo call is pure, and a second one is answered from the cache.
            env.pure_method_calls.key?(receiver) ? env.refine_types(pure_call_types: { receiver => left }) : env.invalidate_pure_node(receiver)
          end
        end

        # `[ivar, instance]` for a call on `self` to a class's memo
        # (`Body#memo`) whose object no code the project holds can reach but
        # through a call on it: `initialize` does not hand it on, no other method
        # may write the ivar, every use of the memo and of its ivar is the
        # receiver of a call whose effect is known, and only a statement of a
        # class body, made on `self`, may call more than a reader on it.
        def tracked_memo(constr, call)
          singleton = constr.self_type
          return unless call.is_a?(TypeInference::MethodCall::Typed) && singleton.is_a?(AST::Types::Name::Singleton)

          instance = constr.typing.nominal_of(node: call.node) || call.return_type
          tracked(constr, singleton, call.method_name, ObjectStates.state_in(instance)&.back_type || instance, nil)
        end

        # `receiver`: the class a call names, where it is made on a constant
        # rather than on `self`.
        def tracked(constr, singleton, method_name, instance, receiver)
          owner, body = ObjectStates.resolved_body(constr, singleton, method_name)
          ivar, classes, wrappers, by_self, allocated, fallbacks = body&.memo
          return unless ivar && !allocated && instance.is_a?(AST::Types::Name::Instance) && classes.include?(RelativeNames.of(instance.name))
          return if by_self && !built_here?(constr, owner, receiver: receiver)
          return unless fresh?(constr, instance) && MemoSlots.written_only_by?(constr, singleton, ivar, owner, method_name)
          return unless [method_name, ivar].all? { |used| confined?(constr, singleton, instance, used) }
          return unless wrappers.all? { |name| Tap.resolves?(constr, instance, name) } && MemoFallbacks.falsy?(constr, fallbacks)

          [ivar, instance, wrappers]
        end

        # The object a memo `@ivar ||= Klass.new` whose ivar nothing else
        # writes holds, with the ivars no method but `initialize` writes.
        def settled_memo(constr, call)
          return unless call.is_a?(TypeInference::MethodCall::Typed)

          singleton = call.receiver_type.is_a?(AST::Types::Self) ? constr.self_type : call.receiver_type
          return unless singleton.is_a?(AST::Types::Name::Singleton)

          owner, body = ObjectStates.resolved_body(constr, singleton, call.method_name)
          ivar, classes, wrappers, by_self, allocated, fallbacks = body&.memo
          instance = call.return_type
          return unless ivar && wrappers.empty? && instance.is_a?(AST::Types::Name::Instance) && classes.include?(RelativeNames.of(instance.name))
          return if by_self && !built_here?(constr, owner, receiver: call.receiver_type.is_a?(AST::Types::Self) ? nil : singleton)
          return unless MemoSlots.written_only_by?(constr, singleton, ivar, owner, call.method_name) && MemoFallbacks.falsy?(constr, fallbacks)

          state = ObjectStates.settled(constr, (allocated ? Allocated.state(constr, instance) : fresh_state(constr, instance)) || instance)
          call.with_return_type(state) if state.is_a?(AST::Types::ObjectState)
        end

        # `[class, ivar, object]` for a call on another class object to a memo
        # of it, `Holder.rules`, as the env knows that class (`ClassStates`),
        # where the memo is followed.
        def on_class(constr, node)
          receiver = node.children[0]
          return unless node.type == :send && receiver&.type == :const && constr.typing.has_type?(receiver)

          singleton = constr.typing.type_of(node: receiver)
          return unless singleton.is_a?(AST::Types::Name::Singleton) && singleton != constr.self_type

          ivar, = ObjectStates.resolved_body(constr, singleton, node.children[1])&.last&.memo
          state = ivar && ObjectStates.state_in(constr.context.type_env.class_states[singleton.name]&.[](ivar)) or return
          [singleton, ivar, state] if tracked(constr, singleton, node.children[1], state.back_type, singleton)
        end

        # The env with the memo `on_class` found left holding `left`, or
        # unknown where that is no one state.
        def left_on_class(constr, found, left)
          singleton, ivar, = found
          states = constr.context.type_env.class_states
          ivars = left ? states.fetch(singleton.name).merge(ivar => left) : states.fetch(singleton.name).except(ivar)
          constr.update_type_env { |env| env.update(class_states: states.merge(singleton.name => ivars)) }
        end

        # A method of the class whose every value is one of its tracked memos
        # (`Body#hands_back`) answers the object as its own check left it.
        def handed_back?(constr, call)
          singleton = constr.self_type
          state = ObjectStates.state_in(call.return_type)
          return false unless state && call.is_a?(TypeInference::MethodCall::Typed) && singleton.is_a?(AST::Types::Name::Singleton)

          names = ObjectStates.resolved_body(constr, singleton, call.method_name)&.last&.hands_back or return false
          names.all? { |name| tracked(constr, singleton, name, state.back_type, nil) }
        end

        # Whether `new` called on `self` in a method `owner` defines builds an
        # `owner`: where the check is for that one class, the class body's or
        # a call's on it (`Specializations.exact_self`), or `receiver`, the
        # class a call names. Elsewhere `self` may be any subclass.
        def built_here?(constr, owner, receiver: nil)
          exact = receiver || Specializations.exact_self(constr)
          exact.is_a?(AST::Types::Name::Singleton) && exact.name == owner
        end

        # `Klass.new` hands back an object nothing else holds.
        def fresh?(constr, instance)
          chain = ObjectStates.initialize_chain(constr, instance) or return false
          KeptSelf.fresh_chain?(constr, instance, chain, "()")
        end

        # A use a method returns (`Use#forwarded_by`) is made wherever that
        # method is called, where only a read is followed (`handed_back?`).
        # A call of one of `stores` is followed wherever it is made, as a
        # hash memo's store is (`may_store?`).
        def confined?(constr, singleton, instance, name, forwarders = Set[], stores: Set[])
          Specializations::Receivers.uses_on(constr, name, singleton).all? do |use|
            forwarder = use.forwarded_by
            next forwarder == name || forwarders.include?(forwarder) || confined?(constr, singleton, instance, forwarder, forwarders | [name], stores: stores) if forwarder
            next false if use.kind == :escape
            next constr.constructor_bindings.replayed_everywhere?(use.called) if use.kind == :yielded
            next true if forwarders.empty? && stores.include?(use.called)

            effect = ObjectStates::MethodEffects.of(constr, instance, use.called) or next false
            effect.reads_only || (use.kind == :statement && forwarders.empty?)
          end
        end

        # Whether each use only reads the array, and a block handed its
        # elements only reads them. One handed to a method is made by its body.
        def reading_uses?(constr, uses)
          uses.all? do |use|
            next reading_uses?(constr, use.handed) if use.handed

            use.kind != :escape && collection_read?(constr, use.called) && reads_elements?(constr, use.element_calls)
          end
        end

        def reads_elements?(constr, calls)
          calls.none? { |name| element_read_replaced?(constr, name) }
        end

        # What a use of an array this vouches for may call on it.
        def collection_read?(constr, method_name)
          return true if CollectionReaders::WHOLE.include?(method_name)

          keys = IterationIntrinsics::ENTRIES.filter_map { |key, entry| key if key.end_with?("##{method_name}") && !entry.writes_elements }
          !keys.empty? && keys.none? { |key| constr.literal_method_registry.blocked?(key) }
        end

        # Whether a method a block hands an element to may be one the project
        # wrote: a core one it replaced, or one of its own of that name.
        def element_read_replaced?(constr, method_name)
          registry = constr.literal_method_registry
          registry.name_blocked?(method_name) || constr.constructor_bindings.defines_any?([method_name]) ||
            ElementReads.keys_for(method_name).any? { |key| registry.blocked?(key) }
        end

        # Nothing the project holds can change the array `instance` keeps in
        # `ivar`, nor one of its elements: only an `initialize` sets it, to `[]`,
        # its own methods only push onto it, rebuild it with `+=` or hand it out
        # through a reader, and
        # every use of it and of those readers only reads it — a block handed
        # its elements included (`CollectionReaders::ITERATIONS`).
        def collection_confined?(constr, instance, ivar)
          registry = constr.constructor_bindings
          readers = [] #: Array[Symbol]
          definition = constr.checker.factory.definition_builder.build_instance(instance.name)
          definition.ancestors.ancestors.each do |ancestor|
            registry.method_bodies(ancestor.name.to_s).each do |name, bodies|
              bodies.each do |body|
                return false unless body
                next readers << name if body.returns == ivar
                return false if body.handed.include?(ivar) || (body.writes - body.empties - body.rebuilds).include?(ivar)
              end
            end
          end

          reading_uses?(constr, [ivar, *readers].flat_map { |name| Specializations::Receivers.uses_on(constr, name, instance) })
        rescue RBS::BaseError
          false
        end
      end
    end
  end
end
