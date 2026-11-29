module Steep
  module ObjectStates
    # A hash's own method that stores under its key what it holds nothing
    # under yet, the keyed form of `@ivar ||= value`:
    #
    #   class Fallbacks < Hash
    #     def [](locale) = super || store(locale, compute(locale))
    #   end
    #
    # The call answers what it stores, whether the key was filled or not.
    module KeyedMemo
      HASH = RBS::TypeName.parse("::Hash")

      DEFAULT_WRITERS = %i[default= default_proc=].freeze

      class << self
        # The memo's read of its own entries adds nothing to its value, so
        # it answers `nil` and the call answers what the memo stores.
        def answered(constr, call, node)
          call.with_return_type(AST::Builtin.nil_type) if read_type(constr, node, call)
        end

        def read_type(constr, node, call = nil)
          method_name = constr.method_context&.name
          instance = constr.self_type
          return unless method_name && instance.is_a?(AST::Types::Name::Instance) && hash_read?(constr, node, call)

          _, body = ObjectStates.resolved_body(constr, instance, method_name)
          read, = body&.keyed_memo
          AST::Builtin.nil_type if read && same_node?(read, node) && kept?(constr, instance, method_name)
        end

        # `store` answers the value it stores.
        def stored(constr, call, arguments)
          return unless call.is_a?(TypeInference::MethodCall::Typed) && arguments.size == 2 && constr.typing.has_type?(arguments[1])
          return unless hash_method?(call, :store)

          value = constr.typing.type_of(node: arguments[1])
          call.with_return_type(value) if constr.check_relation(sub_type: value, super_type: call.return_type).success?
        end

        # A call of the memo reads its object.
        def effect(constr, instance, body)
          Effect.new(bindings: {}, writes: Set[], reads_only: true, reader: nil) if read?(constr, instance, body)
        end

        def kept?(constr, instance, method_name)
          _, body = ObjectStates.resolved_body(constr, instance, method_name)
          !!body&.keyed_memo && read?(constr, instance, body) && without_default?(constr, instance) && built_by_memos?(constr, instance)
        end

        private

        # What may be called on `self` without changing the hash's entries.
        def readers
          @readers ||= (CollectionReaders::METHODS + HashElements::KEY_QUERIES - %i[[]= store] + %i[raise fail]).to_set.freeze
        end

        def hash_read?(constr, node, call)
          case node.type
          when :super, :zsuper
            context = constr.method_context or return false
            context.name == :[] && !!context.super_method&.defs&.all? { |defn| defn.implemented_in == HASH }
          when :send
            hash_method?(call, :[])
          else
            false
          end
        end

        def hash_method?(call, name)
          call.is_a?(TypeInference::MethodCall::Typed) && call.method_decls.map { |decl| decl.method_name.to_s }.uniq == ["::Hash##{name}"]
        end

        # The registry parses the file apart from the check, so the same node
        # is a different object there.
        def same_node?(read, node)
          read.type == node.type && read.loc.expression.to_range == node.loc.expression.to_range
        end

        def read?(constr, instance, body)
          _, value = body.keyed_memo
          body.writes.empty? && entries_left?(constr, instance, body.self_sends - [:store], Set[]) && settled?(constr, instance, value)
        end

        # No method of `names`, or one they call on `self`, writes the entries.
        def entries_left?(constr, instance, names, visiting)
          names.all? do |name|
            next true if visiting.include?(name)

            _, callee = ObjectStates.resolved_body(constr, instance, name)
            next readers.include?(name) || LiteralIntrinsics.answers_from_arguments?(constr, instance, name) unless callee

            entries_left?(constr, instance, callee.self_sends, visiting | [name])
          end
        end

        # A missing key reads `nil`: nothing hands `Hash#initialize` a default
        # or sets one, and no method below `Hash` answers in its place.
        def without_default?(constr, instance)
          ancestor_bodies(constr, instance, below: HASH).all? do |name, bodies|
            name != :default && bodies.all? { |body| body && !(name == :initialize && body.super_args) && !body.self_sends.intersect?(DEFAULT_WRITERS) }
          end
        rescue RBS::BaseError
          false
        end

        def ancestor_bodies(constr, instance, below: nil)
          ancestors = constr.checker.factory.definition_builder.build_instance(instance.name).ancestors.ancestors
          ancestors = ancestors.take_while { |ancestor| ancestor.name != below } if below
          ancestors.flat_map do |ancestor|
            constr.constructor_bindings.method_bodies(ancestor.name.to_s).to_a
          end
        end

        # Every `Klass.new` is the one of a memo the project follows.
        def built_by_memos?(constr, instance)
          calls = %i[new allocate].flat_map { |name| constr.constructor_bindings.calls_of(name) }.select { |call| builds?(constr, call, instance) && !Specializations::UnreachedMethods.inside_unreached?(constr, call) }
          !calls.empty? && calls.all? do |call|
            next false if call.kind == :escape || call.called != :new || call.at.nil? || !call.singleton || call.owner.to_s.empty?

            owner = AST::Types::Name::Singleton.new(name: RBS::TypeName.parse("::#{call.owner}"))
            _, _, wrappers = ClassMemos.tracked(constr, owner, call.enclosing, instance, nil)
            !!wrappers&.empty?
          end
        end

        # Whether a call of `new` may build an object of `instance`'s class:
        # one of a class that descends from it, made on it or, bare, in it.
        # A receiver typed `untyped` is taken as none of them, as
        # `Specializations::Receivers.reaches?` takes it.
        def builds?(constr, call, instance)
          return true if call.kind == :escape

          classes =
            if call.at
              type = constr.specializations.receiver_type(call.at, factory: constr.checker.factory) or return true
              return false if AST::Types::Union.used_as_untyped?(type)

              (type.is_a?(AST::Types::Union) ? type.types : [type]).map { |member| member.is_a?(AST::Types::Name::Singleton) ? member.name : (return true) }
            else
              return true if call.owner.to_s.empty?

              [RBS::TypeName.parse("::#{call.owner}")]
            end
          classes.any? { |name| descends?(constr, name, instance.name) }
        end

        def descends?(constr, name, ancestor)
          constr.checker.factory.definition_builder.build_instance(name).ancestors.ancestors.any? { |each| each.name == ancestor }
        rescue RBS::BaseError
          true
        end

        # What `value` reads stays as it was once the object is built.
        def settled?(constr, instance, value)
          ivars = Set[] #: Set[Symbol]
          return false unless reads_settled?(constr, instance, value, ivars, Set[])

          building = building_methods(constr, instance)
          ivars.all? { |ivar| written_while_built?(constr, instance, ivar, building) }
        end

        public :settled?

        def reads_settled?(constr, instance, node, ivars, visiting)
          return true unless node.is_a?(::Parser::AST::Node)
          return false if TypeInference::OutsideReads::OUTSIDE.include?(node.type) || %i[const cvar].include?(node.type)
          if node.type == :send && node.children[0].is_a?(::Parser::AST::Node) && TypeInference::OutsideReads.own_class?(node.children[0])
            return own_class_settled?(constr, instance, node.children[1], visiting) && node.children.drop(2).all? { |argument| reads_settled?(constr, instance, argument, ivars, visiting) }
          end
          return false if TypeInference::OutsideReads.own_class?(node)

          ivars << node.children[0] if node.type == :ivar
          if node.type == :send && (node.children[0].nil? || node.children[0].type == :self)
            return false unless method_settled?(constr, instance, node.children[1], ivars, visiting)
          end
          node.children.all? { |child| reads_settled?(constr, instance, child, ivars, visiting) }
        end

        def method_settled?(constr, instance, method_name, ivars, visiting)
          return true if visiting.include?([instance, method_name])

          return built_settled?(constr, instance, visiting) if method_name == :new && instance.is_a?(AST::Types::Name::Singleton)

          _, body = ObjectStates.resolved_body(constr, instance, method_name)
          return LiteralIntrinsics.answers_from_arguments?(constr, instance, method_name) if body.nil?
          return false if body.outside_state || body.super_args || !outside_settled?(constr, body)

          visiting |= [[instance, method_name]]
          ivars.merge(body.ivars || [])
          ivars << body.returns if body.returns
          body.const_sends.all? { |names, name| class_method_settled?(constr, names, name, visiting) } &&
            body.own_class_sends.all? { |name| own_class_settled?(constr, instance, name, visiting) } &&
            (body.self_sends - [:class]).all? { |name| method_settled?(constr, instance, name, ivars, visiting) }
        end

        # A constant naming a class or module names it for good, and a class
        # variable stays as it is where no method that may assign it is called.
        def outside_settled?(constr, body)
          body.const_reads.all? { |names| module_named(constr, names) } &&
            constr.constructor_bindings.cvar_writes_of(body.cvars).all? { |_, writer, memo| memo || writer.nil? || constr.constructor_bindings.uses_of(writer).empty? }
        end

        def class_method_settled?(constr, names, method_name, visiting)
          singleton = module_named(constr, names) or return false
          singleton_settled?(constr, singleton, method_name, visiting)
        end

        # A `new` answers an object of its own, holding what its `initialize`
        # chain sets from the arguments.
        def built_settled?(constr, singleton, visiting)
          instance = AST::Types::Name::Instance.new(name: singleton.name, args: [])
          chain = ObjectStates.initialize_chain(constr, instance) or return false
          chain.all? do |_, body|
            body && !body.outside_state && outside_settled?(constr, body) &&
              body.self_sends.all? { |name| method_settled?(constr, instance, name, Set[], visiting) }
          end
        end

        def singleton_settled?(constr, singleton, method_name, visiting)
          class_ivars = Set[] #: Set[Symbol]
          method_settled?(constr, singleton, method_name, class_ivars, visiting) && class_ivars.empty?
        end

        # `self.class.m(…)` runs the `m` of whichever class the object is, so
        # no class below `instance` may define its own.
        def own_class_settled?(constr, instance, method_name, visiting)
          return false unless instance.is_a?(AST::Types::Name::Instance)

          below = constr.constructor_bindings.owners_of(method_name).any? do |owner, singleton|
            name = RBS::TypeName.parse("::#{owner}")
            singleton && name != instance.name && descends?(constr, name, instance.name)
          end
          !below && singleton_settled?(constr, AST::Types::Name::Singleton.new(name: instance.name), method_name, visiting)
        end

        # The class object the first of `names` that names a constant resolves
        # to, nil where that one is a value or none does.
        def module_named(constr, names)
          env = constr.checker.factory.env
          names.each do |name|
            type_name = RBS::TypeName.parse("::#{name}")
            next unless env.constant_name?(type_name)

            module_name = env.normalize_module_name?(type_name) if env.module_name?(type_name)
            return module_name && AST::Types::Name::Singleton.new(name: module_name)
          end
          nil
        end

        # `initialize`, and each method only ever called on `self` while one
        # of these runs.
        def building_methods(constr, instance)
          building = Set[:initialize]
          names = constr.constructor_bindings.keyed_memo_names - %i[new allocate]
          loop do
            grown = names.select do |name|
              !building.include?(name) &&
                Specializations::Receivers.calls_on(constr, name, instance).all? do |call|
                  constr.constructor_bindings.literal_receiver?(call, related: Specializations::RunsWhileBuilt.related_to(constr, call.owner)) ||
                    (call.kind != :escape && call.at.nil? && call.singleton == false && building.include?(call.enclosing))
                end
            end
            return building if grown.empty?

            building.merge(grown)
          end
        end

        def written_while_built?(constr, instance, ivar, building)
          ancestor_bodies(constr, instance).all? do |name, bodies|
            building.include?(name) || bodies.all? { |body| body && !body.writes.include?(ivar) && reads_only?(constr, instance, ivar, body, name) }
          end
        rescue RBS::BaseError
          false
        end

        # Values no call changes. Unlike `ObjectStates.fixed?`, a type that
        # says nothing about which value it is, which a state would not hold.
        UNCHANGEABLE = %w[::Symbol ::Integer ::Float ::NilClass ::TrueClass ::FalseClass].freeze

        def unchangeable?(type)
          return type.types.all? { |member| unchangeable?(member) } if type.is_a?(AST::Types::Union)

          ObjectStates.fixed?(type) || (type.is_a?(AST::Types::Name::Instance) && UNCHANGEABLE.include?(type.name.to_s))
        end

        def reads_only?(constr, instance, ivar, body, name)
          uses = body.ivar_uses[ivar] or return true
          held = Nested.declared_ivar_type(constr, instance, ivar)
          (held && unchangeable?(held)) || Nested.reads_ivar?(constr, instance, ivar, uses, [[instance, name]])
        end
      end
    end
  end
end
