module Steep
  # Per-argument-tuple return types (felixefelip/rbs_infer#345, stage S4).
  #
  # A declaration holds for every caller, so `(?flag_name: bool) -> String`
  # cannot say that the callers passing `true` get `"name_delete"`. That fact
  # lives in a sidecar, keyed by the method and by the argument types the call
  # site supplies:
  #
  #     ---
  #     version: 1
  #     methods:
  #       Example69::Foo#call:
  #         "(flag_name: true)": '"name_delete"'
  #         "(flag_name: false)": '"delete"'
  #
  # `Specializations::Runner` writes it, `TypeConstruction` reads it back at the
  # send and replaces the call's return type.
  module Specializations
    DEFAULT_SIDECAR_PATH = "sig/generated/.steep_specializations.yml".freeze
    SCHEMA_VERSION = 1
    NAME_ERROR_OUTCOMES = %i[resolves raises].freeze

    class << self
      def load(base_dir, path: DEFAULT_SIDECAR_PATH)
        bodies = HarvestedMethods.bodies(base_dir)
        absolute = base_dir + path
        return Store.empty(bodies: bodies) unless absolute.file?

        raw = YAML.safe_load(absolute.read, aliases: true)
        Store.from_hash(raw, source: absolute.to_s, base_dir: base_dir, bodies: bodies)
      rescue Psych::Exception, LoadError => exn
        Steep.logger.warn { "[specializations] failed to parse #{absolute}: #{exn.message}" }
        Store.empty
      end

      # nil where `self` may be any subclass: in a class method checked under
      # its declaration rather than for one call site.
      # The class a call is specialized for: the one its receiver is
      # (`Arguments.receiver_self`), where the body may observe which one that
      # is, or, for a class object, reaches an ivar of it, which is that
      # class's own (`ClassStates.reach`).
      #
      # An instance method is keyed only where it runs a body the receiver's
      # class inherits, which every class an instance of it may be runs alike:
      # its own body already has that class as `self`.
      def keyed_self(constr, call)
        receiver = Arguments.receiver_self(call, exact_self(constr), constr.typing) or return nil
        reach = ObjectStates::ClassStates.reach(constr, call)
        return receiver if receiver.is_a?(AST::Types::Name::Singleton) && (reach.observes_self || !reach.ivars.empty?)

        return receiver if receiver.is_a?(AST::Types::Literal) && reach.observes_self

        receiver if reach.observes_self && (inherited_alike?(constr, receiver, reach.methods) || built_as?(constr, call.receiver_type, receiver))
      end

      # Whether a constructor fixed the receiver as `receiver` where a subclass
      # could otherwise be `self` in its body (`Overrides#exact`).
      def built_as?(constr, receiver_type, receiver)
        ObjectStates.state_in(receiver_type) && overrides(constr).overridden?(receiver.name)
      end

      # `methods` starts with the one called, as `ClassStates.reach` lists them.
      def inherited_alike?(constr, receiver, methods)
        owners = ->(type) { methods.map { |name| ObjectStates.resolved_body(constr, type, name)&.first } }
        expected = owners.(receiver)
        return false if expected.first.nil? || expected.first == receiver.name

        overrides(constr).subclasses(receiver.name).all? do |name|
          owners.(AST::Types::Name::Instance.new(name: name, args: [])) == expected
        end
      end

      # `call` with the return type recorded for the argument tuple this call site
      # supplies (felixefelip/rbs_infer#345, stage S4), or `call` unchanged.
      #
      # A call that takes a block is keyed by what the block returns
      # (`returned_arguments`), and left alone where that is not known. So is
      # a `recv.name = value`, which evaluates to `value` whatever the
      # setter's body returns.
      def specialized_call(constr, node, call, block:)
        store = constr.specializations
        return call if call.method_name.match?(/\w=\z/)

        runs = overrides(constr).runs(call, node: node, exact_self: exact_self(constr), self_type: constr.self_type) or return call
        return overridden_call(constr, node, call, runs, block) if runs.size > 1
        return call if store.empty?

        key = runs.keys.first
        arguments = returned_arguments(constr, node, call, block) or return call
        type = recorded_return(constr, key, arguments) or return call
        # Used, a union with `untyped` is `untyped`: it says less than the declaration.
        return call if AST::Types::Union.used_as_untyped?(type)

        return call.with_return_type(constructed(constructed_contents(constr, node, type, arguments), call.return_type)) if ObjectStates.initialize_call?(call)

        if answers_self?(type) && (receiver = receiver_left(constr, call, key, arguments))
          type = type.subst(Interface::Substitution.build([], [], self_type: receiver))
        end

        call.with_return_type(instantiated(constr, call, key, type))
      end

      # An answer spelled in the type parameters of the class the body is
      # defined in, read as the receiver instantiates them.
      def instantiated(constr, call, key, type)
        factory = constr.checker.factory
        params = owner_type_params(factory, key)
        return type unless params.intersect?(type.free_variables.to_a)

        receiver = ObjectStates.state_in(call.receiver_type)&.back_type || call.receiver_type
        type.subst(Interface::Substitution.build(params, owner_args(factory, receiver, method_key_parts(key).first, params.size)))
      end

      # The type parameters of the class an instance method `key` is defined in.
      def owner_type_params(factory, key)
        owner, _, singleton = method_key_parts(key)
        singleton ? [] : type_params_of(factory, owner)
      end

      def type_params_of(factory, name)
        entry = factory.env.module_class_entry(name)
        entry.respond_to?(:type_params) ? entry.type_params.map(&:name) : []
      end

      # The arguments `receiver` gives `owner`'s type parameters, through the
      # ancestor it inherits `owner` as; `untyped` for a receiver that names
      # none.
      def owner_args(factory, receiver, owner, size)
        untyped = Array.new(size) { AST::Builtin.any_type }
        return untyped unless receiver.is_a?(AST::Types::Name::Instance)

        ancestor = factory.definition_builder.ancestor_builder.instance_ancestors(receiver.name).ancestors.find { |entry| entry.name == owner }
        return untyped unless ancestor.is_a?(RBS::Definition::Ancestor::Instance) && ancestor.args.size == size

        own = type_params_of(factory, receiver.name)
        return untyped unless receiver.args.empty? || receiver.args.size == own.size

        bound = Interface::Substitution.build(own, receiver.args.empty? ? Array.new(own.size) { AST::Builtin.any_type } : receiver.args)
        ancestor.args.map { |arg| factory.type(arg).subst(bound) }
      rescue RBS::BaseError
        untyped
      end

      # A constructor's recorded answer, without what its hashes hold where
      # that cannot be kept (`ObjectStates.contents_kept?`).
      def constructed_contents(constr, node, type, arguments)
        instance = ObjectStates.state_in(type)&.back_type
        chain = instance.is_a?(AST::Types::Name::Instance) && ObjectStates.initialize_chain(constr, instance)
        chain && ObjectStates.contents_kept?(constr, node, instance, chain, arguments.key) ? type : ObjectStates.without_contents(type)
      end

      # A tuple with contents is checked on demand where no generation has
      # yet (`Store#exit_ivars`), which answers its return as well as its exit.
      def recorded_return(constr, key, arguments)
        ObjectStates.recorded_exit(constr, key, arguments) if arguments.stateful? || arguments.hands_records?
        constr.specializations.call_return_type(key, arguments, factory: constr.checker.factory)
      end

      # A body whose answer holds its receiver, which the store records under
      # the receiver's state and its caller reads as the receiver it called.
      def answers_self?(type)
        type.free_variables.include?(AST::Types::Self.instance)
      end

      # The receiver as the body left it: its class with the ivars the body's
      # exit records. Nil where the call's receiver has no state: a `self` the
      # record holds then came from the arguments, as the caller's self.
      def receiver_left(constr, call, key, arguments)
        state = ObjectStates.state_in(call.receiver_type) or return nil
        exit = ObjectStates.recorded_exit(constr, key, arguments)&.ivars or return nil
        kept = exit.select { |ivar, value| !value.is_a?(AST::Types::Tuple) || ObjectStates::ClassMemos.collection_confined?(constr, state.back_type, ivar) }
        kept.empty? ? state.back_type : AST::Types::ObjectState.new(back_type: state.back_type, ivars: kept)
      end

      # What a `Klass.new` recorded under the class whose `initialize` it runs
      # answers for the class it builds: a subclass inherits the body, and
      # its own methods may change what the body left
      # (`ObjectStates::Constructed.kept`). Arguments that met several
      # recorded calls answer the class alone.
      def constructed(type, built)
        return type unless built.is_a?(AST::Types::Name::Instance)

        state = ObjectStates.state_in(type) or return built
        AST::Types::ObjectState.new(back_type: built, ivars: state.ivars)
      end

      # What a call that may run several bodies returns: what any of them
      # returns for the arguments, the receiver's own as the call resolved it.
      # A body without a record for them returns what its class declares, and
      # one that returns only what the receiver's own does adds nothing.
      def overridden_call(constr, node, call, runs, block)
        return call if ObjectStates.initialize_call?(call)

        store = constr.specializations
        arguments = returned_arguments(constr, node, call, block) unless store.empty?
        runs = answered_first(constr, runs, arguments)
        own, *others = runs.map.with_index do |(key, receiver), index|
          recorded = arguments && recorded_return(constr, key, arguments)
          recorded = nil if recorded && answers_self?(recorded)
          recorded || (index.zero? ? call.return_type : declared_return(constr, receiver, call.method_name)) or return call
        end
        others.reject! { |type| constr.check_relation(sub_type: type, super_type: own).success? }

        call.with_return_type(AST::Types::Union.build(types: [own, *others]))
      end

      # Of a method a block defines and the body it overrides
      # (`Overrides#before_defined`), the method once the run has an answer
      # for it, and the overridden body until then.
      def answered_first(constr, runs, arguments)
        return runs unless runs.size == 2 && overrides(constr).before_defined(runs.keys.first) == runs.keys

        own, inherited = runs.to_a
        [arguments && recorded_return(constr, own[0], arguments) ? own : inherited].to_h
      end

      def declared_return(constr, receiver, method_name)
        method = constr.calculate_interface(receiver, method_name, private: true) or return nil
        returns = method.method_types.map { |method_type| method_type.type_params.empty? ? method_type.type.return_type : (return nil) }
        AST::Types::Union.build(types: returns)
      end

      # The key of the body `call` runs, or nil where it may run another
      # (`Overrides`).
      def body_key(constr, call, node)
        overrides(constr).body_key(call, node: node, exact_self: exact_self(constr), self_type: constr.self_type)
      end

      # The key of the body whose exit `call` leaves under `arguments`: the
      # body it runs, or, of a method a block defines and the body it
      # overrides, the one `answered_first` picks for its return.
      def exit_key(constr, call, node, arguments)
        runs = overrides(constr).runs(call, node: node, exact_self: exact_self(constr), self_type: constr.self_type) or return nil
        runs = answered_first(constr, runs, arguments)
        runs.keys.first if runs.size == 1
      end

      def overrides(constr)
        Overrides.new(checker: constr.checker, registry: constr.constructor_bindings, harvested: constr.specializations.method(:harvested?))
      end

      # The arguments `call`, being typed at `node`, is specialized under.
      def call_site_arguments(constr, node, call)
        Arguments.at_call(
          node, constr.typing, call,
          self_ivars: ObjectStates.call_ivars(constr, call), class_states: ObjectStates::ClassStates.of_call(constr, call),
          keyed_self: keyed_self(constr, call), exact_self: exact_self(constr), block_self: exact_self(constr) || constr.self_type
        )
      end

      # The arguments what `call` returns is recorded under: a block it writes
      # by the value it returns (`Arguments#yielded`), unless the block is
      # closed, which its source keys.
      def returned_arguments(constr, node, call, block)
        arguments = call_site_arguments(constr, node, call)
        block && !arguments&.closed_block? ? arguments&.yielded : arguments
      end

      # A type read off one check, with the variables that check made up for a
      # call's type arguments as `untyped`. Such a variable is never solved
      # outside the call that made it, and a tuple or answer that kept one would
      # name a fresh variable each time the call is checked again.
      def unsolved_as_untyped(type)
        fresh = type.free_variables.select { |var| var.is_a?(Symbol) && AST::Types::Var.fresh_name?(var) }
        return type if fresh.empty?

        type.subst(Interface::Substitution.build(fresh, Array.new(fresh.size, AST::Builtin.any_type)))
      end

      # What a block written at a call returns, as its body was typed; nil
      # for a block passed with `&`, and for a value that names the caller's
      # type variables or `self`, which the callee's frame cannot spell.
      def block_return(typing, block)
        return nil unless Accumulators::LAMBDA_BODIES.include?(block.type)

        body = block.children[2] or return AST::Builtin.nil_type
        type = typing.type_of(node: body) if typing.has_type?(body)
        type if type&.free_variables&.empty?
      end

      def exact_self(constr)
        type = constr.self_type
        return nil unless type.is_a?(AST::Types::Name::Singleton) || type.is_a?(AST::Types::Name::Instance) || type.is_a?(AST::Types::Literal)

        method_context = constr.context.method_context
        return type.is_a?(AST::Types::Name::Singleton) ? type : nil unless method_context
        def_node = method_context.node or return nil
        type if constr.specialization_arguments(def_node)&.self_type == type
      end

      # `type` written the way a signature can say it.
      #
      # An entry is recorded as `type.to_s` and read back through
      # `RBS::Parser.parse_type`, so a type RBS cannot spell does not survive
      # the sidecar — and does not fail loudly either: `method(::Foo#bar)`
      # parses as the ALIAS `method`, and `Set{"a"}` as a bare `Set`. The
      # boundary is here, where a type becomes the text of a record.
      def rbs_writable(type)
        return rbs_writable(type.back_type) if type.is_a?(AST::Types::NotInRBS)
        return rbs_writable(type.plain) if type.is_a?(AST::Types::ClosedProc)

        type.map_type { |child| rbs_writable(child) }
      end

      # `rbs_writable`, but an object whose ivars are known kept as one, alone
      # or in a tuple or a record: the sidecar spells all three (`sidecar_value`).
      def sidecar_writable(type)
        case type
        when AST::Types::ObjectState, AST::Types::Tuple, AST::Types::Record then type.map_type { |child| sidecar_writable(child) }
        when AST::Types::ClosedProc then AST::Types::ClosedProc.of(rbs_writable(type.plain), type.source, type.captures)
        when AST::Types::AnonymousClass then type
        else rbs_writable(type)
        end
      end

      # How the sidecar writes a return: as RBS, or, for an object whose ivars
      # are known, which RBS cannot spell, as its class and the value of each,
      # for a tuple holding one, as the list of its elements, and for a proc
      # made from a closed block, as the proc and the block's source, which
      # says all it does.
      def sidecar_value(type)
        case type
        when AST::Types::ClosedProc
          captures = type.captures.to_h { |name, value| [name.to_s, sidecar_value(value)] }
          { "proc" => type.plain.to_s, "block" => ObjectStates::Yields.source(type.source), **(captures.empty? ? {} : { "captures" => captures }) }
        when AST::Types::AnonymousClass then { "anonymous_class" => type.name.to_s }
        when AST::Types::ObjectState
          { "class" => type.back_type.to_s, "ivars" => type.ivars.to_h { |name, value| [name.to_s, sidecar_value(value)] }, **(type.contents ? { "contents" => sidecar_value(type.contents) } : {}) }
        when AST::Types::Tuple
          values = type.types.map { |element| sidecar_value(element) }
          values.all?(String) ? type.to_s : values
        when AST::Types::Record
          values = type.elements.to_h { |key, element| ["#{"?" if type.optional?(key)}#{AST::Types::Record.key_text(key)}", sidecar_value(element)] }
          values.each_value.all?(String) && !type.class_keys? ? type.to_s : { "record" => values }
        else type.to_s
        end
      end

      # How the sidecar writes the class states a load or a file's top level
      # leaves: each class's ivars, as `sidecar_exit` writes its `classes`.
      def sidecar_classes(states)
        states.to_h { |name, ivars| [name.to_s, ivars.to_h { |ivar, value| [ivar.to_s, sidecar_value(sidecar_writable(value))] }] }
      end

      # How the sidecar writes what a body left its receiver holding
      # (`ObjectStates::Exit`).
      def sidecar_exit(exit)
        ivars = ->(values) { values.to_h { |name, value| [name.to_s, sidecar_value(sidecar_writable(value))] } }
        written = { "ivars" => ivars.(exit.ivars) }
        written["classes"] = exit.classes.to_h { |name, values| [name.to_s, ivars.(values)] } unless exit.classes.empty?
        written["params"] = ivars.(exit.params) unless exit.params.empty?
        written["keeps_self"] = true if exit.keeps_self
        written["name_error"] = exit.name_error.to_s if exit.name_error
        written
      end

      # `type` with every literal replaced by the class it instantiates. The
      # widening operator of the fixpoint: a value that keeps changing is a value
      # the program does not fix, and its class is what it does fix.
      def widen_literals(type)
        return type.back_type if type.is_a?(AST::Types::Literal)

        type.map_type { |child| widen_literals(child) }
      end

      # Whether `type` only adds to what `previous` knew: a state that learned
      # an ivar, a state over the plain instance it was, a union that lost
      # members or whose members did, a tuple or a generic instance whose
      # elements did.
      def refines?(type, previous)
        return true if type == previous || previous.is_a?(AST::Types::Any)
        if type.is_a?(AST::Types::Union) || previous.is_a?(AST::Types::Union)
          return union_members(type).all? { |member| union_members(previous).any? { |other| refines?(member, other) } }
        end
        if type.is_a?(AST::Types::Tuple)
          return type.types.size == previous.types.size && type.types.zip(previous.types).all? { |member, other| refines?(member, other) } if previous.is_a?(AST::Types::Tuple)

          array = AST::Builtin::Array.instance_type?(previous)
          return array && type.types.all? { |member| refines?(member, array.args.fetch(0)) }
        end
        if type.is_a?(AST::Types::Name::Instance) && previous.is_a?(AST::Types::Name::Instance) && type.name == previous.name && type.args.size == previous.args.size && !type.args.empty?
          return type.args.zip(previous.args).all? { |member, other| refines?(member, other) }
        end
        return type.back_type == previous if type.is_a?(AST::Types::Literal)
        return false unless type.is_a?(AST::Types::ObjectState)
        return type.back_type == previous unless previous.is_a?(AST::Types::ObjectState)

        type.back_type == previous.back_type &&
          previous.ivars.all? { |ivar, value| type.ivars.key?(ivar) && refines?(type.ivars.fetch(ivar), value) }
      end

      def union_members(type)
        type.is_a?(AST::Types::Union) ? type.types : [type]
      end

      # `"Base.__store"` as `[::Base, :__store, true]`: the owner, the method,
      # and whether it is the class object's.
      def method_key_parts(key)
        owner, separator, name = key.rpartition(/[.#]/)
        [RBS::TypeName.parse("::#{owner}"), name.to_sym, separator == "."]
      end

      # `"Foo#bar"` / `"Foo.bar"` for a resolved call, matching how a `def` in the
      # source keys itself. nil when the call resolves to more than one
      # declaration — the argument tuple then names no single body to specialize.
      def method_key(method_decls)
        return nil unless method_decls.size == 1

        method_decls.first.method_name.to_s.delete_prefix("::")
      end

      # What a parameter holds in a body checked under `arguments`. The block
      # parameter holds what the call passed: nothing, or a block.
      def param_type(param, arguments)
        return param.var_type unless arguments && param.is_a?(TypeInference::MethodParams::BlockParameter)
        return AST::Builtin.nil_type unless arguments.block || arguments.block_return
        return param.var_type unless param.type

        proc = AST::Types::Proc.new(type: param.type, block: nil, self_type: param.self_type)
        arguments.closed_block? ? AST::Types::ClosedProc.of(proc, arguments.block, arguments.captures) : proc
      end
    end

    # The argument types of one call, in the spelling both sides key on.
    class Arguments
      attr_reader :positionals, :keywords

      # What a keyword rest parameter collects at this call: the keywords no
      # other parameter names, as the record they build — `{  }` where the
      # call passes none, since the body then holds exactly that. nil where
      # the method takes no keyword rest.
      attr_reader :keyword_rest

      # Every keyword this call passes, as the record they build: what a
      # keyword rest collects, once the keywords the body names are taken out
      # (`MethodParams.build`).
      def passed_keywords
        elements = keywords.merge(keyword_rest&.elements || {})
        AST::Types::Record.new(elements: elements, required_keys: elements.keys.to_set)
      end

      # The argument types of `node`, or nil when the call has a shape no tuple
      # describes: a splat, a block pass that may or may not be a block, a
      # non-symbol keyword.
      #
      # A call fixing no literal is still described. Specializing its RETURN
      # would only record the declaration back, so `Collector.call_sites` drops
      # it — but a body that writes code is decided by its defaults and its
      # control flow as much as by its arguments, and `slot()` with a literal
      # default is as determined as `slot(:ro)`.
      # `receiver_ivars`: what the receiver's contents are known to be
      # (`receiver_ivars`), read off the call where it is recorded already and
      # off the checker where it is being typed.
      def self.from_send(node, typing, call:, receiver_ivars:, receiver_contents:, class_states:, self_type:, exact_self:, block_self:)
        block, node = node, typing.explicit_super_of(node: node.children[0]) || node.children[0] if Accumulators::LAMBDA_BODIES.include?(node.type)
        _receiver, name, *args = node.type == :super ? [nil, nil, *node.children] : node.children
        # `send(:name, …)` resolved to `name`: the literal names the method,
        # and the arguments are the rest (`TypeConstruction::SendDispatch`).
        args = args.drop(1) if TypeConstruction::SEND_SPELLINGS.key?(name) && call.respond_to?(:method_name) && call.method_name != name

        if args.last&.type == :block_pass
          passed = passed_block(args.pop, typing)
          return nil if passed.nil?

          closed = closed_proc(passed, typing) if passed
          block = closed ? closed.source : passed if passed
        end

        keywords = args.last&.type == :kwargs ? keyword_types(args.pop, typing, exact_self) : {}
        return nil unless keywords

        positionals = [] #: Array[AST::Types::t]
        args.each do |arg|
          next positionals.concat(splatted(arg.children[0], typing, exact_self) || (return nil)) if arg.type == :splat
          return nil unless typing.has_type?(arg)

          positionals << (written_array(arg, typing) || argument_type(arg, typing, exact_self))
        end

        positionals = positionals.map { |type| Specializations.unsolved_as_untyped(type) }
        keywords = keywords.transform_values { |type| Specializations.unsolved_as_untyped(type) }
        new(
          positionals: positionals, **split_keyword_rest(call, keywords), self_ivars: receiver_ivars, self_contents: receiver_contents, class_states: class_states,
          self_type: self_type, block: block, block_return: block && Specializations.block_return(typing, block),
          captures: closed&.captures || (block ? ObjectStates::Yields.captures(block, typing, block_self) : {}),
          narrows_classes: narrows_classes?(call, positionals, keywords)
        )
      end

      # `*value` as the arguments it spreads into, where its type says how
      # many: a tuple its elements, `nil` none, and a value with no `to_a` itself.
      def self.splatted(node, typing, exact_self)
        return nil unless typing.has_type?(node)

        case (type = written_array(node, typing) || argument_type(node, typing, exact_self))
        when AST::Types::Tuple then type.types
        when AST::Types::Nil then []
        when AST::Types::Literal then [type] if [String, Symbol, Integer].any? { |klass| type.value.is_a?(klass) }
        end
      end

      # Whether an argument is an instance of a class narrower than the
      # parameter it lands in: a call passing a `Counter` where `Counter |
      # Printer` is declared fixes which visitor the body calls back.
      def self.narrows_classes?(call, positionals, keywords)
        params = call.is_a?(TypeInference::MethodCall::Typed) ? call.actual_method_type.type.params : nil
        return false unless params

        declared = [] #: Array[AST::Types::t]
        params.positional_params&.each do |param|
          break if param.is_a?(Interface::Function::Params::PositionalParams::Rest)

          declared << param.type
        end
        keyword_params = params.keyword_params
        pairs = positionals.zip(declared) + keywords.map { |name, type| [type, keyword_params.requireds[name] || keyword_params.optionals[name]] }
        pairs.any? { |type, param| narrower_class?(type, param) }
      end

      def self.narrower_class?(type, declared)
        type = ObjectStates.state_in(type)&.back_type || type
        return false unless type.is_a?(AST::Types::Name::Instance)

        case declared
        when AST::Types::Union then declared != type
        when AST::Types::Name::Instance then declared.name != type.name
        else false
        end
      end

      # The keywords a call writes, by name, or nil where one is not a plain
      # `name: value` pair.
      def self.keyword_types(kwargs, typing, exact_self)
        kwargs.children.each_with_object({}) do |pair, keywords| #$ Hash[Symbol, AST::Types::t]
          return nil unless pair.type == :pair

          key, value = pair.children
          return nil unless key.type == :sym && typing.has_type?(value)

          keywords[key.children[0]] = argument_type(value, typing, exact_self)
        end
      end

      # The closed block a `&proc` hands on, which keys the call as the block
      # written where the proc was made would.
      def self.closed_proc(block_pass, typing)
        type = typing.type_of(node: block_pass)
        type if type.is_a?(AST::Types::ClosedProc)
      end

      # What a `&value` hands the callee, when the call fixes it: `false` for
      # no block at all, the `block_pass` itself for a block whose body is not
      # known here. nil when `value` may or may not be one.
      def self.passed_block(block_pass, typing)
        return nil unless typing.has_type?(block_pass)

        type = typing.type_of(node: block_pass)
        return false if type.is_a?(AST::Types::Nil)

        block_pass unless type.is_a?(AST::Types::Union) && type.types.any? { |member| member.is_a?(AST::Types::Nil) }
      end

            def self.split_keyword_rest(call, keywords)
        method_type = call.is_a?(TypeInference::MethodCall::Typed) ? call.actual_method_type : nil
        params = method_type&.type&.params&.keyword_params
        return { keywords: keywords } unless params&.rest

        named, rest = keywords.partition { |name, _| params.requireds.key?(name) || params.optionals.key?(name) }.map(&:to_h)
        { keywords: named, keyword_rest: AST::Types::Record.new(elements: rest, required_keys: rest.keys.to_set) }
      end

      # The class a call's receiver is, where it names exactly one, as a class
      # object or as an instance:
      #
      #   class Base
      #     def self.generated_methods = const_set(:GeneratedMethods, Module.new)
      #     def introduce = speak("hello")
      #   end
      #
      #   Widget.generated_methods   # Widget::GeneratedMethods, not Base's
      #   Base.generated_methods     # Base::GeneratedMethods
      #   Dog.new.introduce          # Dog#speak, not Cat's
      #
      # or, for a literal, the value:
      #
      #   class String
      #     def shout = upcase
      #   end
      #
      #   "abc".shout                # "ABC"
      def self.receiver_self(call, exact_self, typing)
        return nil unless call.is_a?(TypeInference::MethodCall::Typed) && call.method_decls.size == 1

        receiver = literal_receiver(call.node, typing) || call.receiver_type
        receiver = exact_self if receiver.is_a?(AST::Types::Self)
        receiver = ObjectStates.state_in(receiver)&.back_type || receiver
        return nil unless receiver.is_a?(AST::Types::Name::Singleton) || receiver.is_a?(AST::Types::Name::Instance) || receiver.is_a?(AST::Types::Literal)

        receiver
      end

      # The value a call's receiver holds, where its node says more than the
      # type the call was resolved on: `name.to_s.shout` is resolved on `String`.
      def self.literal_receiver(node, typing)
        node = node.children[0] if node.type == :block
        receiver = node.children[0] if node.type == :send
        return nil unless receiver

        type = typing.recorded_type_of(node: receiver)
        type.is_a?(AST::Types::Literal) ? type : written_literal(receiver, typing)
      end

      def self.dispatched?(node, typing)
        typing.call_of(node: node).method_name != node.children[1]
      rescue Typing::UnknownNodeError
        false
      end

      # The value an argument written as a literal is, whatever the parameter
      # it lands in is declared: an `untyped` one would otherwise widen it at
      # the call, and the call fixes the value all the same.
      # An array written out of literals as an argument, which is the array the
      # call builds, whatever the parameter's type made the checker read it as.
      # Not inside a record, which keeps its values as their classes
      # (`ObjectStates.state_value?`).
      def self.written_array(arg, typing)
        arg = decided_arm(arg, typing)
        return unless arg.type == :array

        elements = arg.children.map { |element| written_literal(element, typing) }
        AST::Types::Tuple.new(types: elements) if elements.all?
      end

      # The arm a conditional evaluates to where the checker computed its
      # condition (`mappings.empty? ? [] : mappings`), or `node` itself.
      def self.decided_arm(node, typing)
        return node unless node.type == :if && typing.has_type?(node.children[0])

        condition = typing.type_of(node: node.children[0])
        return node unless condition.is_a?(AST::Types::Literal) || condition.is_a?(AST::Types::Nil)

        arm = node.children[condition.is_a?(AST::Types::Literal) && condition.value != false ? 1 : 2]
        arm ? decided_arm(arm, typing) : node
      end

      def self.written_literal(arg, typing)
        case arg.type
        when :str, :sym, :int
          value = arg.children[0]
          AST::Types::Literal.new(value: value) if value.is_a?(::String) || value.is_a?(::Symbol) || value.is_a?(::Integer)
        when :regexp
          LiteralSyntax.regexp(arg, typing)
        end
      end

      # The ivars of the object the call is made on whose contents are known
      # (`AST::Types::ObjectState`): `self`'s where the call is made on it
      # (`Typing#self_ivars_of_call`), a class object's where a class body left
      # them known (`class_states`), the receiver's state's otherwise.
      def self.receiver_ivars(receiver_type, self_ivars, class_states)
        return self_ivars if receiver_type.is_a?(AST::Types::Self)
        return class_states.fetch(receiver_type.name, {}) if receiver_type.is_a?(AST::Types::Name::Singleton)

        state = receiver_type.is_a?(AST::Types::Intersection) ? receiver_type.types.grep(AST::Types::ObjectState).first : receiver_type
        state.is_a?(AST::Types::ObjectState) ? state.ivars : {}
      end

      # A `super` runs on `self`, whatever type its call is resolved on.
      def self.receiver_of(node, call)
        node.type == :super ? AST::Types::Self.instance : call.receiver_type
      end

      def self.recorded_receiver_ivars(node, typing)
        receiver_ivars(receiver_of(node, typing.call_of(node: node)), typing.self_ivars_of_call(node: node), typing.class_states_of_call(node: node))
      rescue Typing::UnknownNodeError
        {}
      end

      # The arguments of `call`, being typed at `node`, keyed under what the
      # checker knows there.
      def self.at_call(node, typing, call, self_ivars:, class_states:, keyed_self:, exact_self:, block_self:)
        from_send(
          node, typing, call: call,
          receiver_ivars: receiver_ivars(receiver_of(node, call), self_ivars, class_states),
          receiver_contents: ObjectStates.state_in(receiver_of(node, call))&.contents,
          class_states: callee_class_states(call, class_states),
          self_type: keyed_self, exact_self: exact_self, block_self: block_self
        )
      end

      # The arguments of the call recorded at `node`, keyed under what the
      # checker knew there.
      def self.recorded(node, typing)
        node = typing.explicit_super_of(node: node) or return nil if node.type == :zsuper
        call = typing.call_of(node: node)
        from_send(
          node, typing, call: call,
          receiver_ivars: recorded_receiver_ivars(node, typing),
          receiver_contents: ObjectStates.state_in(receiver_of(node, call))&.contents,
          class_states: callee_class_states(call, typing.class_states_of_call(node: node)),
          self_type: typing.keyed_self_of_call(node: node), exact_self: typing.exact_self_of_call(node: node),
          block_self: typing.exact_self_of_call(node: node) || typing.self_type_of_call(node: node)
        )
      rescue Typing::UnknownNodeError
        nil
      end

      # The class states a callee is checked under, but its receiver's own:
      # those it starts from as `self_ivars`.
      def self.callee_class_states(call, class_states)
        receiver_type = call.is_a?(TypeInference::MethodCall::Typed) ? call.receiver_type : nil
        receiver_type.is_a?(AST::Types::Name::Singleton) ? class_states.except(receiver_type.name) : class_states
      end

      # The type a call site keys this argument on. A tuple stands for the
      # contents a callee's parameter ARRIVES holding (`Arrived`), so it is only
      # kept where those contents are known: an array written at this very
      # argument, or one the checker vouched for — a local where it was handed
      # on, a call whose value the checker computed rather than read off its
      # declaration (`TypeConstruction#record_built_value`). A tuple that is only
      # a TYPE — a local annotated with one, a method declared to return one —
      # says nothing about what the array holds now, and is widened to the array
      # it describes:
      #
      #   # @type var parts: ["a", "b"]
      #   parts.reverse!
      #   fill(parts)          # ["b", "a"] at runtime
      #
      # `self`, where the call's body is checked for one class (`exact_self`),
      # is that class: the callee would read `self` as its own receiver.
      def self.argument_type(arg, typing, exact_self)
        written = written_literal(arg, typing) || written_record(arg, typing, exact_self) and return written
        type = typing.type_of(node: arg)
        return AST::Types::ObjectState.new(back_type: exact_self, ivars: {}) if arg.type == :self && exact_self.is_a?(AST::Types::Name::Instance)
        if type.instance_of?(AST::Types::Proc) && arg.type == :block
          captures = ObjectStates::Yields.captures(arg, typing, exact_self)
          return AST::Types::ClosedProc.of(type, arg, captures) if ObjectStates::Yields.params_under(arg, captures)
        end

        type = type.subst(Interface::Substitution.build([], self_type: exact_self)) if exact_self
        vouched = typing.vouched_of(node: arg)
        # A local is vouched for IN PLACE of its declared type; a call only while
        # its type is still the one the checker computed.
        return vouched if vouched && (arg.type == :lvar || vouched == type)

        case type
        when AST::Types::Tuple
          return type if arg.type == :array

          AST::Builtin::Array.instance_type(union_or_untyped(type.types))
        when AST::Types::Record
          keys = type.elements.keys.map { |key| AST::Types::Record.key_type(key) }
          AST::Builtin::Hash.instance_type(union_or_untyped(keys), union_or_untyped(type.elements.values))
        else
          type
        end
      end

      def self.union_or_untyped(types)
        types.empty? ? AST::Builtin.any_type : AST::Types::Union.build(types: types)
      end

      # A hash written at the argument, as the record it is: every key it has,
      # and no other. The checker types `{ through: :posts }` as a record only
      # where the parameter asks for one, and `{}` as `Hash[untyped, untyped]`.
      def self.written_record(arg, typing, exact_self)
        return nil unless arg.type == :hash

        elements = {} #: Hash[AST::Types::Record::key, AST::Types::t]
        arg.children.each do |pair|
          return nil unless pair.type == :pair

          key, value = pair.children
          return nil unless %i[sym str int].include?(key.type) && typing.has_type?(value)

          elements[key.children[0]] = argument_type(value, typing, exact_self)
        end

        AST::Types::Record.new(elements: elements, required_keys: elements.keys.to_set)
      end

      def initialize(positionals:, keywords:, self_ivars:, class_states:, self_contents: nil, keyword_rest: nil, positional_defaults: {}, keyword_defaults: {}, self_type: nil, block: nil, block_return: nil, narrows_classes: false, captures: {})
        @positionals = positionals
        @narrows_classes = narrows_classes
        @block = block
        @block_return = block_return
        @captures = captures
        @keywords = keywords
        @keyword_rest = keyword_rest
        @positional_defaults = positional_defaults
        @keyword_defaults = keyword_defaults
        @self_type = self_type
        @self_ivars = self_ivars
        @self_contents = self_contents
        @class_states = class_states
      end

      # The `self` the body runs with at this call site, or nil for the one its
      # definition gives it.
      #
      # A macro inherited by a subclass runs there with `self` being the
      # subclass, and what it reflects on is then the subclass too:
      #
      #   class Peel;      def self.macro(m) = Writer.generate(self, m); end
      #   class Rind < Peel; macro :nick; end    # `self` is Rind, not Peel
      #
      # Only the call site says so, so it is part of what keys the call — and
      # unlike `defaults`, it is part of `==`: two call sites passing the same
      # arguments from two classes run the body twice.
      #
      # It is part of `key` too, so a return recorded under it is read back only
      # by a call on that class (`receiver_self`).
      attr_reader :self_type

      # The ivars of the receiver whose contents the caller knew
      # (`receiver_ivars`). The body is checked starting from them, and they
      # are part of `key`, so only a caller that knows the same contents reads
      # back what was recorded under them.
      attr_reader :self_ivars

      # What the receiver, a hash, holds under each key, where the caller knew
      # (`ObjectState#contents`): part of `key` alike.
      attr_reader :self_contents

      # The states of class objects the caller knew and the body may read
      # (`ObjectStates::ClassStates`): part of `key` for the same reason.
      attr_reader :class_states

      # The block written at the call: part of `key`, since what the body
      # leaves depends on it, and what a `yield` checks in place
      # (`ObjectStates::Yields`).
      attr_reader :block

      # What the block written at the call returns there. Where the body only
      # reads the block's value (`yield`), it keys the call in place of the
      # block, as a value two calls can share (`yielded`).
      attr_reader :block_return

      # What each outer local the block reads held at the call
      # (`ObjectStates::Yields.captures`): part of what names it.
      attr_reader :captures

      # Whether a `self` is handed on as the body wrote it: the self of a body
      # checked under its declaration, which each frame reaching the call
      # decides (`resolve_self`).
      def hands_self?
        [*@positionals, *@keywords.values, *@keyword_rest].any? { |type| type.free_variables.include?(AST::Types::Self.instance) }
      end

      # The one every class shares is the one a declaration can hold. One that
      # hands a `self` on is not keyed by its receiver: checked for that class,
      # the callee would read the caller's `self` as its own.
      def tuples
        keyed = self_type && !hands_self?
        [(self if keyed), without_self].compact.flat_map { |arguments| [arguments, (arguments.yielded unless closed_block?)] }.compact.select(&:literal?)
      end

      def yielded = (with(block: nil) if block && block_return)

      # A yielded tuple recorded for a body that cannot read what its block
      # returns (`BlockReads`), under which any block's call reads the answer.
      def any_block = (with(block_return: AST::Builtin.any_type) if block.nil? && block_return && !block_return.is_a?(AST::Types::Any))

      def without_self
        with_self(nil)
      end

      # One `Arguments` per choice a union of literals leaves open: a call
      # passing `(:posts | :categories)` passes one of `(:posts)`, `(:categories)`.
      def alternatives
        choices = [*positionals, *keywords.values].map { |type| LiteralIntrinsics.literal_union?(type) ? type.types : [type] }
        choices.empty? ? [self] : choices.first.product(*choices.drop(1)).map { |values| with_values(values) }
      end

      def with_values(values)
        with(positionals: values.take(positionals.size), keywords: keywords.keys.zip(values.drop(positionals.size)).to_h)
      end

      def with_self(self_type) = with(self_type: self_type)

      def with_self_ivars(self_ivars) = with(self_ivars: self_ivars)

      def with(**changes)
        Arguments.new(
          positionals: @positionals, keywords: @keywords, keyword_rest: @keyword_rest,
          positional_defaults: @positional_defaults, keyword_defaults: @keyword_defaults,
          self_type: @self_type, self_ivars: @self_ivars, self_contents: @self_contents, class_states: @class_states,
          block: @block, block_return: @block_return, narrows_classes: @narrows_classes, captures: @captures,
          **changes
        )
      end

      # The same arguments with every `self` among them read as `self_type`.
      #
      # A `self` argument is typed `self`, a variable the CALLEE would bind to
      # its own receiver: `Writer.generate(self, name)` handed on as written
      # makes `owner` the `Writer` that `generate` is defined on. What was
      # handed is the caller's self, so it is resolved in the caller's frame.
      def resolve_self(self_type)
        substitution = Interface::Substitution.build([], self_type: self_type)

        with(
          positionals: @positionals.map { |type| type.subst(substitution) },
          keywords: @keywords.transform_values { |type| type.subst(substitution) },
          keyword_rest: @keyword_rest&.subst(substitution)
        )
      end

      # The same call, with the parameters it leaves out fixed to the values the
      # definition gives them. A call that omits an optional does not leave that
      # parameter open — it runs the body with the default, which is exactly the
      # kind of fact a per-call-site check exists to use.
      #
      # `defaults` stays out of `key`, `==` and `hash`: they are a property of
      # the DEFINITION, so two calls that spell the same tuple cannot disagree
      # about them, and the send side computes its key from the call alone.
      def with_defaults(positionals: {}, keywords: {}) = with(positional_defaults: positionals, keyword_defaults: keywords)

      def key
        @key ||= begin
          key = arguments_key
          key += "#{SELF_MARKER}#{self_type}" if self_type
          key += block ? "#{BLOCK_MARKER}#{block_key}" : "#{BLOCK_RETURN_MARKER}#{block_return}" if block || block_return
          stateful? ? "#{key}#{STATE_MARKER}#{[*ivars_key(self_ivars), *class_states_key, *("[]: #{self_contents}" if self_contents)].join(", ")}}" : key
        end
      end

      def argument_types
        [*positionals, *keywords.values, keyword_rest, (self_type if self_type.is_a?(AST::Types::Literal))].compact
      end

      def arguments_key
        parts = positionals.map(&:to_s)
        parts.concat(keywords.keys.sort.map { |name| "#{name}: #{keywords[name]}" })
        parts << "**#{keyword_rest}" if keyword_rest
        "(#{parts.join(", ")})"
      end

      def ivars_key(ivars)
        ivars.sort_by(&:first).map { |name, type| "#{name}: #{type}" }
      end

      def class_states_key
        class_states.sort_by { |name, _| name.to_s }.map { |name, ivars| "#{name}{#{ivars_key(ivars).join(", ")}}" }
      end

      # Where a key goes on to name the receiver's contents. The check that
      # reads it back computes the same contents where it types the call.
      STATE_MARKER = " with {"

      SELF_MARKER = " on "

      BLOCK_MARKER = " &"

      BLOCK_RETURN_MARKER = " &-> "

      # A block keyed by where it is written, which the next run may move.
      POSITIONED_BLOCK = /#{BLOCK_MARKER}[^\s{]+:\d+(?=\s|\z)/

      def self.persistable_key?(key)
        !key.match?(POSITIONED_BLOCK)
      end

      # A closed block (`ObjectStates::Yields.closed_params`) computes the same
      # wherever it runs, so its source says all it does, and a digest of it
      # names it.
      def block_key
        return "{#{ObjectStates::Yields.digest(block, captures)}}" if closed_block?

        expression = block.loc.expression
        "#{expression.source_buffer.name}:#{expression.begin_pos}"
      end

      def closed_block?
        !!block && !ObjectStates::Yields.params_under(block, captures).nil?
      end

      def stateful?
        !self_ivars.empty? || !class_states.empty? || !self_contents.nil?
      end

      # Whether the call hands the body a record, whose exit says what the
      # caller's local holds after it (`HashMutation.param_exits`).
      def hands_records?
        [*positionals, *keywords.values].any?(AST::Types::Record)
      end

      def literal?
        stateful? || !self_type.nil? || fixes_a_value?
      end

      def fixes_a_value?
        @narrows_classes || self_type.is_a?(AST::Types::Literal) || (block_return && !block_return.is_a?(AST::Types::Any)) || closed_block? || !keyword_rest.nil? || positionals.any? { |type| literal_type?(type) } || keywords.each_value.any? { |type| literal_type?(type) }
      end

      def empty?
        positionals.empty? && keywords.empty?
      end

      # `method_type` with each parameter this call fixed replaced by the type it
      # was passed. Parameters the call leaves to their default keep the declared
      # type; a positional past a rest parameter is left alone, because the index
      # no longer names one parameter.
      def substitute(method_type)
        function = method_type.type
        return method_type unless function.is_a?(Interface::Function)

        params = function.params.update(
          positional_params: substitute_positionals(function.params.positional_params),
          keyword_params: substitute_keywords(function.params.keyword_params)
        )

        method_type.with(type: function.with(params: params), block: substitute_block(method_type.block))
      end

      # The block the body yields to returns what the call's block returned.
      def substitute_block(block)
        return block unless block && block_return && !self.block

        Interface::Block.new(type: block.type.with(return_type: block_return), optional: false, self_type: block.self_type)
      end

      # What parameter `name` of `def_node` arrives holding at this call, as a
      # tuple, or nil where that is not a collection this call fixes.
      def arrived(def_node, name)
        args = def_node.type == :defs ? def_node.children[2] : def_node.children[1]
        return nil unless args.is_a?(::Parser::AST::Node)

        params = args.children
        index = params.index { |param| %i[arg optarg restarg kwarg kwoptarg].include?(param.type) && param.children[0] == name } or return nil

        type =
          case params[index].type
          when :restarg then rest_tuple(def_node)
          when :kwarg, :kwoptarg then keywords.fetch(name) { keyword_default(name) }
          when :optarg then optional_arrived(params, index)
          else required_arrived(params, index)
          end
        type if type.is_a?(AST::Types::Tuple)
      end

      # The arguments that land in `def_node`'s positional rest parameter, as a
      # tuple — or nil where it has none, or this call does not reach it.
      #
      # The parameter's TYPE can only say what each element is. The call also
      # says how many there are and in which order, and it BUILDS the array, so
      # what the body is handed is exactly those:
      #
      #   def delegate(*methods, to:)          # Array[Symbol] by type
      #   delegate :email, :name, to: :user    # [:email, :name] at this call
      #
      # Read off the definition rather than the method type, which has no place
      # for a positional AFTER the rest. Ruby fills the required ones on both
      # sides first, then the optionals in order, and the rest takes what is
      # left between them.
      def rest_tuple(def_node)
        args = def_node.type == :defs ? def_node.children[2] : def_node.children[1]
        return nil unless args.is_a?(::Parser::AST::Node)

        params = args.children
        rest_index = params.index { |param| param.type == :restarg } or return nil
        positional = %i[arg optarg mlhs]

        leading = params[0...rest_index].count { |param| param.type == :arg || param.type == :mlhs }
        optional = params[0...rest_index].count { |param| param.type == :optarg }
        trailing = params[(rest_index + 1)..].count { |param| positional.include?(param.type) }

        free = positionals.size - leading - trailing
        return nil if free.negative?

        filled = [optional, free].min
        AST::Types::Tuple.new(types: positionals[leading + filled, free - filled] || [])
      end

      def required_arrived(params, index)
        required = %i[arg mlhs]
        if params[0...index].all? { |param| required.include?(param.type) }
          positionals[index]
        else
          # After an optional or the rest, a required positional takes its
          # argument counted from the END.
          from_end = params[(index + 1)..].count { |param| required.include?(param.type) }
          positionals[positionals.size - 1 - from_end] if positionals.size > from_end
        end
      end

      # An optional positional is filled in order once the required ones are,
      # which is where `substitute_positionals` puts it, unless a required one
      # follows and takes an argument first.
      def optional_arrived(params, index)
        return nil unless params[0...index].all? { |param| %i[arg optarg mlhs].include?(param.type) }
        return nil if params[(index + 1)..].any? { |param| param.type == :arg || param.type == :mlhs }

        positionals[index] || positional_default(index)
      end

      def ==(other)
        other.is_a?(Arguments) && other.positionals == positionals && other.keywords == keywords && other.keyword_rest == keyword_rest &&
          other.self_type == self_type && other.self_ivars == self_ivars && other.self_contents == self_contents && other.class_states == class_states && other.block_identity == block_identity &&
          other.block_return == block_return
      end

      alias eql? ==

      def hash
        @hash ||= positionals.hash ^ keywords.hash ^ keyword_rest.hash ^ self_type.hash ^ self_ivars.hash ^ self_contents.hash ^ class_states.hash ^ block_identity.hash ^ block_return.hash
      end

      # Two closed blocks written alike are the same block.
      def block_identity
        @block_identity ||= closed_block? ? block_key : block.object_id
      end

      private

      # A tuple, a record or an object whose ivars are known fixes an argument
      # as surely as a literal does — it is only ever one whose contents are
      # known (`argument_type`).
      def literal_type?(type)
        [AST::Types::Literal, AST::Types::Tuple, AST::Types::Record, AST::Types::ObjectState, AST::Types::ClosedProc].any? { |klass| type.is_a?(klass) }
      end

      # A positional index names one parameter only up to the first rest
      # parameter. What lands in the REST is everything left, and a call site
      # fixes those as surely as it fixes a required one:
      #
      #   def delegate(*methods, to:)   # methods: Array[Symbol]
      #   delegate :email, to: :user    # methods: Array[:email]
      #
      # The element type is the union of what is left, which is what the array
      # holds — sound for any number of them, and a literal for the one-argument
      # case that a macro's interpolation can then fold. A rest param left at its
      # declaration says `Symbol`, and `"def #{name}"` over that is `::String`.
      def substitute_positionals(params)
        return params unless params

        index = 0
        params.map do |param|
          case param
          when Interface::Function::Params::PositionalParams::Required,
               Interface::Function::Params::PositionalParams::Optional
            type = positionals[index] || positional_default(index)
            index += 1
            type ? param.map_type { type } : param
          when Interface::Function::Params::PositionalParams::Rest
            rest = positionals[index..] || []
            index = positionals.size
            rest.empty? ? param : param.map_type { union_of(rest) }
          else
            index = positionals.size
            param
          end
        end
      end

      def union_of(types)
        types.size == 1 ? types.fetch(0) : AST::Types::Union.build(types: types)
      end

      def substitute_keywords(params)
        return params if keywords.empty? && @keyword_defaults.empty?

        params.update(
          requireds: substitute_keyword_hash(params.requireds),
          optionals: substitute_keyword_hash(params.optionals)
        )
      end

      def substitute_keyword_hash(hash)
        hash.each_key.with_object({}) do |name, result|
          result[name] = keywords.fetch(name) { keyword_default(name) || hash[name] }
        end
      end

      def positional_default(index) = arrived_default(@positional_defaults[index])

      def keyword_default(name) = arrived_default(@keyword_defaults[name])

      def arrived_default(default)
        return default unless default.is_a?(Collector::ParameterRead)
        return keywords.fetch(default.keyword) { keyword_default(default.keyword) } if default.keyword

        positionals[default.index] || positional_default(default.index)
      end
    end

    class Store
      attr_reader :methods, :source, :active

      def self.empty(bodies: {})
        new(methods: {}, source: nil, receivers: {}, bodies: bodies)
      end

      # `base_dir`: what the sites under `receivers` are relative to.
      # `bodies`: the methods each block was found to be the body of, by site
      # (`HarvestedMethods.bodies`).
      def self.from_hash(raw, source:, base_dir:, bodies:)
        version = raw && raw["version"]
        if version && version != SCHEMA_VERSION
          Steep.logger.warn { "[specializations] unsupported sidecar version #{version} (expected #{SCHEMA_VERSION}); ignoring #{source}" }
          return empty
        end

        methods = {} #: Hash[String, Hash[String, String]]
        ((raw && raw["methods"]) || {}).each do |method_key, entries|
          next unless entries.is_a?(Hash)

          methods[method_key] = entries.select { |key, type| key.is_a?(String) && (type.is_a?(String) || type.is_a?(Hash) || type.is_a?(Array)) }
        end

        declarations = ((raw && raw["declarations"]) || {}).select { |key, type| key.is_a?(String) && type.is_a?(String) }
        selves = ((raw && raw["selves"]) || {}).select { |key, types| key.is_a?(String) && types.is_a?(Array) && types.all?(String) }
        receivers = ((raw && raw["receivers"]) || {}).filter_map do |site, types|
          [File.expand_path(site, base_dir.to_s), types] if site.is_a?(String) && types.is_a?(Array) && types.all?(String)
        end.to_h
        exits = ((raw && raw["exits"]) || {}).select { |key, entries| key.is_a?(String) && entries.is_a?(Hash) }
        persisted = ((raw || {}).slice("loaded", "entering")).select { |_, states| states.is_a?(Hash) }

        new(methods: methods, source: source, declarations: declarations, selves: selves, receivers: receivers, exits: exits, bodies: bodies, persisted: persisted)
      end

      # `typed`: returns a run computed, as types, read ahead of `methods`.
      # `exits`: the ivars a body left its receiver holding, under a key that
      # names what it held on entry (`Arguments#stateful?`).
      # `demand`: checks the body for an exit not recorded yet, there and then.
      # `class_exits`: the hash memos each class body left holding
      # (`Typing#class_exits`).
      # `declarations`: what each method answers across all its calls
      # (`CallSiteUnions`), as RBS.
      # `selves`: the `self`s each method's calls run it on, where that is not
      # its own class (`CallSiteUnions::Reader#selves`), as RBS.
      # `receivers`: the types the receiver of each call naming a reader was
      # given (`Receivers`), as RBS, by site.
      # `bodies`: the methods each block was found to be the body of, by site.
      # `entering`: the class states each file's top level starts with, by path.
      # `loaded`: the class states the program's load leaves, which a method
      # starts with where no call it is checked for says otherwise.
      # `reads`: where to record each question a check asks and the answer it
      # got (`Reads`).
      # `persisted`: `loaded` and `entering` as a sidecar writes them, parsed
      # once a check gives the store a factory (`resolve_persisted`).
      # `kept`: what `keep` computed, shared by every copy of this store. Only
      # valid while `receivers` and the constructor bindings stay as they are.
      # `keepers`: how `keep` computed each value, to compute it again once
      # `kept` is cleared.
      # `statements`: the statements checks under this store typed, kept for
      # the next check that types one the same way (`Statements`).
      def initialize(methods:, source:, active: {}, typed: {}, exits: {}, demand: nil, demanded: {}, class_exits: {}, declarations: {}, selves: {}, receivers:, bodies:, entering: {}, loaded: {}, persisted: {}, reads: nil, kept: {}, keepers: {}, statements: nil)
        @methods = methods
        @statements = statements
        @persisted = persisted
        @selves = selves
        @kept = kept
        @keepers = keepers
        @entering = entering
        @loaded = loaded
        @receivers = receivers
        @bodies = bodies
        @declarations = declarations
        @memo = {}.compare_by_identity
        @source = source
        @active = active
        @typed = typed
        @exits = exits
        @demand = demand
        @demanded = demanded
        @class_exits = class_exits
        @reads = reads
      end

      def empty?
        read(:empty?) { @methods.empty? && @active.empty? && @typed.empty? && @exits.empty? && @declarations.empty? && @selves.empty? }
      end

      # `in_checked_body`: whether the call is made in a body this check is
      # specializing, rather than elsewhere in its file.
      def exit_ivars(method_key, arguments, in_checked_body:, factory:)
        read(:exit_ivars, method_key, arguments, in_checked_body: in_checked_body, factory: factory) do
          exit = @exits.dig(method_key, arguments.key) || arguments.any_block&.then { |any| @exits.dig(method_key, any.key) }
          exit = parse_exit(method_key, exit, factory: factory) if exit.is_a?(Hash)
          exit || @demand&.call(self, method_key, arguments, in_checked_body)
        end
      end

      # Whether the body `method_key` was checked under `argument_key` kept
      # `self` (`ObjectStates::KeptSelf`).
      def keeps_self?(method_key, argument_key)
        read(:keeps_self?, method_key, argument_key) do
          exit = @exits.dig(method_key, argument_key)
          (exit.is_a?(Hash) ? exit["keeps_self"] : exit&.keeps_self) == true
        end
      end

      def receiver_type(site, factory:)
        read(:receiver_type, site, factory: factory) do
          keep([:receiver_type, site], tracked: false) do
            types = @receivers[site]&.map { |raw| parse(site, raw, factory: factory) or break nil }
            types && AST::Types::Union.build(types: types)
          end
        end
      end

      def body_methods(site)
        read(:body_methods, site) { @bodies[site] }
      end

      def harvested?(key)
        read(:harvested?, key) { (@harvested_keys ||= @bodies.each_value.flat_map(&:itself).to_set).include?(key) }
      end

      def class_exit(name, ivar)
        read(:class_exit, name, ivar) { @class_exits.dig(name, ivar) }
      end

      # What a file's top level starts with. A check is read for the classes
      # it observed of it (`entered_classes`), not for all of them.
      def entering_class_states(path) = @entering.fetch(path, {})

      attr_reader :loaded

      # The states a sidecar recorded for the program's load and for each
      # file's top level, read as types. A store the run builds holds them
      # already; one read from a sidecar, from the first check that uses it.
      def resolve_persisted(factory)
        return if @persisted.empty?

        @loaded = persisted_classes(@persisted["loaded"], factory) if @loaded.empty?
        @entering = (@persisted["entering"] || {}).to_h { |path, classes| [Pathname(path), persisted_classes(classes, factory)] } if @entering.empty?
        @persisted = {}
      end

      def loaded_classes(names)
        read(:loaded_classes, names) { FileStates.among(@loaded, names) }
      end

      def entered_classes(path, names)
        read(:entered_classes, path, names) { FileStates.among(entering_class_states(path), names) }
      end

      # The recorded return type for `method_key` called with `argument_key`, as a
      # Steep type, or nil when nothing was recorded or the entry no longer parses.
      #
      # A union of literals passed in an argument is one of its members at run
      # time, so the call returns what one of those returned.
      def call_return_type(method_key, arguments, factory:)
        read(:call_return_type, method_key, arguments, factory: factory) do
          types = arguments.alternatives.map do |alternative|
            return_type(method_key, alternative.key, factory: factory) ||
              (alternative.self_type && return_type(method_key, alternative.without_self.key, factory: factory)) ||
              ((any = alternative.any_block) && return_type(method_key, any.key, factory: factory)) ||
              (break nil)
          end

          types && AST::Types::Union.build(types: types)
        end
      end

      def return_type(method_key, argument_key, factory:)
        read(:return_type, method_key, argument_key, factory: factory) do
          @typed.dig(method_key, argument_key) ||
            parse(method_key, @methods.dig(method_key, argument_key), factory: factory) || @demanded[[method_key, argument_key]]&.last
        end
      end

      def declaration_type(method_key, factory:)
        read(:declaration_type, method_key, factory: factory) { parse(method_key, @declarations[method_key], factory: factory) }
      end

      def selves(method_key, factory:)
        read(:selves, method_key, factory: factory) do
          types = @selves.fetch(method_key, []).map { |raw| parse(method_key, raw, factory: factory) }
          types unless types.empty? || types.include?(nil)
        end
      end

      # `yield`, computed once per `object` for as long as this store is the
      # one being checked under.
      def memoize(object)
        return @memo[object] if @memo.key?(object)

        @memo[object] = yield
      end

      # `yield`, computed once per `key` across every copy of this store: for
      # what reads nothing but the receivers and the constructor bindings. A
      # check that asks records the answer, so it stays valid across a move of
      # the receivers that leaves that answer as it was; `tracked: false` for
      # an asker that records what it read itself.
      def keep(key, tracked: true, &block)
        @keepers[key] ||= [block, @reads]
        tracked ? kept(key) : kept_value(key)
      end

      def kept(key) = read(:kept, key) { kept_value(key) }

      def forget_kept = @kept.clear

      def parse(method_key, raw, factory:)
        return nil unless raw
        return parse_state(method_key, raw, factory: factory) if raw.is_a?(Hash)
        return AST::Types::Tuple.new(types: raw.map { |element| parse(method_key, element, factory: factory) || (return nil) }) if raw.is_a?(Array)

        type = RBS::Parser.parse_type(raw, variables: Specializations.owner_type_params(factory, method_key))
        factory.type(type.map_type_name { |name, _, _| name.absolute! })
      rescue RBS::ParsingError, RBS::BaseError => exn
        Steep.logger.warn { "[specializations] unparsable type #{raw.inspect} for #{method_key}: #{exn.message}" }
        nil
      end

      def persisted_classes(raw, factory)
        (raw || {}).filter_map do |name, ivars|
          type_name = RBS::TypeName.parse(name)
          key = "#{RelativeNames.of(type_name)}.__state__"
          parsed = ivars.to_h { |ivar, value| [ivar.to_sym, parse(key, value, factory: factory) || (break nil)] } if ivars.is_a?(Hash)
          [type_name, parsed] if parsed
        end.to_h
      end

      def parse_exit(method_key, raw, factory:)
        values = ->(written) { (written || {}).to_h { |name, value| [name.to_sym, parse(method_key, value, factory: factory) || (return nil)] } }
        classes = (raw["classes"] || {}).to_h { |name, written| [RBS::TypeName.parse(name), values.(written) || (return nil)] }
        ivars = values.(raw["ivars"]) or return nil
        params = values.(raw["params"]) or return nil
        ObjectStates::Exit.new(
          ivars: ivars, classes: classes, params: params.transform_keys { |slot| slot.match?(/\A\d+\z/) ? slot.to_s.to_i : slot },
          keeps_self: raw["keeps_self"] == true || nil, name_error: NAME_ERROR_OUTCOMES.find { |outcome| outcome.to_s == raw["name_error"] }
        )
      end

      def parse_state(method_key, raw, factory:)
        return parse_closed_proc(method_key, raw, factory: factory) if raw.key?("proc")
        return parse_record(method_key, raw["record"], factory: factory) if raw.key?("record")
        return AST::Types::AnonymousClass.new(name: RBS::TypeName.parse(raw["anonymous_class"]).absolute!) if raw.key?("anonymous_class")

        back_type = parse(method_key, raw["class"], factory: factory)
        ivars = (raw["ivars"] || {}).to_h { |name, value| [name.to_sym, parse(method_key, value, factory: factory)] }
        return nil unless back_type.is_a?(AST::Types::Name::Instance) && ivars.each_value.all?

        contents = parse(method_key, raw["contents"], factory: factory) if raw["contents"]
        AST::Types::ObjectState.new(back_type: back_type, ivars: ivars, contents: contents.is_a?(AST::Types::Record) ? contents : nil)
      end

      def parse_record(method_key, raw, factory:)
        return nil unless raw.is_a?(Hash)

        elements = {} #: Hash[AST::Types::Record::key, AST::Types::t]
        required = Set[] #: Set[AST::Types::Record::key]
        raw.each do |written, value|
          literal = RBS::Parser.parse_type(written.delete_prefix("?"))
          key = literal.is_a?(RBS::Types::ClassSingleton) ? literal.name.absolute! : (literal.literal if literal.is_a?(RBS::Types::Literal))
          return nil if key.nil?

          elements[key] = parse(method_key, value, factory: factory) || (return nil)
          required << key unless written.start_with?("?")
        end
        AST::Types::Record.new(elements: elements, required_keys: required)
      rescue RBS::ParsingError
        nil
      end

      def parse_closed_proc(method_key, raw, factory:)
        proc = parse(method_key, raw["proc"], factory: factory)
        captures = (raw["captures"] || {}).to_h { |name, value| [name.to_sym, parse(method_key, value, factory: factory) || (return nil)] }
        block = ObjectStates::Yields.parsed_block(raw["block"].to_s, captures)
        AST::Types::ClosedProc.of(proc, block, captures) if proc.instance_of?(AST::Types::Proc) && block
      end

      # The argument types a specialization pass is currently checking one BODY
      # under — nil during an ordinary type check, where every body is checked
      # once under its declaration.
      #
      # Keyed by the `def` node (its file and its offset), not by the method's
      # name. A name has to be derived from the self type at the point the body
      # is checked, and the two part company exactly where this matters: a
      # concern's `ClassMethods` is written as an instance method and reached as
      # a singleton one, so a `@type instance:` annotation names the host and not
      # the module the body is written in. The node is what the pass asked about.
      def active_arguments(node_key)
        @active[node_key] || defining(node_key)&.last
      end

      # The method a block substituted at `node_key` is checked as, where the
      # run found it defining one (`HarvestedMethods`).
      def defined_method(node_key)
        defining(node_key)&.first&.last
      end

      attr_reader :reads, :statements

      # The bodies substituted in `path` whose definition starts within `range`.
      def active_within(path, range)
        @active.select { |(file, position), _| file == path && range.cover?(position) }
      end

      def with_active(active) = with(active: active, reads: @reads)

      def with_reads(reads) = with(active: @active, reads: reads)

      # Records `reads` as asked of this store, for a check kept elsewhere.
      def asked(reads) = @reads&.merge(reads)

      # Asks `question` again, for `Reads#same?`.
      def answer(question) = public_send(question.name, *question.arguments, **question.options)

      private

      def with(active:, reads:)
        Store.new(
          methods: @methods, source: @source, active: active, typed: @typed, exits: @exits, demand: @demand, demanded: @demanded,
          class_exits: @class_exits, declarations: @declarations, selves: @selves, receivers: @receivers, bodies: @bodies, entering: @entering, loaded: @loaded, persisted: @persisted, reads: reads,
          kept: @kept, keepers: @keepers, statements: @statements
        )
      end

      def defining(node_key)
        @active.find { |key, _| key.size == 3 && key.take(2) == node_key }
      end

      def kept_value(key)
        @kept.fetch(key) do
          keeper, reads = @keepers[key]
          keeper && (@kept[key] = reads ? reads.unrecorded(&keeper) : keeper.call)
        end
      end

      def read(name, *arguments, **options)
        answer = yield
        @reads&.record(Question.new(name, arguments, options), answer)
        answer
      end
    end
  end
end
