module Steep
  module Specializations
    # What typing a statement of a file's top level or of a class body came
    # to, kept across the checks of its file. A check that substitutes some
    # bodies (`Source::OnlyDefs`) still types every such statement, since they
    # are what call those bodies; most come out as they did in the check before.
    # One is handed back where it is entered as it was then, with the same
    # bodies under it substituted, and the store answers what it asked as it
    # did then (`Reads`).
    class Statements
      Entry = Struct.new(:context, :active, :reads, :typing, :type, :exit, keyword_init: true)

      CONTEXT_FIELDS = %i[method_context block_context break_context module_context self_type type_env call_context variable_context].freeze

      # `sources`: the files checked, whole, by path.
      def initialize(sources)
        @sources = sources
        @statements = {} #: Hash[Pathname, Set[Parser::AST::Node]]
        @entries = {}.compare_by_identity #: Hash[Parser::AST::Node, Array[Entry]]
        @typing = Set[].compare_by_identity #: Set[Parser::AST::Node]
      end

      # Whether `node` is a statement of the top level of `source`'s file or of
      # one of its class bodies, holding no method definition: one that a
      # check leaving definitions out of the file (`Source::OnlyDefs`) types
      # as the same node.
      def memoizes?(source, node) = !@typing.include?(node) && statements_of(source.path).include?(node)

      # The pair `yield` types `node` to under `constr`, or the one a check
      # before typed it to.
      def typed(constr, node)
        store = constr.specializations
        active = store.active_within(constr.source.path.to_s, node.loc.expression.to_range)
        entries = (@entries[node] ||= [])
        if (kept = entries.find { |entry| entry.active == active && SameContext.same?(entry.context, constr.context) && entry.reads.same?(store.with_reads(nil)) })
          store.asked(kept.reads)
          kept.typing.copy_to(constr.typing)
          return TypeConstruction::Pair.new(type: kept.type, constr: constr.with(context: exit_context(kept, constr.context)))
        end

        reads = Reads.new(into: store.reads)
        typing = constr.typing.new_child
        @typing << node
        pair = begin
          yield constr.with_new_typing(typing, specializations: store.with_reads(reads))
        ensure
          @typing.delete(node)
        end
        typing.save!
        entries << Entry.new(context: constr.context, active: active, reads: reads, typing: typing, type: pair.type, exit: pair.constr.context)
        TypeConstruction::Pair.new(type: pair.type, constr: constr.with(context: pair.constr.context))
      end

      private

      def statements_of(path)
        @statements[path] ||= Set[].compare_by_identity.merge(statements(@sources[path]&.node))
      end

      def statements(node, found = [])
        case node&.type
        when nil then nil
        when :class then statements(node.children[2], found)
        when :module, :sclass then statements(node.children[1], found)
        when :begin, :kwbegin then node.children.each { |child| statements(child, found) }
        else found << node unless defines?(node)
        end
        found
      end

      def defines?(node)
        node.is_a?(Parser::AST::Node) && (node.type == :def || node.type == :defs || node.children.any? { |child| defines?(child) })
      end

      # The context `kept` left, with each part the statement did not change
      # taken from `context` rather than from the check that typed it.
      def exit_context(kept, context)
        context.with(
          **CONTEXT_FIELDS.to_h do |field|
            left = kept.exit.public_send(field)
            [field, left.equal?(kept.context.public_send(field)) ? context.public_send(field) : left]
          end
        )
      end

      # Whether two contexts a statement is entered with type it the same.
      # Contexts compare by identity elsewhere, and every check builds its own.
      module SameContext
        module_function

        def same?(one, other)
          return true if one.equal?(other)

          [one.method_context, other.method_context, one.block_context, other.block_context, one.break_context, other.break_context].all?(&:nil?) &&
            one.self_type == other.self_type &&
            one.call_context == other.call_context &&
            one.variable_context.table == other.variable_context.table &&
            same_module?(one.module_context, other.module_context) &&
            same_env?(one.type_env, other.type_env)
        end

        def same_module?(one, other)
          return one.equal?(other) unless one && other

          one.instance_type == other.instance_type &&
            one.module_type == other.module_type &&
            one.implement_name == other.implement_name &&
            one.class_name == other.class_name &&
            one.nesting == other.nesting &&
            one.instance_definition.equal?(other.instance_definition) &&
            one.module_definition.equal?(other.module_definition) &&
            one.defined_instance_methods == other.defined_instance_methods &&
            one.defined_module_methods == other.defined_module_methods
        end

        def same_env?(one, other)
          one.constant_env.context == other.constant_env.context &&
            one.constant_env.resolver.equal?(other.constant_env.resolver) &&
            one.local_variable_types == other.local_variable_types &&
            one.instance_variable_types == other.instance_variable_types &&
            one.declared_instance_variable_types == other.declared_instance_variable_types &&
            one.global_types == other.global_types &&
            one.constant_types == other.constant_types &&
            one.pure_method_calls == other.pure_method_calls &&
            one.refined_self_type == other.refined_self_type &&
            one.conditional_method_returns == other.conditional_method_returns &&
            one.conditional_const_returns == other.conditional_const_returns &&
            one.unconditional_method_returns == other.unconditional_method_returns &&
            one.unconditional_const_returns == other.unconditional_const_returns &&
            one.class_states == other.class_states
        end
      end
    end
  end
end
