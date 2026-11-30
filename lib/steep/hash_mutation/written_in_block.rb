module Steep
  # A record a block or a loop body writes in an ivar of `self`:
  #
  #   @cache = {}
  #   [:relation, :proxy].each { |key| @cache[key] = :"#{key}_class" }
  #
  # The body may run any number of times, so it enters with the ivar holding
  # the hash it declares, and the record is kept as `unwidened` for
  # `UnrolledEach` to run the passes from, each with its key known.
  module HashMutation
    class << self
      def widen_written_in(constr, node, shadowed:)
        unwidened = {} #: Hash[Symbol, AST::Types::t]
        StringMutation.each_variable_call(node, shadowed) do |receiver, method_name, _block|
          next unless receiver.type == :ivar && WRITES.include?("::Hash##{method_name}")

          record = constr.context.type_env.instance_variable_types[receiver.children[0]]
          unwidened[receiver.children[0]] ||= record if record.is_a?(AST::Types::Record)
        end
        return constr if unwidened.empty?

        constr.typing.add_unwidened(node, unwidened)
        constr.update_type_env { |env| env.refine_types(instance_variable_types: unwidened.to_h { |ivar, _| [ivar, declared_hash(constr, ivar)] }) }
      end
    end
  end
end
