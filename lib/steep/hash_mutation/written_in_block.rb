module Steep
  # A record a block or a loop body writes in an ivar of `self`, or through
  # the local linked to one (`ObjectStates::LinkedIvar`):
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
          next unless WRITES.include?("::Hash##{method_name}")

          ivar = receiver.type == :ivar ? receiver.children[0] : ObjectStates::LinkedIvar.ivar_of(constr, receiver.children[0]) or next
          record = constr.context.type_env.instance_variable_types[ivar]
          next unless record.is_a?(AST::Types::Record)

          unwidened[ivar] ||= record
          local = ObjectStates::LinkedIvar.local_of(constr, ivar)
          unwidened[local] ||= record if local && constr.context.type_env[local] == record
        end
        return constr if unwidened.empty?

        constr.typing.add_unwidened(node, unwidened)
        ivars, locals = unwidened.keys.partition { |name| name.start_with?("@") }
        unknown = AST::Builtin::Hash.instance_type(AST::Builtin.any_type, AST::Builtin.any_type)
        constr.update_type_env do |env|
          env.refine_types(local_variable_types: locals.to_h { |name| [name, unknown] }, instance_variable_types: ivars.to_h { |ivar| [ivar, declared_hash(constr, ivar)] })
        end
      end
    end
  end
end
