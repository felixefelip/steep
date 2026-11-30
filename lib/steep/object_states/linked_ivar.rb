module Steep
  module ObjectStates
    # One hash under a local and an ivar of `self`, assigned in one statement
    # (`HeldLocals#linked_ivar`), in a body checked for its receiver's
    # contents:
    #
    #   @cache = cache = {}
    #   cache[:relation] = :proxy_relation   # @cache holds it too
    #
    # A write through either name refines both while they hold the same
    # contents. Where anything else moved one of them, a call that reaches the
    # ivar among them, neither is known any more.
    module LinkedIvar
      module_function

      def ivar_of(constr, name) = (constr.method_context&.held_locals&.linked_ivar(name) if specialized?(constr))

      # Whether `node` is the value a linked local is assigned.
      def value?(constr, node) = specialized?(constr) && constr.method_context.held_locals.linked_value?(node)

      def local_of(constr, ivar) = (constr.method_context&.held_locals&.linked_local(ivar) if specialized?(constr))

      # `constr` with the name linked to `receiver`, which held `current`,
      # holding `type` too.
      def refined(constr, receiver, current, type)
        env = constr.context.type_env
        if receiver.type == :lvar
          ivar = ivar_of(constr, receiver.children[0])
          return constr unless ivar && env.instance_variable_types[ivar] == current

          constr.update_type_env { |current_env| current_env.refine_types(instance_variable_types: { ivar => type }) }
        else
          name = local_of(constr, receiver.children[0])
          name && env[name] == current ? ObjectStates.refine_local(constr, name, type) : constr
        end
      end

      # `constr` where the local `name` is read: if the ivar linked to it no
      # longer holds what it does, both as unknown.
      def reconciled(constr, name)
        ivar = ivar_of(constr, name) or return constr
        env = constr.context.type_env
        local = env[name]
        return constr if local.nil? || env.instance_variable_types[ivar] == local || !ObjectStates.state_value?(local)

        unknown = AST::Builtin::Hash.instance_type(AST::Builtin.any_type, AST::Builtin.any_type)
        constr = ObjectStates.refine_local(constr, name, unknown)
        constr.update_type_env { |current| current.refine_types(instance_variable_types: { ivar => ObjectStates.declared_ivar(constr, ivar) }) }
      end

      def specialized?(constr)
        def_node = constr.method_context&.node
        !def_node.nil? && !constr.specialization_arguments(def_node).nil?
      end
    end
  end
end
