module Steep
  module ObjectStates
    # A method whose body builds the array it answers (`Body#fresh_returns`):
    #
    #   def self.delegated_classes = [Relation, CollectionProxy]
    #
    # Each call answers an array no other name holds, so the tuple it is
    # declared to answer is built at the call, as a literal written there is.
    module FreshReturns
      def self.of?(constr, type, method_name)
        return false unless type.is_a?(AST::Types::Name::Singleton) || type.is_a?(AST::Types::Name::Instance)

        _, body = ObjectStates.resolved_body(constr, type, method_name)
        body&.fresh_returns || false
      end
    end
  end
end
