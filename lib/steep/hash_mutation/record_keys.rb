module Steep
  module HashMutation
    class << self
      def literal_key?(type) = !record_key(type).nil?

      # What a record holds an entry under for a key of `type`: a symbol's or
      # a string's value, or the name of the class whose object a
      # `singleton(X)` is, `hash[Relation]`.
      def record_key(type)
        case type
        when AST::Types::Literal then type.value if type.value.is_a?(::Symbol) || type.value.is_a?(::String)
        when AST::Types::Name::Singleton then type.name
        end
      end

      def read_key(type) = type.is_a?(AST::Types::Literal) ? type.value : record_key(type)
    end
  end
end
