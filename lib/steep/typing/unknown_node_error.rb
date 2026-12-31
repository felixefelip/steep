module Steep
  class Typing
    class UnknownNodeError < StandardError
      attr_reader :node

      def initialize(op, node:)
        @op = op
        @node = node
        super "Unknown node for #{op}: #{node.inspect}"
      end
    end
  end
end
