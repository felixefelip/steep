module Slots
  def slot
    @slot
  end
end

module Hookable
  def self.included(base)
    base.class_eval do
      # @implements Host
      def slot
        super || "default"
      end
    end
  end
end

class Host
  include Slots
  include Hookable
end

Host.new.slot
