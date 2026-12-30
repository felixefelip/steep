module Steep
  module Services
    # What the Ruby checker needs of a target's signatures.
    class SignatureService
      class LoadedStatus
        def subtyping
          @subtyping ||= Subtyping::Check.new(
            builder: Interface::Builder.new(factory, implicitly_returns_nil: implicitly_returns_nil, underscore_casts: underscore_casts)
          )
        end
      end

      def current_subtyping
        if status.is_a?(LoadedStatus)
          status.subtyping
        end
      end
    end
  end
end
