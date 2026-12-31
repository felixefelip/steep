module Steep
  module AST
    module Types
      module Logic
        class Base
          extend SharedInstance
          
          def subst(s)
            self
          end

          include Helper::NoFreeVariables

          include Helper::NoChild

          def hash
            self.class.hash
          end

          def ==(other)
            other.class == self.class
          end

          alias eql? ==

          def to_s
            "<% #{self.class} %>"
          end

          def level
            [0]
          end
        end

        class Not < Base
        end

        class ReceiverIsNil < Base
        end

        class ReceiverIsNotNil < Base
        end

        class ReceiverIsArg < Base
        end

        class ArgIsReceiver < Base
        end

        class ArgEqualsReceiver < Base
        end

        class ArgIsAncestor < Base
        end
      end
    end
  end
end
