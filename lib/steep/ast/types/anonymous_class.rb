module Steep
  module AST
    module Types
      # A class `Class.new(superclass)` built, as a VALUE: a subclass of
      # `superclass` that no constant names.
      #
      # `singleton(::Relation)` is the object `Relation`, and the reflections
      # read it as exactly that (`ReflectionIntrinsics`): its `name` is
      # `"Relation"`, it `equal?`s `Relation`. Neither holds for
      # `Class.new(Relation)`, so it is a type of its own, which answers every
      # other question as the `singleton(::Relation)` it is a subtype of:
      # `.new` on it builds a `Relation`.
      class AnonymousClass
        include NotInRBS

        attr_reader :name

        def initialize(name:)
          @name = name
        end

        def ==(other)
          other.is_a?(AnonymousClass) && other.name == name
        end

        def hash
          self.class.hash ^ name.hash
        end

        alias eql? ==

        def subst(s)
          self
        end

        def to_s
          "anonymous_class(#{name})"
        end

        include Helper::NoFreeVariables

        include Helper::NoChild

        def level
          [0]
        end

        def with_location(new_location)
          self
        end

        def back_type
          Name::Singleton.new(name: name)
        end
      end
    end
  end
end
