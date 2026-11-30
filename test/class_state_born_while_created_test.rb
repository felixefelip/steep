require_relative "test_helper"
require_relative "specializations_project_helper"

class ClassStateBornWhileCreatedTest < Minitest::Test
  include TestHelper
  include ShellHelper
  include SpecializationsProjectHelper

  RBS = <<~RBS
    module Creating : Class
      def create: (untyped model) -> untyped
    end
    class Relation
      extend Creating
      attr_reader model: untyped
      def initialize: (untyped model) -> void
    end
    class CollectionProxy < Relation
    end
    module DelegateCache : Module
      @relation_delegate_cache: Hash[untyped, untyped]
      def relation_delegate_class: (untyped klass) -> untyped
      def initialize_relation_delegate_cache: () -> void
      def add_delegate: (untyped klass, untyped delegate) -> void
      def reset: () -> void
      def inherited: (Class child_class) -> void
    end
    class Base
      extend DelegateCache
      self.@memo: Object?
      def self.inherited: (Class subclass) -> void
    end
    class Comment < Base
    end
    class Holder
      attr_reader options: Hash[untyped, untyped]
      @klass: singleton(Comment)?
      def initialize: () -> void
      def klass: () -> singleton(Comment)
      def proxy: () -> untyped
      def add: () -> void
      def again: () -> void
    end
    class Feed
      def self.comments: () -> untyped
    end
  RBS

  CLASS_RB = <<~RUBY
    class Class
      def initialize(superclass = Object, &block)
        superclass.send(:inherited, self)
        class_exec(self, &block) if block
      end

      private

      def inherited(subclass)
      end
    end
  RUBY

  def delegates(before_create:, more: "", cache_more: "")
    in_tmpdir do
      write("sig/app.rbs", RBS)
      write("app/class.rb", CLASS_RB)
      write("app/app.rb", <<~RUBY)
        module Creating
          def create(model)
            model.relation_delegate_class(self).new(model)
          end
        end

        class Relation
          extend Creating
          attr_reader :model

          def initialize(model)
            @model = model
          end
        end

        class CollectionProxy < Relation
        end

        module DelegateCache
          def relation_delegate_class(klass)
            @relation_delegate_cache[klass]
          end

          def initialize_relation_delegate_cache
            @relation_delegate_cache = cache = {}
            [Relation, CollectionProxy].each do |klass|
              cache[klass] = Class.new(klass)
            end
          end

          #{cache_more}

          def inherited(child_class)
            child_class.initialize_relation_delegate_cache
            super
          end
        end

        class Base
          extend DelegateCache

          def self.inherited(subclass)
            super
            subclass.instance_variable_set(:@memo, Object.new)
          end
        end

        class Comment < Base
        end

        class Holder
          attr_reader :options

          def initialize
            @options = {}
            @klass = nil
          end

          def klass = @klass ||= Object.const_get("Comment")

          def proxy
            model = klass
            #{before_create}
            CollectionProxy.create(model)
          end

          #{more}
        end

        class Feed
          def self.comments = Holder.new.proxy
        end
      RUBY
      postconditions = Steep::Postconditions::Runner.new(setup_project)
      postconditions.write(postconditions.run)
      methods = Steep::Specializations::Runner.new(setup_project).run
      return methods.fetch("DelegateCache#relation_delegate_class", {}).values.map(&:to_s).uniq
    end
  end

  def test_a_call_made_after_the_class_is_created_keeps_what_its_creation_set
    assert_includes delegates(before_create: "options"), { "anonymous_class" => "::CollectionProxy" }.to_s
  end

  def test_a_call_that_stores_into_the_hash_through_its_ivar_drops_it
    found = delegates(
      before_create: "add",
      more: "def add = klass.add_delegate(CollectionProxy, Class.new(Relation))",
      cache_more: "def add_delegate(klass, delegate) = @relation_delegate_cache[klass] = delegate"
    )
    refute_includes found, { "anonymous_class" => "::CollectionProxy" }.to_s
  end

  def test_a_call_that_runs_the_writer_again_drops_it
    found = delegates(before_create: "again", more: "def again = klass.reset", cache_more: "def reset = initialize_relation_delegate_cache")
    refute_includes found, { "anonymous_class" => "::CollectionProxy" }.to_s
  end
end
