require_relative "test_helper"
require_relative "specializations_project_helper"

class DelegateCacheLoopTest < Minitest::Test
  include TestHelper
  include ShellHelper
  include SpecializationsProjectHelper

  RBS = <<~RBS
    class Relation
    end
    class CollectionProxy < Relation
    end
    module Delegation
      def self.delegated_classes: () -> [ singleton(Relation), singleton(CollectionProxy) ]
      def self.shared_classes: () -> [ singleton(Relation), singleton(CollectionProxy) ]
      module ClassSpecificRelation
      end
      module Cache : Module
        @cache: Hash[untyped, untyped]?
        def initialize_cache: () -> void
        def cached?: () -> untyped
      end
    end
    class Base
      extend Delegation::Cache
      self.@memo: Object?
      def self.memo: () -> Object
      def self.build: () -> void
    end
    class Comment < Base
    end
  RBS

  def chunks(loop_body, collection: "Delegation.delegated_classes")
    in_tmpdir do
      write("sig/app.rbs", RBS)
      write("app/app.rb", <<~RUBY)
        class Relation
        end

        class CollectionProxy < Relation
        end

        module Delegation
          SHARED = [Relation, CollectionProxy].freeze

          def self.delegated_classes
            [Relation, CollectionProxy]
          end

          def self.shared_classes = SHARED

          module ClassSpecificRelation
          end

          module Cache
            def initialize_cache
              @cache = cache = {}
              #{collection}.each do |klass|
                #{loop_body}
              end
            end

            def cached? = @cache.key?(CollectionProxy)
          end
        end

        class Base
          extend Delegation::Cache
          @memo = nil

          def self.memo = @memo ||= Object.new

          def self.build
            initialize_cache
            name = cached?
            memo
            class_eval "def \#{name}; end"
          end
        end

        class Comment < Base
          build
        end
      RUBY
      postconditions = Steep::Postconditions::Runner.new(setup_project)
      postconditions.write(postconditions.run)
      runner = Steep::Specializations::Runner.new(setup_project)
      runner.run
      return runner.evals.values.flat_map { |found| found.map { |chunk| chunk&.source } }.uniq
    end
  end

  def test_a_method_that_builds_its_array_hands_each_pass_an_element
    assert_includes chunks("cache[klass] = klass"), "def true; end"
  end

  def test_an_array_held_elsewhere_hands_no_pass
    refute_includes chunks("cache[klass] = klass", collection: "Delegation.shared_classes"), "def true; end"
  end

  def test_a_block_run_on_another_self_leaves_self_alone
    assert_includes chunks("delegate = Class.new(klass) { include ClassSpecificRelation }\ncache[klass] = delegate"), "def true; end"
  end

  def test_each_pass_declares_the_class_it_names
    found = chunks("delegate = Class.new(klass) { include ClassSpecificRelation }\nmangled_name = klass.name.gsub('::', '_')\nconst_set mangled_name, delegate\ncache[klass] = delegate")

    assert_includes found, "class Relation < ::Relation\nend"
    assert_includes found, "class CollectionProxy < ::CollectionProxy\nend"
  end

  def test_private_constant_leaves_self_alone
    assert_includes chunks("mangled_name = klass.name.gsub('::', '_')\nconst_set mangled_name, Class.new(klass)\nprivate_constant mangled_name\ncache[klass] = klass"), "def true; end"
  end
end
