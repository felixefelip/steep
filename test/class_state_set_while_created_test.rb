require_relative "test_helper"
require_relative "specializations_project_helper"

class ClassStateSetWhileCreatedTest < Minitest::Test
  include TestHelper
  include ShellHelper
  include SpecializationsProjectHelper

  RBS = <<~RBS
    module DelegateCache : Class
      @cache: Hash[Symbol, Symbol]?
      def cache_key: () -> Symbol
      def initialize_cache: () -> void
      def reset: () -> void
      def inherited: (Class child_class) -> void
    end
    class Base
      extend DelegateCache
      def self.inherited: (Class subclass) -> void
      def self.build: () -> void
    end
    class Comment < Base
    end
    class Feed
      def self.build: () -> void
    end
  RBS

  def chunks(after, reset: false)
    in_tmpdir do
      write("sig/app.rbs", RBS)
      write("app/class.rb", <<~RUBY)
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
      write("app/app.rb", <<~RUBY)
        module DelegateCache
          def cache_key = @cache[:a]

          def initialize_cache
            @cache = { a: :comment_proxy }
          end

          #{"def reset = @cache = { a: :other }" if reset}

          def inherited(child_class)
            child_class.initialize_cache
            super
          end
        end

        class Base
          extend DelegateCache

          def self.inherited(subclass)
            super
          end

          def self.build
            class_eval "def \#{cache_key}; end"
          end
        end

        #{after}
      RUBY
      postconditions = Steep::Postconditions::Runner.new(setup_project)
      postconditions.write(postconditions.run)
      runner = Steep::Specializations::Runner.new(setup_project)
      runner.run
      return runner.evals.values.flat_map { |found| found.map { |chunk| chunk&.source } }
    end
  end

  FEED = <<~RUBY
    class Feed
      def self.build
        class_eval "def \#{Comment.cache_key}; end"
      end

      build
    end
  RUBY

  def test_what_the_hook_sets_reaches_the_class_body
    assert_equal ["def comment_proxy; end"], chunks("class Comment < Base\n  build\nend")
  end

  def test_what_the_hook_sets_outlives_the_class_body
    assert_includes chunks("class Comment < Base\nend\n\n#{FEED}"), "def comment_proxy; end"
  end

  def test_a_later_writer_the_class_body_calls_leaves_it_unknown
    assert_equal [nil], chunks("class Comment < Base\n  reset\n  build\nend", reset: true)
  end

  def test_a_later_writer_another_body_calls_moves_it
    refute_includes chunks("class Comment < Base\nend\n\nComment.reset\n\n#{FEED}", reset: true), "def comment_proxy; end"
  end

  def test_a_hook_the_project_calls_itself_leaves_it_unknown
    assert_equal [nil], chunks("class Comment < Base\n  build\nend\n\nBase.send(:inherited, Comment)")
  end

  def test_a_writer_also_called_outside_the_hook_leaves_it_unknown
    assert_equal [nil], chunks("class Comment < Base\n  build\nend\n\nComment.initialize_cache")
  end
end
