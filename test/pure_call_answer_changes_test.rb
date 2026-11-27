require_relative "test_helper"
require_relative "specializations_project_helper"

class PureCallAnswerChangesTest < Minitest::Test
  include TestHelper
  include ShellHelper
  include SpecializationsProjectHelper

  RUBY = <<~'RUBY'
    class Catalog
      @lookups = {}

      def self.lookup(entry)
        found = @lookups[entry]
        return found if found

        value = "Catalog::#{entry}"
        @lookups[entry] = value
        value
      end

      def self.reset(entry)
        @lookups[entry] = :reset
      end
    end

    class Admin
      def self.clear = Catalog.reset("Item")
    end

    class Reader
      def self.label = Catalog.lookup("Item")
    end

    class App
      def self.run
        before = Reader.label
        Admin.clear
        after = Reader.label
        [before, after]
      end
    end

    App.run
  RUBY

  RBS = <<~RBS
    class Catalog
      self.@lookups: Hash[untyped, untyped]
      def self.lookup: (String entry) -> untyped
      def self.reset: (String entry) -> untyped
    end
    class Admin
      def self.clear: () -> untyped
    end
    class Reader
      def self.label: () -> untyped
    end
    class App
      def self.run: () -> untyped
    end
  RBS

  def declarations(ruby, rbs = RBS)
    in_tmpdir do
      write("sig/app.rbs", rbs)
      write("app/app.rb", ruby)
      postconditions = Steep::Postconditions::Runner.new(setup_project)
      postconditions.write(postconditions.run)
      runner = Steep::Specializations::Runner.new(setup_project)
      runner.run
      runner.declarations
    end
  end

  def test_a_call_made_again_after_a_class_state_changed_answers_anew
    assert_equal '["Catalog::Item", :reset]', declarations(RUBY)["App.run"]
  end
end
