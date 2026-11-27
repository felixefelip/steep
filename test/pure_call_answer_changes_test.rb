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

  def test_a_call_whose_answer_was_left_out_for_its_baseline_still_counts_in_the_declaration
    rbs = RBS.sub("def self.lookup: (String entry) -> untyped", "def self.lookup: (String entry) -> :reset")

    assert_equal '("Catalog::Item" | :reset)', declarations(RUBY, rbs)["Reader.label"]
  end

  def test_a_method_called_only_after_a_state_changed_declares_what_that_call_answers
    ruby = RUBY.sub(/  def self\.run\n.*?\n  end\n/m, "  def self.run\n    Admin.clear\n    Reader.label\n  end\n").sub("App.run\n", "")

    rbs = RBS.sub("def self.lookup: (String entry) -> untyped", "def self.lookup: (String entry) -> :reset")

    assert_equal ":reset", declarations(ruby, rbs)["Reader.label"]
  end
end
