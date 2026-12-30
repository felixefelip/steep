require_relative "test_helper"
require_relative "specializations_project_helper"

class StatementsTest < Minitest::Test
  include TestHelper
  include ShellHelper
  include SpecializationsProjectHelper

  SIG = <<~RBS
    class Holder
      def self.add: (Integer) -> Integer
    end
    module Reader
    end
  RBS

  SOURCE = <<~RUBY
    class Holder
      def self.add(value) = value
      add(1)
    end
    module Reader
      Holder.add(1)
    end
  RUBY

  class Counting < Steep::Specializations::Statements
    def typed_lines = (@typed_lines ||= [])

    def typed(constr, node)
      super { |inner| typed_lines << node.loc.line; yield inner }
    end
  end

  # The runner's stores share what `keep` computed and how.
  def store(statements, typed = {})
    Steep::Specializations::Store.new(methods: {}, source: nil, receivers: {}, bodies: {}, typed: typed, reads: Steep::Specializations::Reads.new,
                                      kept: (@kept ||= {}), keepers: (@keepers ||= {}), statements: statements)
  end

  # Checks of one source under one environment, as the runner makes them.
  def checker(project, path)
    target = project.targets.first or raise
    loader = Steep::Project::Target.construct_env_loader(options: target.options, project: project)
    loader.add(path: project.absolute_path(Pathname("sig/app.rbs")))
    status = Steep::Services::SignatureService.load_from(loader, implicitly_returns_nil: target.implicitly_returns_nil, underscore_casts: target.underscore_casts).status
    source = Steep::Source.parse(path.read, path: path, factory: status.subtyping.factory)
    @sources = { path => source }
    lambda do |specializations|
      Steep::Services::RubyTypeCheckService.type_check(
        source: source, subtyping: status.subtyping, constant_resolver: status.constant_resolver, cursor: nil,
        contracts: project.contracts, postconditions: project.postconditions, callbacks: project.callbacks,
        specializations: specializations, literal_method_registry: project.literal_method_registry,
        delegation_registry: project.delegation_registry, constructor_bindings: project.constructor_binding_registry,
        return_forwarding: project.return_forwarding_registry, return_alias: project.return_alias_registry
      )
    end
  end

  def types_of_statements(typing)
    holder, reader = typing.source.node.children
    [holder.children[2].children[1], reader.children[1]].map { |statement| typing.type_of(node: statement).to_s }
  end

  def test_a_statement_entered_and_answered_as_before_is_handed_back_as_typed
    in_tmpdir do
      write("sig/app.rbs", SIG)
      path = write("app/holder.rb", SOURCE)
      project = setup_project
      check = checker(project, path)
      statements = Counting.new(@sources)

      first = check.(store(statements))
      second = check.(store(statements))

      assert_equal [3, 6], statements.typed_lines
      assert_equal ["::Integer", "::Integer"], types_of_statements(first)
      assert_equal types_of_statements(first), types_of_statements(second)
    end
  end

  def test_a_statement_whose_call_the_store_now_answers_otherwise_is_typed_again
    in_tmpdir do
      write("sig/app.rbs", SIG)
      path = write("app/holder.rb", SOURCE)
      project = setup_project
      check = checker(project, path)
      statements = Counting.new(@sources)

      check.(store(statements))
      second = check.(store(statements, { "Holder.add" => { "(1)" => Steep::AST::Types::Literal.new(value: 2) } }))

      assert_equal [3, 6, 3, 6], statements.typed_lines
      assert_equal ["2", "2"], types_of_statements(second)
    end
  end
end
