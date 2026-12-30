require_relative "test_helper"
require_relative "specializations_project_helper"

class CheckerMemosTest < Minitest::Test
  include TestHelper
  include ShellHelper
  include SpecializationsProjectHelper

  SIG = <<~RBS
    class Registry
      self.@names: Array[Symbol]?
      def self.add: (Symbol) -> Array[Symbol]
    end
  RBS

  SOURCE = <<~RUBY
    class Registry
      def self.add(name) = (@names ||= []) << name
    end
    Registry.add(:a)
  RUBY

  MEMOS = [
    [Steep::ObjectStates, :CLASS_SIDE_BODIES],
    [Steep::ObjectStates::ClassStates, :NAMED_CLASSES],
    [Steep::ObjectStates::ClassStates, :DECLARED_IVAR_TYPES],
    [Steep::ObjectStates::ClassMemos, :PROTOCOL_METHODS]
  ].to_h { |owner, name| [name, owner.singleton_class.const_get(name)] }

  def checker_of(project, path)
    target = project.targets.first or raise
    loader = Steep::Project::Target.construct_env_loader(options: target.options, project: project)
    loader.add(path: project.absolute_path(Pathname("sig/app.rbs")))
    status = Steep::Services::SignatureService.load_from(loader, implicitly_returns_nil: target.implicitly_returns_nil, underscore_casts: target.underscore_casts).status
    source = Steep::Source.parse(path.read, path: path, factory: status.subtyping.factory)
    Steep::Services::RubyTypeCheckService.type_check(
      source: source, subtyping: status.subtyping, constant_resolver: status.constant_resolver, cursor: nil,
      contracts: project.contracts, postconditions: project.postconditions, callbacks: project.callbacks,
      specializations: project.specializations, literal_method_registry: project.literal_method_registry,
      delegation_registry: project.delegation_registry, constructor_bindings: project.constructor_binding_registry,
      return_forwarding: project.return_forwarding_registry, return_alias: project.return_alias_registry
    )
    status.subtyping
  end

  def test_a_checker_the_memos_kept_entries_for_is_collected_once_dropped
    in_tmpdir do
      write("sig/app.rbs", SIG)
      path = write("app/registry.rb", SOURCE)
      before = live_checkers
      kept = Thread.new do
        checker = checker_of(setup_project, path)
        MEMOS.transform_values { |memo| memo.key?(checker) }
      end.value

      assert_equal({ CLASS_SIDE_BODIES: true, NAMED_CLASSES: true }, kept.slice(:CLASS_SIDE_BODIES, :NAMED_CLASSES))
      assert_equal before, live_checkers
    end
  end

  def live_checkers
    3.times { GC.start(full_mark: true, immediate_sweep: true) }
    ObjectSpace.each_object(Steep::Subtyping::Check).count
  end
end
