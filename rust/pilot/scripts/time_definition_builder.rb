require "steep"
Dir.chdir(ARGV[0])
class Probe; include Steep::Drivers::Utils::DriverHelper; attr_accessor :steepfile; def stdout = $stderr; end
project = Probe.new.load_config
target = project.targets.first
loader = Steep::Project::Target.construct_env_loader(options: target.options, project: project)
Steep::Services::FileLoader.new(base_dir: project.base_dir).each_path_in_patterns(target.signature_pattern) { |sig| loader.add(path: project.absolute_path(sig)) }
env = RBS::Environment.from_loader(loader).resolve_type_names
run = lambda do |label|
  times = 3.times.map do
    builder = RBS::DefinitionBuilder.new(env: env)
    t = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    env.class_decls.each_key { |name| (builder.build_instance(name); builder.build_singleton(name)) rescue nil }
    env.interface_decls.each_key { |name| builder.build_interface(name) rescue nil }
    Process.clock_gettime(Process::CLOCK_MONOTONIC) - t
  end
  puts "#{label} #{times.map { _1.round(2) }.inspect} best=#{times.min.round(2)}"
end
run.("full")
RBS::DefinitionBuilder.prepend(Module.new do
  def validate_type_params(*, **) = nil
  def validate_type_presence(*) = nil
  def ensure_namespace!(*, **) = nil
  def validate_variable(*) = nil
end)
[RBS::InvalidTypeApplicationError, RBS::NoSuperclassFoundError, RBS::InheritModuleError, RBS::NoSelfTypeFoundError, RBS::MixinClassError, RBS::NoMixinFoundError, RBS::RecursiveAncestorError].each do |klass|
  klass.singleton_class.prepend(Module.new { def check!(*, **) = nil; def check2!(*, **) = nil })
end
run.("no-validation")
