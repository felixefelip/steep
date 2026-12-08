# What `steep check` reads from a project before it type checks anything,
# for `steep_check` to check the project from: the Steepfile's targets, the
# signature files each target's environment loads (core, libraries, the
# rbs collection, the project's own, in the order the environment adds
# them), the source files it checks and the severities it reports them
# with, the sources the project registries read, and each ERB template as
# the Ruby Herb extracts from it.
#
# usage: ruby steep_project.rb <project dir> <manifest out> [patterns...]
# The patterns narrow the sources as `steep check <patterns>` does.
# Run with the project's own bundle and this repository's `lib` first on
# the load path, as `steep check` would run there.
#
# manifest lines:
#   X <variable>                      an environment variable the Steepfile set
#   T <name> <underscore casts> <implicitly returns nil>
#   TS <absolute signature path>      the target's environment, in order
#   TP <absolute signature path>      the same, for the project's own files, which
#                                     `SignatureService#update` loads
#   TG <absolute signature path>      the target's own signatures, which it validates
#   TC <relative source path>         the target's sources, in check order
#   TD <diagnostic code> <severity>   `-` where the diagnostic is not reported
#   F <relative path>                 the sources the registries read
#   RF <relative path>                the sources the literal method registry read
#   BE <eval> / BN <name> / BR <name> as `construction_check` reads them
#   BA                                no string evals sidecar: the
#                                     specializations run starts taking every
#                                     eval as folded
#   E <relative path> <hex>           an ERB template's extracted Ruby
require "steep"

Dir.chdir(ARGV[0])
OUT = File.open(ARGV[1], "w")
command_line_patterns = ARGV[2..]
class Probe; include Steep::Drivers::Utils::DriverHelper; attr_accessor :steepfile; def stdout = $stderr; end
conventions = %w[STEEP_ERB_CONVENTION STEEP_MODULE_CONVENTION]
before = conventions.select { ENV[_1] }
project = Probe.new.load_config
(conventions - before).each { OUT.write("X #{_1}\n") if ENV[_1] }
before.each { OUT.write("X #{_1}\n") }

files = Steep::Services::FileLoader.new(base_dir: project.base_dir)
literals = Steep::Project::LiteralMethodRegistry.new
code_paths = []

project.targets.each do |target|
  abort "groups are not supported yet" unless target.groups.empty?
  OUT.write("T #{target.name} #{target.underscore_casts ? 1 : 0} #{target.implicitly_returns_nil ? 1 : 0}\n")

  loader = Steep::Project::Target.construct_env_loader(options: target.options, project: project)
  seen = Set[]
  loader.each_dir do |source, dir|
    RBS::FileFinder.each_file(dir, skip_hidden: !source.is_a?(Pathname)) do |path|
      OUT.write("TS #{path}\n") if seen.add?(path)
    end
  end
  # `TypeCheckService#update_signature`: every target's signatures, in
  # target order, but those of other `unreferenced!` targets.
  project.targets.each do |other|
    next unless other == target || !other.unreferenced

    files.each_path_in_patterns(other.signature_pattern) do |path|
      absolute = project.absolute_path(path)
      OUT.write("TP #{absolute}\n") if seen.add?(absolute)
    end
  end

  files.each_path_in_patterns(target.signature_pattern, command_line_patterns) do |path|
    OUT.write("TG #{project.absolute_path(path)}\n") if project.target_for_signature_path(path) == target
  end

  files.each_path_in_patterns(target.source_pattern, command_line_patterns) do |path|
    next unless project.target_for_source_path(path) == target

    OUT.write("TC #{path}\n")
    code_paths << path
  end

  Steep::Diagnostic::Ruby::ALL.each do |klass|
    severity = target.code_diagnostics_config.fetch(klass, :error)
    OUT.write("TD Ruby::#{klass.name.split("::").last} #{severity || "-"}\n")
  end
end

project.targets.flat_map { files.each_path_in_target(_1).to_a }.uniq.each { OUT.write("F #{_1}\n") }

project.targets.each do |target|
  files.each_path_in_target(target) do |path|
    next unless literals.send(:source_path?, target, path) && literals.send(:ruby_source_path?, path)
    OUT.write("RF #{path}\n") if project.absolute_path(path).file?
  end
end

project.folded_evals.sort.each { OUT.write("BE #{_1}\n") }
OUT.write("BA\n") unless Steep::Specializations::Evals::Folds.read(project.base_dir, absent: nil)
Steep::ElementReads::NAMES.each { OUT.write("BN #{_1}\n") }
Steep::ElementReads::RECEIVER_NAMES.each { OUT.write("BR #{_1}\n") }

code_paths.uniq.select { _1.extname == ".erb" }.each do |path|
  ruby = Steep::Source.extract_ruby_from_erb(project.absolute_path(path).read)
  OUT.write("E #{path} #{ruby.b.unpack1("H*")}\n")
end
OUT.close
