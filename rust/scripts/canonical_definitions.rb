# Builds every definition of a project's environment with RBS's
# DefinitionBuilder and writes the CRC32 and size of each one's canonical text
# (`Canon.definition`), then times building them all.
#
# usage: ruby canonical_definitions.rb <project dir> <out.tsv> [passes]
#   DUMP=<kind>:<name>  also prints that one definition (kind: instance, singleton, interface)
# out.tsv lines: <kind> <name> <crc32> <bytes>, or `failed <name> <error class>`
require "steep/ruby_checker"
require "zlib"
require_relative "canon"
Dir.chdir(ARGV[0])
OUT = File.open(ARGV[1], "w")
PASSES = Integer(ARGV[2] || "3")
class Probe; include Steep::Drivers::Utils::DriverHelper; attr_accessor :steepfile; def stdout = $stderr; end
project = Probe.new.load_config
target = project.targets.first
loader = Steep::Project::Target.construct_env_loader(options: target.options, project: project)
Steep::Services::FileLoader.new(base_dir: project.base_dir).each_path_in_patterns(target.signature_pattern) { |sig| loader.add(path: project.absolute_path(sig)) }
env = RBS::Environment.from_loader(loader).resolve_type_names

build_all = lambda do |builder, &record|
  env.class_decls.each_key do |name|
    instance = builder.build_instance(name)
    singleton = builder.build_singleton(name)
    record&.call("instance", name, instance)
    record&.call("singleton", name, singleton)
  rescue RBS::BaseError, RuntimeError => e
    record&.call("failed", name, e)
  end
  env.interface_decls.each_key do |name|
    record&.call("interface", name, builder.build_interface(name))
  rescue RBS::BaseError, RuntimeError => e
    record&.call("failed", name, e)
  end
end

build_all.(RBS::DefinitionBuilder.new(env: env)) do |kind, name, defn|
  if kind == "failed"
    OUT.write("failed\t#{name}\t#{defn.class}\n")
  else
    text = Canon.definition(defn)
    OUT.write("#{kind}\t#{name}\t#{Zlib.crc32(text)}\t#{text.bytesize}\n")
    print text if ENV["DUMP"] == "#{kind}:#{name}"
  end
end
OUT.close

times = PASSES.times.map do
  t = Process.clock_gettime(Process::CLOCK_MONOTONIC)
  build_all.(RBS::DefinitionBuilder.new(env: env))
  Process.clock_gettime(Process::CLOCK_MONOTONIC) - t
end
warn "ruby definitions passes(s)=#{times.map { _1.round(2) }.inspect} best=#{times.min.round(2)}"
