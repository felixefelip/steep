# Writes, for every RBS file a project's environment loads, the CRC32 and size
# of its canonical text (`canon.rb`), for `canonical_check` to compare against.
#
# usage: ruby canonical_signatures.rb <project dir> <out.tsv>
#   RESOLVE=1    after `Environment#resolve_type_names`, every name absolute
#   DUMP=<path>  also prints the canonical text of that one file
# out.tsv lines: <path> <crc32> <bytes>
require "steep/ruby_checker"
require "zlib"
require_relative "canon"
Dir.chdir(ARGV[0])
OUT = File.open(ARGV[1], "w")
class Probe; include Steep::Drivers::Utils::DriverHelper; attr_accessor :steepfile; def stdout = $stderr; end
project = Probe.new.load_config
target = project.targets.first
loader = Steep::Project::Target.construct_env_loader(options: target.options, project: project)
Steep::Services::FileLoader.new(base_dir: project.base_dir).each_path_in_patterns(target.signature_pattern) { |sig| loader.add(path: project.absolute_path(sig)) }

write = lambda do |path, dirs, decls|
  text = Canon.signature(dirs, decls)
  OUT.write("#{path}\t#{Zlib.crc32(text)}\t#{text.bytesize}\n")
  print text if ENV["DUMP"] && File.expand_path(ENV["DUMP"]) == path.to_s
end

if ENV["RESOLVE"]
  RBS::Environment.from_loader(loader).resolve_type_names.each_rbs_source do |source|
    write.(source.buffer.name, source.directives, source.declarations)
  end
else
  loader.each_signature { |_source, path, _buffer, decls, dirs| write.(path, dirs, decls) }
end
OUT.close
