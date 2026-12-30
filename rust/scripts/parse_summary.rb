# Writes, for every RBS file a project's environment loads, what RBS's parser
# finds in it (declarations and members by kind), then times parsing them all.
#
# usage: ruby parse_summary.rb <project dir> <summary.tsv> [passes]
# summary.tsv lines: <path> <kind=count,kind=count,…> (kinds sorted)
require "steep/ruby_checker"
Dir.chdir(ARGV[0])
OUT = File.open(ARGV[1], "w")
PASSES = Integer(ARGV[2] || "3")
class Probe; include Steep::Drivers::Utils::DriverHelper; attr_accessor :steepfile; def stdout = $stderr; end
project = Probe.new.load_config
target = project.targets.first
loader = Steep::Project::Target.construct_env_loader(options: target.options, project: project)
Steep::Services::FileLoader.new(base_dir: project.base_dir).each_path_in_patterns(target.signature_pattern) { |sig| loader.add(path: project.absolute_path(sig)) }

KINDS = {
  RBS::AST::Declarations::Class => "class", RBS::AST::Declarations::Module => "module",
  RBS::AST::Declarations::Interface => "interface", RBS::AST::Declarations::TypeAlias => "type_alias",
  RBS::AST::Declarations::Constant => "constant", RBS::AST::Declarations::Global => "global",
  RBS::AST::Declarations::ClassAlias => "class_alias", RBS::AST::Declarations::ModuleAlias => "module_alias",
  RBS::AST::Members::MethodDefinition => "def", RBS::AST::Members::AttrReader => "attr_reader",
  RBS::AST::Members::AttrWriter => "attr_writer", RBS::AST::Members::AttrAccessor => "attr_accessor",
  RBS::AST::Members::Alias => "alias", RBS::AST::Members::Include => "include", RBS::AST::Members::Extend => "extend",
  RBS::AST::Members::Prepend => "prepend", RBS::AST::Members::InstanceVariable => "ivar",
  RBS::AST::Members::ClassInstanceVariable => "civar", RBS::AST::Members::ClassVariable => "cvar",
  RBS::AST::Members::Public => "public", RBS::AST::Members::Private => "private"
}.freeze

def count(node, counts)
  kind = KINDS.fetch(node.class) { raise "unexpected node #{node.class}" }
  counts[kind] += 1
  counts["overload"] += node.overloads.size if node.is_a?(RBS::AST::Members::MethodDefinition)
  node.members.each { |member| count(member, counts) } if node.respond_to?(:members)
end

paths = []
loader.each_signature do |_source, path, _buffer, decls, dirs|
  counts = Hash.new(0)
  decls.each { |decl| count(decl, counts) }
  dirs.each { |dir| counts[dir.is_a?(RBS::AST::Directives::Use) ? "use" : "resolve_type_names"] += 1 }
  paths << path
  OUT.write("#{path}\t#{counts.sort.map { |kind, n| "#{kind}=#{n}" }.join(",")}\n")
end
OUT.close

contents = paths.map { |path| [path.to_s, path.read(encoding: "UTF-8")] }
times = PASSES.times.map do
  t = Process.clock_gettime(Process::CLOCK_MONOTONIC)
  contents.each { |name, content| RBS::Parser.parse_signature(RBS::Buffer.new(name: name, content: content)) }
  Process.clock_gettime(Process::CLOCK_MONOTONIC) - t
end
puts "ruby parse files=#{contents.size} bytes=#{contents.sum { _2.bytesize }} passes(s)=#{times.map { _1.round(3) }.inspect} best=#{times.min.round(3)}"
