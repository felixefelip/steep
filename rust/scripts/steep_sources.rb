# Reads every Ruby file a listing names with `Steep::Source.parse`, in the
# environment of the project's first Steepfile target, and writes the CRC32
# and size of each source's canonical text:
#
#   the tree with its source maps (`tree_canon.rb`), or `nil`
#   C <begin>-<end> inline|document        one line per comment
#   A <node> <begin>-<end> <annotation>    one line per annotation, by the
#                                          preorder index of its node (`-` for
#                                          a file with no tree), in order
#   I start|end|line <begin>-<end> …        one line per `steep:ignore`
#
# with every location in character offsets and every type as `SteepCanon`
# writes it.
#
# usage: ruby steep_sources.rb <project dir> <listing> <out.tsv> [passes]
#   listing: one path per line, relative to the project dir
#   DUMP=<path>  also prints that one file's canonical text
# out.tsv lines: <path> <crc32> <bytes>, or <path> error <class>
ENV["LOCATIONS"] = "1"
require "steep/ruby_checker"
require "zlib"
require_relative "tree_canon"
require_relative "steep_canon"

module SourceCanon
  A = Steep::AST::Annotation
  module_function

  def span(location) = "#{location.start_pos}-#{location.end_pos}"

  def type(type) = SteepCanon.type(type)

  def annotation(annot)
    case annot
    when A::VarType, A::MethodType, A::ConstType, A::IvarType
      "#{annot.class.name.split("::").last} #{annot.name} #{type(annot.type)}"
    when A::SelfMethod then "SelfMethod #{annot.method_name} #{type(annot.type)}"
    when A::Typed then "#{annot.class.name.split("::").last} #{type(annot.type)}"
    when A::Dynamic then "Dynamic" + annot.names.map { " #{_1.kind}:#{_1.name}" }.join
    when A::Implements
      "Implements" + annot.names.map { " #{_1.singleton? ? "singleton:" : ""}#{_1.name}[#{_1.args.join(",")}]" }.join
    else raise "unexpected annotation #{annot.class}"
    end
  end

  def preorder(node, index)
    index[node] ||= index.size
    Steep::Source.each_child_node(node) { preorder(_1, index) }
  end

  def source(source)
    out = +""
    source.node ? Trees.node(source.node, out) : out << "nil"
    out << "\n"
    source.comments.each do |comment|
      range = comment.loc.expression
      out << "C #{range.begin_pos}-#{range.end_pos} #{comment.type == :inline ? "inline" : "document"}\n"
    end
    index = {}.compare_by_identity
    preorder(source.node, index) if source.node
    source.mapping.map { |node, annots| [node && index.fetch(node), annots] }
          .sort_by { |key, _| key || -1 }
          .each do |key, annots|
      annots.each { out << "A #{key || "-"} #{span(_1.location)} #{annotation(_1)}\n" }
    end
    source.ignores.each do |ignore|
      case ignore
      when Steep::AST::Ignore::IgnoreStart then out << "I start #{span(ignore.location)}\n"
      when Steep::AST::Ignore::IgnoreEnd then out << "I end #{span(ignore.location)}\n"
      else
        out << "I line #{span(ignore.location)}"
        ignore.raw_diagnostics.each do |diagnostic|
          out << " #{span(diagnostic[:name])}"
          out << ",#{span(diagnostic[:following_comma])}" if diagnostic[:following_comma]
        end
        out << "\n"
      end
    end
    out
  end
end

Dir.chdir(ARGV[0])
paths = File.readlines(ARGV[1], chomp: true).reject(&:empty?)
OUT = File.open(ARGV[2], "w")
PASSES = Integer(ARGV[3] || "1")
class Probe; include Steep::Drivers::Utils::DriverHelper; attr_accessor :steepfile; def stdout = $stderr; end
project = Probe.new.load_config
# A Steepfile may turn on the ERB and module conventions, which this port
# does not cover yet.
ENV.delete("STEEP_ERB_CONVENTION")
ENV.delete("STEEP_MODULE_CONVENTION")
target = project.targets.first
loader = Steep::Project::Target.construct_env_loader(options: target.options, project: project)
Steep::Services::FileLoader.new(base_dir: project.base_dir).each_path_in_patterns(target.signature_pattern) { |sig| loader.add(path: project.absolute_path(sig)) }
env = RBS::Environment.from_loader(loader).resolve_type_names
builder = RBS::DefinitionBuilder.new(env: env)

sources = paths.map { [_1, File.read(_1)] }
factory = Steep::AST::Types::Factory.new(builder: builder)
sources.each do |path, code|
  text = SourceCanon.source(Steep::Source.parse(code, path: Pathname(path), factory: factory))
  OUT.write("#{path}\t#{Zlib.crc32(text)}\t#{text.bytesize}\n")
  print text if ENV["DUMP"] == path
rescue StandardError, SyntaxError => e
  OUT.write("#{path}\terror\t#{e.class}\n")
  print "error: #{e.class}: #{e.message}\n" if ENV["DUMP"] == path
end
OUT.close
times = PASSES.times.map do
  t = Process.clock_gettime(Process::CLOCK_MONOTONIC)
  fresh = Steep::AST::Types::Factory.new(builder: builder)
  sources.each { |path, code| Steep::Source.parse(code, path: Pathname(path), factory: fresh) rescue nil }
  Process.clock_gettime(Process::CLOCK_MONOTONIC) - t
end
warn "files=#{paths.size} ruby Source.parse passes(s)=#{times.map { _1.round(2) }.inspect}"
