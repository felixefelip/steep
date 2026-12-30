# Replays a recorded Union/Intersection.build workload with Steep's own types.
# usage: ruby replay.rb workload.tsv [passes]
require "steep/ruby_checker"
require "base64"

T = Steep::AST::Types

class Opaque
  attr_reader :atom
  def initialize(atom) = @atom = atom
  def ==(other) = other.is_a?(Opaque) && other.atom == atom
  alias eql? ==
  def hash = atom.hash
end

def unm(atom) = Marshal.load(Base64.strict_decode64(atom))

def build_node(kind, atom, kids)
  case kind
  when "NameInstance" then T::Name::Instance.new(name: RBS::TypeName.parse(atom), args: kids)
  when "NameInterface" then T::Name::Interface.new(name: RBS::TypeName.parse(atom), args: kids)
  when "NameAlias" then T::Name::Alias.new(name: RBS::TypeName.parse(atom), args: kids)
  when "NameSingleton" then T::Name::Singleton.new(name: RBS::TypeName.parse(atom))
  when "Literal" then T::Literal.new(value: unm(atom))
  when "RegexpLiteral" then T::RegexpLiteral.new(value: unm(atom))
  when "RangeLiteral" then T::RangeLiteral.new(value: unm(atom))
  when "Tuple" then T::Tuple.new(types: kids)
  when "Union" then T::Union.new(types: kids)
  when "Intersection" then T::Intersection.new(types: kids)
  when "FiniteSet" then T::FiniteSet.new(types: kids)
  when "Record"
    keys, required = unm(atom)
    T::Record.new(elements: keys.zip(kids).to_h, required_keys: Set.new(required))
  when "ObjectState"
    names, has_contents = unm(atom)
    back, *rest = kids
    contents = has_contents ? rest.shift : nil
    T::ObjectState.new(back_type: back, ivars: names.zip(rest).to_h, contents: contents)
  when "Var" then T::Var.new(name: unm(atom))
  when "MetaClass" then T::MetaClass.new(name: unm(atom))
  when "AnonymousClass" then T::AnonymousClass.new(name: unm(atom))
  when "MethodObject"
    type_name, method_name, singleton, unbound = unm(atom)
    T::MethodObject.new(type_name: type_name, method_name: method_name, singleton: singleton, unbound: unbound)
  when "Logic" then Object.const_get(atom).new
  when "Opaque" then Opaque.new(atom)
  else
    klass = T.const_get(kind)
    klass.respond_to?(:instance) ? klass.instance : klass.new
  end
end

nodes = {}
calls = []
File.foreach(ARGV[0], chomp: true) do |line|
  tag, a, b, c, d = line.split("\t", -1)
  case tag
  when "N"
    kids = d.to_s.empty? ? [] : d.split(",").map { nodes.fetch(_1.to_i) }
    nodes[a.to_i] = build_node(b, c, kids)
  when "U", "I"
    ins = b.to_s.empty? ? [] : b.split(",").map { nodes.fetch(_1.to_i) }
    calls << [tag == "U" ? T::Union : T::Intersection, ins, nodes.fetch(a.to_i)]
  end
end
$stderr.puts "loaded nodes=#{nodes.size} calls=#{calls.size}"

mismatches = calls.count { |klass, ins, expected| klass.build(types: ins) != expected }
puts "mismatches=#{mismatches}"

passes = Integer(ARGV[1] || "5")
GC.start
times = passes.times.map do
  t = Process.clock_gettime(Process::CLOCK_MONOTONIC)
  calls.each { |klass, ins, _| klass.build(types: ins) }
  Process.clock_gettime(Process::CLOCK_MONOTONIC) - t
end
puts "ruby passes(s)=#{times.map { _1.round(3) }.inspect} best=#{times.min.round(3)} calls=#{calls.size} yjit=#{defined?(RubyVM::YJIT) && RubyVM::YJIT.enabled?}"
