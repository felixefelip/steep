# Records every Union.build / Intersection.build call the Runner makes.
#
# Line formats (tab separated):
#   N <id> <kind> <atom> <child ids, comma separated>
#   U <out id> <input ids, comma separated>      (Union.build)
#   I <out id> <input ids, comma separated>      (Intersection.build)
# Atoms that carry Ruby values are Marshal dumps, base64 encoded.
require "steep/ruby_checker"
require "base64"
Dir.chdir(ARGV[0])
OUT = File.open(ARGV[1], "w")
LIMIT = Integer(ENV.fetch("LIMIT", "0"))
class Probe; include Steep::Drivers::Utils::DriverHelper; attr_accessor :steepfile; def stdout = $stderr; end
project = Probe.new.load_config

module Rec
  T = Steep::AST::Types
  @ids = {}.compare_by_identity
  @next = 0
  @calls = 0
  @recording = false
  class << self
    attr_accessor :recording, :calls

    def m(value) = Base64.strict_encode64(Marshal.dump(value))

    def id(type)
      @ids.fetch(type) do
        kind, atom, children = describe(type)
        child_ids = children.map { |child| id(child) }
        n = (@ids[type] = (@next += 1))
        OUT.write("N\t#{n}\t#{kind}\t#{atom}\t#{child_ids.join(",")}\n")
        n
      end
    end

    def describe(type)
      case type
      when T::Name::Instance then ["NameInstance", type.name.to_s, type.args]
      when T::Name::Interface then ["NameInterface", type.name.to_s, type.args]
      when T::Name::Alias then ["NameAlias", type.name.to_s, type.args]
      when T::Name::Singleton then ["NameSingleton", type.name.to_s, []]
      when T::Literal then ["Literal", m(type.value), []]
      when T::RegexpLiteral then ["RegexpLiteral", m(type.value), []]
      when T::RangeLiteral then ["RangeLiteral", m(type.value), []]
      when T::Tuple then ["Tuple", "", type.types]
      when T::Union then ["Union", "", type.types]
      when T::Intersection then ["Intersection", "", type.types]
      when T::FiniteSet then ["FiniteSet", "", type.types]
      when T::Record
        keys = type.elements.keys
        ["Record", m([keys, type.required_keys.to_a]), type.elements.values]
      when T::ObjectState
        ["ObjectState", m([type.ivars.keys, !type.contents.nil?]), [type.back_type, *(type.contents ? [type.contents] : []), *type.ivars.values]]
      when T::Var then ["Var", m(type.name), []]
      when T::MetaClass then ["MetaClass", m(type.name), []]
      when T::AnonymousClass then ["AnonymousClass", m(type.name), []]
      when T::MethodObject then ["MethodObject", m([type.type_name, type.method_name, type.singleton, type.unbound]), []]
      when T::Any, T::Top, T::Bot, T::Void, T::Nil, T::Boolean, T::Self, T::Instance, T::Class
        [type.class.name.split("::").last, "", []]
      when T::Logic::Env, T::Proc
        ["Opaque", "#{type.class.name}:#{type.hash}", []]
      when T::Logic::Base then ["Logic", type.class.name, []]
      else ["Opaque", "#{type.class.name}:#{type.hash}", []]
      end
    end

    def call(tag, types, result)
      ins = types.map { |type| id(type) }
      OUT.write("#{tag}\t#{id(result)}\t#{ins.join(",")}\n")
      @calls += 1
    end
  end
end

{ Steep::AST::Types::Union => "U", Steep::AST::Types::Intersection => "I" }.each do |klass, tag|
  klass.singleton_class.prepend(Module.new do
    define_method(:build) do |types:|
      return super(types: types) unless Rec.recording

      Rec.recording = false
      begin
        result = super(types: types)
      ensure
        Rec.recording = true
      end
      Rec.recording = false
      begin
        Rec.call(tag, types, result)
      ensure
        Rec.recording = true
      end
      throw :limit if LIMIT.positive? && Rec.calls >= LIMIT
      result
    end
  end)
end

Rec.recording = true
catch(:limit) { Steep::Specializations::Runner.new(project).run }
Rec.recording = false
OUT.close
puts "RECORDED #{Rec.calls}"
