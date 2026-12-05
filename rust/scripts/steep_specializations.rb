# Writes the `Specializations::Store` a project loads from
# `sig/generated/.steep_specializations.yml` (and the harvested bodies), each
# type it holds parsed the way a check parses it, in the canonical text
# `specializations_check` compares the Rust store against. The types are
# parsed in the environment of the project's first Steepfile target.
#
# usage: ruby steep_specializations.rb <project dir> <out.txt>
# out.txt, each section in the sidecar's order:
#   M <method key> <argument key> <type>       `methods`, as `return_type` reads one
#   D <method key> <type>                      `declarations`
#   S <method key> <type>…                     `selves`
#   R <site> <type>                            `receivers`, as `receiver_type` reads one
#   E <method key> <argument key> <exit>       `exits`, as `parse_exit` reads one
#   L <class> <ivar> <type>                    `loaded`
#   N <path> <class> <ivar> <type>             `entering`
#   B <site> <method key>…                     the harvested bodies
# A type is `-` where it does not parse, `!` where the canonical text has no
# form for it, or it holds a closed block. A site and a path are relative to
# the project dir.
require "steep"
require_relative "steep_canon"

Dir.chdir(ARGV[0])
OUT = File.open(ARGV[1], "w")

class Probe; include Steep::Drivers::Utils::DriverHelper; attr_accessor :steepfile; def stdout = $stderr; end
project = Probe.new.load_config
target = project.targets.first
loader = Steep::Project::Target.construct_env_loader(options: target.options, project: project)
Steep::Services::FileLoader.new(base_dir: project.base_dir).each_path_in_patterns(target.signature_pattern) { |sig| loader.add(path: project.absolute_path(sig)) }
env = RBS::Environment.from_loader(loader).resolve_type_names
FACTORY = Steep::AST::Types::Factory.new(builder: RBS::DefinitionBuilder.new(env: env))

def q(text) = "\"#{text.to_s.gsub("\\") { "\\\\" }.gsub('"') { "\\\"" }}\""

# A `ClosedProc` renders as the plain proc, without the block that names
# it, which the port does not carry yet: no form for it either.
def closed?(type)
  return true if type.is_a?(Steep::AST::Types::ClosedProc)

  SteepCanon.describe(type)[2].any? { closed?(_1) }
rescue RuntimeError
  false
end

def canon(type)
  return "-" unless type
  return "!" if closed?(type)

  SteepCanon.type(type)
rescue RuntimeError => e
  raise unless e.message.start_with?("unexpected")

  "!"
end

def relative(site) = site.delete_prefix("#{Dir.pwd}/")

def values(hash) = hash.sort_by { |name, _| name.to_s }.map { |name, type| "#{name}=#{canon(type)}" }.join(",")

def exit_canon(exit)
  return "-" unless exit

  classes = exit.classes.sort_by { |name, _| name.to_s }.map { |name, ivars| "#{name}{#{values(ivars)}}" }.join(",")
  params = exit.params.map { |slot, type| "#{slot}=#{canon(type)}" }.join(",")
  "ivars={#{values(exit.ivars)}} classes={#{classes}} params={#{params}} keeps_self=#{exit.keeps_self ? 1 : 0} name_error=#{exit.name_error || "-"}"
end

store = Steep::Specializations.load(Pathname.pwd)
methods = store.instance_variable_get(:@methods)
methods.each do |key, entries|
  entries.each_key { |argument_key| OUT.puts "M #{q(key)} #{q(argument_key)} #{canon(store.return_type(key, argument_key, factory: FACTORY))}" }
end
store.instance_variable_get(:@declarations).each_key do |key|
  OUT.puts "D #{q(key)} #{canon(store.declaration_type(key, factory: FACTORY))}"
end
store.instance_variable_get(:@selves).each_key do |key|
  types = store.selves(key, factory: FACTORY)
  OUT.puts "S #{q(key)} #{types ? types.map { canon(_1) }.join(" ") : "-"}"
end
store.instance_variable_get(:@receivers).each_key do |site|
  OUT.puts "R #{q(relative(site))} #{canon(store.receiver_type(site, factory: FACTORY))}"
end
store.instance_variable_get(:@exits).each do |key, entries|
  entries.each do |argument_key, raw|
    exit = raw.is_a?(Hash) ? store.send(:parse_exit, key, raw, factory: FACTORY) : nil
    OUT.puts "E #{q(key)} #{q(argument_key)} #{exit_canon(exit)}"
  end
end
store.resolve_persisted(FACTORY)
store.loaded.each do |name, ivars|
  ivars.each { |ivar, type| OUT.puts "L #{q(name)} #{ivar} #{canon(type)}" }
end
store.instance_variable_get(:@entering).each do |path, classes|
  classes.each do |name, ivars|
    ivars.each { |ivar, type| OUT.puts "N #{q(relative(path.to_s))} #{q(name)} #{ivar} #{canon(type)}" }
  end
end
store.instance_variable_get(:@bodies).each do |site, keys|
  OUT.puts "B #{q(relative(site))} #{keys.map { q(_1) }.join(" ")}"
end
