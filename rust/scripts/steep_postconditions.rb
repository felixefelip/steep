# Writes the `Postconditions::Store` a project loads from its
# `sig/**/.steep_postconditions.yml` sidecars, in the canonical text
# `postconditions_check` compares the Rust store against.
#
# usage: ruby steep_postconditions.rb <project dir> <out.txt>
# out.txt:
#   S <path>                                     each sidecar, in load order
#   P <class> <method> wt= wf= u= mw= ri= cr= ccr= rb=   each entry
#   F <class> <method> sm= c= i=                 method entry facts
#   A <class> <method> <param> <pattern> c= i=   argument entry facts
#   U <key> / C <key>                            unreached / conditional definitions
#   W <class> <ivar> [<methods>]                 `may_write_methods`
$LOAD_PATH.unshift File.expand_path("../../lib", __dir__)
require "steep/ruby_checker"

Dir.chdir(ARGV[0])
OUT = File.open(ARGV[1], "w")

def q(text) = "\"#{text.to_s.gsub("\\") { "\\\\" }.gsub('"') { "\\\"" }}\""
def typed(hash) = "{#{hash.map { |k, v| "#{q(k)}:#{q(v)}" }.join(",")}}"
def facts(hash) = "{#{hash.map { |k, v| "#{q(k)}:#{v ? q(v.to_s) : "-"}" }.join(",")}}"
def gates(hash) = "{#{hash.map { |k, v| "#{q(k)}:#{q(v[:gate_ivar])}:#{q(v[:type_string])}" }.join(",")}}"

def branch(b)
  return "-" unless b

  via = b.via_receivers.map { |v| "#{q(v.through_string)}>#{q(v.as_type_string)}" }.join(",")
  params = b.param_establishes_type_strings.map { |i, attrs| "#{i}#{typed(attrs)}" }.join(",")
  self_type = b.self_type_string.is_a?(String) ? q(b.self_type_string) : "-"
  "(self=#{self_type} via=[#{via}] ivars=#{typed(b.ivar_type_strings)} drops=[#{b.drops_type_strings.map { q(_1) }.join(",")}] " \
    "ret=[#{b.returns_establishes.map { q(_1) }.join(",")}] consts=#{typed(b.const_establishes_type_strings)} params=[#{params}])"
end

# The type strings as written, which `Entry` keeps only parsed.
module KeepTypeStrings
  def parse_conditional_returns(raw, source:) = keep(super, raw)
  def parse_conditional_const_returns(raw, source:) = keep(super, raw)

  def keep(parsed, raw)
    parsed.to_h { |name, spec| [name, spec.merge(type_string: raw.to_h.transform_keys(&:to_s)[name.to_s]["type"])] }
  end
end
Steep::Postconditions::Entry.singleton_class.prepend(KeepTypeStrings)

# `RBS::Types` print in the canon as the string they were parsed from.
module KeepFactStrings
  def parse_fact_types(raw, symbol_keys:)
    parsed = super
    parsed.to_h { |key, type| [key, type && raw.to_h.find { |k, _| k.to_s == key.to_s }&.last] }
  end
end
Steep::Postconditions::Store.singleton_class.prepend(KeepFactStrings)

Dir.glob(Steep::Postconditions::DEFAULT_SIDECAR_GLOB).sort.each { OUT.puts "S #{_1}" }
store = Steep::Postconditions.load(Pathname.pwd)

store.entries.each_value do |e|
  OUT.puts "P #{q(e.class_name)} #{q(e.method_name)} wt=#{branch(e.when_true)} wf=#{branch(e.when_false)} u=#{branch(e.unconditional)} " \
           "mw=[#{e.may_write_ivars.map { q(_1) }.join(",")}] ri=#{e.returns_ivar ? q(e.returns_ivar) : "-"} " \
           "cr=#{gates(e.conditional_returns)} ccr=#{gates(e.conditional_const_returns)} rb=#{e.runs_block ? 1 : 0}"
end
store.method_entry_facts.each do |(klass, method), f|
  OUT.puts "F #{q(klass)} #{q(method)} sm=#{facts(f[:self_methods])} c=#{facts(f[:consts])} i=#{facts(f[:ivars])}"
end
store.argument_entry_facts.each do |(klass, method), rows|
  rows.each { |r| OUT.puts "A #{q(klass)} #{q(method)} #{q(r[:param_name])} #{q(r[:pattern])} c=#{facts(r[:consts])} i=#{facts(r[:ivars])}" }
end
store.unreached_definitions.sort.each { OUT.puts "U #{q(_1)}" }
store.conditional_definitions.sort.each { OUT.puts "C #{q(_1)}" }
index = Hash.new { |h, k| h[k] = Hash.new { |hh, kk| hh[kk] = Set[] } }
store.entries.each_value { |e| e.may_write_ivars.each { |i| index[e.class_name][i] << e.method_name } }
index.sort.each do |klass, ivars|
  ivars.sort.each { |ivar, methods| OUT.puts "W #{q(klass)} #{q(ivar)} [#{methods.map(&:to_s).sort.map { q(_1) }.join(",")}]" }
end
