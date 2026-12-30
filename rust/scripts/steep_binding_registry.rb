# Writes what `Project::ConstructorBindingRegistry.build` holds for a project,
# and what it answers, for `binding_registry_check` to compare. The registry
# is built with the postconditions store empty, as every other store is.
#
# usage: ruby steep_binding_registry.rb <project dir> <out.txt>
# out.txt:
#   E <site> / N <name> / R <name>   as `steep_binding_scans.rb` writes them
#   F <path>                         each source it ingests, in order
#   T <table> <canonical>            each table after `build`
#   A <query> <canonical>            each answer, in the order asked
#   T calls <canonical>              `@calls` once every query was asked
# The canonical text is `steep_binding_scans.rb`'s. `owners_of` and
# `cvar_writes_of` are sorted: their order is the one the tables were filled
# in, and every caller reads them as sets.
$LOAD_PATH.unshift File.expand_path("../../lib", __dir__)
require "steep/ruby_checker"
require_relative "scan_canon"

Registry = Steep::Project::ConstructorBindingRegistry
EVERY_CALL = Registry::EVERY_CALL
EVERY_BLOCK = Registry::EVERY_BLOCK

Dir.chdir(ARGV[0])
OUT = File.open(ARGV[1], "w")
def w(value) = ScanCanon.write(value)

project = Steep::Project.new(steepfile_path: Pathname("#{Dir.pwd}/Steepfile"))
Steep::Project::DSL.parse(project, File.read("Steepfile"), filename: "Steepfile")
empty = Steep::Postconditions::Store.empty
project.define_singleton_method(:postconditions) { empty }

INGESTED = []
Registry.prepend(Module.new do
  def ingest(path)
    INGESTED << path if path.file? && send(:ruby_source?, path)
    super
  end
end)

registry = Registry.build(project)
project.folded_evals.sort.each { OUT.puts "E #{_1}" }
Steep::ElementReads::NAMES.each { OUT.puts "N #{_1}" }
Steep::ElementReads::RECEIVER_NAMES.each { OUT.puts "R #{_1}" }
INGESTED.each { OUT.puts "F #{Pathname(_1).relative_path_from(Pathname.pwd)}" }

ivar = ->(name) { registry.instance_variable_get(:"@#{name}") }
%w[entries initializers methods singleton_methods conditional_methods aliases class_bodies mixin_bodies declared
   born_hashes born_objects class_body_cvars class_body_ivars constant_literals constant_writes taken_answers
   uses reader_uses instance_uses hooked_instance_uses calls hash_memos forwarded_stores initializing block_calls].each do |table|
  value = ivar.(table)
  value = value.to_h if value.is_a?(Hash)
  OUT.puts "T #{table} #{w(value)}"
end

answer = ->(query, value) { OUT.puts "A #{query} #{w(value)}" }
answer.("keyed_memo_names", registry.keyed_memo_names)
ivar.("declared").sort.each { answer.("inert #{_1}", registry.inert?(_1)) }
ivar.("hash_memos").sort.each do |memo, held|
  answer.("storing_closure #{memo} #{held}", registry.storing_closure(memo, held, reaching: EVERY_CALL, in_place: EVERY_BLOCK))
  answer.("class_body_storing #{memo} #{held}", registry.class_body_storing(memo, held, reaching: EVERY_CALL, in_place: EVERY_BLOCK))
end
registry.send(:born_object_ivars).sort.each do |held|
  answer.("forwarded_storing_closure #{held}", registry.forwarded_storing_closure(held, reaching: EVERY_CALL, in_place: EVERY_BLOCK))
end
method_names = [ivar.("methods"), ivar.("singleton_methods")].flat_map { |table| table.each_value.flat_map(&:keys) }.uniq.sort
method_names.each do |name|
  answer.("owners_of #{name}", registry.owners_of(name).sort_by { |row| ScanCanon.write(row) })
  answer.("initializing #{name}", registry.initializing?(name))
  answer.("replayed_everywhere #{name}", registry.replayed_everywhere?(name))
  answer.("running_closure #{name}", registry.running_closure(name, reaching: EVERY_CALL, in_place: EVERY_BLOCK))
  answer.("may_call #{name}", registry.may_call?(name))
end
answer.("used_names", registry.used_names)
answer.("cvar_writes_of", registry.cvar_writes_of.sort_by { |row| ScanCanon.write(row) })
OUT.puts "T calls #{w(ivar.("calls").to_h)}"
OUT.close
