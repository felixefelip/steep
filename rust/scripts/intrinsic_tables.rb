# Writes the intrinsic tables the Rust port embeds
# (`crates/steep-check/src/intrinsic_tables.txt`), as the fork's Ruby
# declares them.
#
# usage: bundle exec ruby rust/scripts/intrinsic_tables.rb <out.txt>
# out.txt:
#   T <table>                       `Project::LiteralMethodRegistry::TABLES`
#   W <key>                         each key the table watches
#   O <key>                         each key of its `ENTRIES`
#   M <core class> <key>            its `method_keys_for` each of `CORE_CLASSES`
#   X <key> <dependency>            an entry's `depends_on`
#   A <key> <arity> [module_function]  each `LiteralIntrinsics::ENTRIES`
#   D <name>                        `ReflectionIntrinsics.dispatched_names`
#   E <name>                        `ElementReads::NAMES`
#   R <name>                        `ElementReads::RECEIVER_NAMES`
$LOAD_PATH.unshift File.expand_path("../../lib", __dir__)
require "steep/ruby_checker"

registry = Steep::Project::LiteralMethodRegistry
lines = registry::TABLES.flat_map do |table|
  owned = registry::CORE_CLASSES.sort.flat_map { |owner| table.method_keys_for(owner).sort.map { |key| "M #{owner} #{key}" } }
  dependencies = table::ENTRIES.sort.flat_map do |key, entry|
    ((entry.depends_on if entry.respond_to?(:depends_on)) || []).map { |dependency| "X #{key} #{dependency}" }
  end
  ["T #{table.name}", *table.watched_keys.sort.map { "W #{_1}" }, *table::ENTRIES.keys.sort.map { "O #{_1}" }, *owned, *dependencies]
end
Steep::LiteralIntrinsics::ENTRIES.sort.each do |key, entry|
  lines << ["A", key, entry.arity.inspect, ("module_function" if entry.module_function)].compact.join(" ")
end
lines.concat(Steep::ReflectionIntrinsics.dispatched_names.sort.map { "D #{_1}" })
lines.concat(Steep::ElementReads::NAMES.sort.map { "E #{_1}" })
lines.concat(Steep::ElementReads::RECEIVER_NAMES.sort.map { "R #{_1}" })
File.write(ARGV.fetch(0), lines.join("\n") << "\n")
