# Writes the contracts sidecar `Contracts::Runner` infers for a project,
# where `steep_check` writes its own with `CONTRACTS_SIDECAR`: nothing where
# `Runner#write` would delete it.
#
# usage: ruby steep_contracts.rb <project dir> <sidecar.yml>
# Run with the project's own bundle and this repository's `lib` first on
# the load path, as `steep check` would run there.
require "steep/ruby_checker"

Dir.chdir(ARGV[0])
class Probe; include Steep::Drivers::Utils::DriverHelper; attr_accessor :steepfile; def stdout = $stderr; end
project = Probe.new.load_config
out = Pathname(ARGV[1]).expand_path

runner = Steep::Contracts::Runner.new(project)
contracts = runner.run
runner.define_singleton_method(:output_path) { out }
runner.write(contracts)
