# `steep` with its Ruby checker, for the port to be compared with.
#
# usage: bundle exec ruby -I path/to/steep/lib ruby_steep.rb check [options]
require "steep/ruby_checker"
require "steep/cli"
require_relative "ruby_inference"

Steep::Services.send(:remove_const, :TypeCheckService)
Steep::Services::TypeCheckService = Steep::Services::RubyTypeCheckService
Steep::Services::SidecarInference.prepend(RubyInference)
Steep::Services::ExtensionChecker.define_singleton_method(:load_extension) {}

exit Steep::CLI.new(argv: ARGV.dup, stdout: $stdout, stderr: $stderr, stdin: $stdin).run
