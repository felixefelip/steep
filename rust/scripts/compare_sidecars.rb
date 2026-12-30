# Infers the sidecars of the project in the current directory with the Ruby
# Runners and with the extension, each in a copy of it, and compares what they
# write and what `steep check` prints of it: from the sidecars the project has,
# and then from the ones the first run wrote.
#
# usage: bundle exec ruby compare_sidecars.rb
require "steep/ruby_checker"
require "tmpdir"
require_relative "ruby_inference"

Steep.logger.level = Logger::UNKNOWN

SIDECARS = Steep::Services::SidecarInference.constants.grep(/_PATH\z/).map { Steep::Services::SidecarInference.const_get(_1) }

# The order the methods are found in says nothing.
def sorted(found)
  found.is_a?(Hash) ? found.to_h { |key, value| [key, value.is_a?(String) ? value : value.sort] }.sort : found
end

def infer(inference, dir)
  project = Steep::Project.new(steepfile_path: dir + "Steepfile")
  Steep::Project::DSL.parse(project, project.steepfile_path.read, filename: "Steepfile")
  answers = [[:postconditions], %i[contracts specializations]].flat_map { |kinds| kinds.zip(inference.new(project).run(*kinds)) }
  written = SIDECARS.to_h { |path| [path.to_s, (dir + path).file? ? (dir + path).read : nil] }
  printed = answers.to_h do |kind, answer|
    found = answer.is_a?(Exception) ? "failed" : answer.found.to_h
    ["found by #{kind}", sorted(found)]
  end
  written.merge(printed)
end

ruby = Class.new(Steep::Services::SidecarInference) { prepend RubyInference }
failed = false

# Both run under one path, which the sidecars name blocks by.
Dir.mktmpdir do |tmp|
  tmp = Pathname(tmp).realpath
  project = tmp + "project"
  copies = { ruby => tmp + "ruby", Steep::Services::SidecarInference => tmp + "extension" }
  copies.each_value { FileUtils.cp_r(".", _1) }

  ["from its sidecars", "from the ones written"].each do |label|
    expected, got = copies.map do |inference, copy|
      copy.rename(project)
      infer(inference, project).tap { project.rename(copy) }
    end
    different = expected.keys.reject { expected[_1] == got[_1] }
    puts "#{label}: written=#{expected.values.first(SIDECARS.size).compact.size} different=#{different.size}"
    different.each do |name|
      failed = true
      puts "  #{name}"
      puts "    ruby      #{expected[name].inspect[0, 2000]}"
      puts "    extension #{got[name].inspect[0, 2000]}"
    end
  end
end

exit 1 if failed
