# Compares what the extension answers of each small project in `rust/cases/`
# with what it expects: each comes from a test of the Ruby checker, and says
# which.
#
# usage: bundle exec ruby cases.rb [file.yml...]
#   UPDATE_EXPECTATIONS=1  writes the answers instead
#   CHECKER=ruby           asks the Ruby checker
#   ONLY=text              the cases whose name has it
#   JOBS=4                 how many processes answer them
require_relative "answers"
require "etc"
require "json"
require "yaml"

# A project of `files`, and in `expected` its answers. `infer` is the sidecars
# to infer first, each a kind of the inference's, in order.
class Case
  attr_reader :row

  def initialize(row)
    @row = row
  end

  def answer
    Dir.mktmpdir do |tmp|
      dir = Pathname(tmp).realpath
      write(dir)
      lines = Dir.chdir(dir) { [*(inferred(dir) if row["infer"]), *checked] }
      lines.map { "#{portable(_1.to_s.gsub(dir.to_s, "."))}\n" }.join
    end
  rescue StandardError => error
    raise if error.is_a?(NameError)

    "raised #{error.message.lines.first}"
  end

  private

  def write(dir)
    row.fetch("files").each do |path, text|
      (dir + path).dirname.mkpath
      (dir + path).write(text)
    end
  end

  def inferred(dir)
    found = row["infer"].to_h do |kind|
      answer = INFERENCE.new(service(SERVICE).project).run(kind.to_sym).first
      raise answer if answer.is_a?(Exception)

      [kind, sorted(answer.found.to_h)]
    end
    written = SIDECARS.select { (dir + _1).file? }.flat_map { |path| section("wrote #{path}", (dir + path).read.lines(chomp: true)) }
    [*written, *found.flat_map { |kind, all| section("found by #{kind}", all.map { |key, value| "#{key} #{value.inspect}" }) }]
  end

  def checked
    service = service(SERVICE)
    changes = load_changes(service.project)
    service.update(changes: changes)
    signatures = changes.select { |path, _| path.extname == ".rbs" }
    [*section("types", types(service)), *checked_lines("checked", answers(service, signatures))]
  end
end

# Every text of several lines is written as it reads.
def yaml(rows)
  tree = Psych::Visitors::YAMLTree.create(line_width: -1).tap { _1 << rows }.tree
  tree.grep(Psych::Nodes::Scalar).each { |scalar| scalar.style = Psych::Nodes::Scalar::LITERAL if scalar.value.include?("\n") }
  tree.yaml(nil, line_width: -1)
end

# Answers `rows` cases at a time, each slice in a process of its own, `jobs`
# at once.
def answered(rows, jobs)
  Dir.mktmpdir do |dir|
    waiting = rows.each_slice(CASES_AT_ONCE).with_index.to_a
    slices = waiting.size
    running = 0
    until waiting.empty? && running.zero?
      if running < jobs && (slice, index = waiting.shift)
        fork { File.write("#{dir}/#{index}", JSON.generate(slice.map { Case.new(_1).answer })) }
        running += 1
      else
        Process.wait
        abort "a process answering cases failed" unless $?.success?
        running -= 1
      end
    end
    slices.times.flat_map { JSON.parse(File.read("#{dir}/#{_1}")) }
  end
end

def compare(path, row, got)
  expected, got = comparable(row["expected"].to_s), comparable(got)
  return true if expected == got

  puts "#{File.basename(path)} #{row["test"]}", difference("expected", expected, got).first(Integer(ENV.fetch("SHOWN", "40")))
  false
end

CASES_AT_ONCE = 8
paths = ARGV.empty? ? Dir[File.expand_path("../cases/*.yml", __dir__)].sort : ARGV.map { File.expand_path(_1) }
files = paths.to_h { |path| [path, YAML.load_file(path, aliases: true)] }
asked = files.flat_map { |path, rows| rows.map { [path, _1] } }.select { |_, row| row.fetch("test").include?(ENV.fetch("ONLY", "")) }
answers = asked.zip(answered(asked.map(&:last), Integer(ENV.fetch("JOBS", Etc.nprocessors.to_s))))

if ENV["UPDATE_EXPECTATIONS"]
  answers.each { |(_, row), got| row["expected"] = got }
  files.each { |path, rows| File.write(path, yaml(rows)) }
else
  different = answers.count { |(path, row), got| !compare(path, row, got) }
  puts "cases=#{answers.size} different=#{different}"
  exit different.zero?
end
