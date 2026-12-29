# Asks the language server about positions of every source of the project in
# the current directory, through the Ruby checker and through the extension,
# and compares the answers: hover, completion, signature help and the "go to"
# requests, at the names a source has, within its parentheses, and after a `.`
# typed there.
#
# usage: bundle exec ruby compare_positions.rb [positions per file] [seed]
require "steep"
require "json"

# The Ruby checker with every sidecar the extension reads: the completion
# provider reads only some on its own.
class RubyService < SimpleDelegator
  def extension_cursor(target:, path:, subtyping:)
    ->(text, line:, column:) do
      Steep::Source.parse(text, path: path, factory: subtyping.factory)
      Steep::Services::HoverProvider::Ruby.new(service: __getobj__).typecheck(target, path: path, content: text, line: line, column: column) or raise "not checked"
    end
  end
end

class Asked
  Worker = Steep::Server::InteractionWorker

  attr_reader :seconds, :service

  def initialize(extension)
    project = Steep::Project.new(steepfile_path: Pathname.pwd + "Steepfile")
    Steep::Project::DSL.parse(project, project.steepfile_path.read, filename: "Steepfile")
    @worker = Worker.new(project: project, reader: nil, writer: nil)
    unless extension
      ruby = Steep::Services::TypeCheckService.new(project: project, extension_checker: nil)
      @worker.instance_variable_set(:@service, ruby)
    end
    @service = @worker.service
    @completing = extension ? @worker : Worker.new(project: project, reader: nil, writer: nil)
    @completing.instance_variable_set(:@service, RubyService.new(@service)) unless extension
    @goto = Steep::Services::GotoService.new(type_check: @service, assignment: Steep::Services::PathAssignment.all)
    @seconds = Hash.new(0.0)
  end

  def completion_at(path, line, column)
    timed(:completion) do
      list = @completing.process_completion(Worker::CompletionJob.new(id: 0, path: path, line: line, column: column, trigger: nil))
      list&.attributes&.fetch(:items)&.map { written(_1) }&.sort
    end
  end

  def at(path, line, column)
    absolute = @service.project.absolute_path(path)
    goto = %i[definition implementation type_definition].to_h do |request|
      [request, timed(request) { @goto.public_send(request, path: absolute, line: line, column: column).map { place(_1) }.sort }]
    end
    {
      hover: timed(:hover) { written(@worker.process_hover(Worker::HoverJob.new(id: 0, path: path, line: line, column: column))) },
      completion: completion_at(path, line, column),
      signature: timed(:signature) { written(@worker.process_signature_help(Worker::SignatureHelpJob.new(id: 0, path: path, line: line, column: column))) },
      **goto
    }
  end

  private

  def timed(request)
    started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    yield
  rescue StandardError => error
    raise if error.is_a?(NameError)

    "#{error.class}: #{error.message.lines.first}"
  ensure
    @seconds[request] += Process.clock_gettime(Process::CLOCK_MONOTONIC) - started
  end

  # A fresh type variable is numbered by how many the process made before it,
  # a class's type parameters keep their variance in Ruby's `new`, and the
  # extension orders a record by its keys.
  def written(answer)
    JSON.generate(answer)
      .gsub(/(?<=[A-Z0-9)])\(\d+\)/, "")
      .gsub(/\b(?:unchecked )?(?:out|in) (?=[A-Z])/, "")
      .then { by_key(_1) }
  end

  RECORD = /\{ (?<fields>\??\w+: (?:[^{}]|(?<nested>\{(?:[^{}]|\g<nested>)*\}))*) \}/

  # Each record's fields, and those of the records in it, in the order of their keys.
  def by_key(text)
    text.gsub(RECORD) { "{ #{by_key(Regexp.last_match[:fields]).split(/, (?=\??\w+: )/).sort.join(", ")} }" }
  end

  def place(location)
    buffer = location.is_a?(RBS::Location) ? location.buffer.name : location.source_buffer.name
    "#{buffer}:#{location.as_lsp_range}"
  end
end

def each_node(node, &block)
  yield node
  node.children.each { each_node(_1, &block) if _1.is_a?(Parser::AST::Node) }
end

def positions(source)
  found = []
  each_node(source) do |node|
    map = node.location or next
    %i[name selector].each { |part| found.push(map.public_send(part)&.begin, map.public_send(part)&.end) if map.respond_to?(part) }
    found << map.expression&.end if %i[const lvar ivar self].include?(node.type)
    found.push(map.expression&.begin, map.end&.begin) if %i[begin end].all? { map.respond_to?(_1) } && map.begin
    found << map.begin.end if %i[send csend].include?(node.type) && map.begin
  end
  found.compact.map { [_1.line, _1.column] }.uniq
end

def parsed(path, text)
  Steep::Source.new_parser.parse(Parser::Source::Buffer.new(path.to_s, 1, source: text))
rescue Parser::SyntaxError
  nil
end

# `text` from a little before where it stops being `other`.
def around(text, other)
  text, other = text.to_s, other.to_s
  from = text.each_char.with_index.find { |char, index| other[index] != char }&.last || text.size
  text[[from - 200, 0].max, 400]
end

def difference(ruby, extension)
  return "  ruby      #{around(ruby, extension)}\n  extension #{around(extension, ruby)}" unless ruby.is_a?(Array) && extension.is_a?(Array)

  "  only ruby      #{(ruby - extension).first(3).join("\n    ")[0, 900]}\n  only extension #{(extension - ruby).first(3).join("\n    ")[0, 900]}"
end

per_file = Integer(ARGV[0] || 20)
random = Random.new(Integer(ARGV[1] || 1))
ruby, extension = Asked.new(false), Asked.new(true)
project = ruby.service.project
loader = Steep::Services::FileLoader.new(base_dir: project.base_dir)
changes = project.targets.each_with_object({}) do |target, all|
  loader.each_path_in_target(target) { |path| all[path] ||= [Steep::Services::ContentChange.string(project.absolute_path(path).read)] }
end
[ruby, extension].each { _1.service.update(changes: changes) }

asked = Hash.new(0)
different = Hash.new(0)
compare = lambda do |path, line, column, request, answers|
  asked[request] += 1
  return if answers[0] == answers[1]

  different[request] += 1
  puts "#{request} #{path}:#{line}:#{column}", difference(*answers) if different[request] <= Integer(ENV.fetch("SHOWN", "20"))
end

changes.each_key do |path|
  next unless project.target_for_source_path(path) && path.extname == ".rb"

  text = changes[path].first.text
  node = parsed(path, text) or next
  positions(node).sample(per_file, random: random).each do |line, column|
    answers = [ruby, extension].map { _1.at(path, line, column) }
    answers[0].each_key { |request| compare.(path, line, column, request, answers.map { _1[request] }) }

    lines = text.lines
    lines[line - 1] = lines[line - 1].dup.insert(column, ".")
    [ruby, extension].each { _1.service.source_files[path] = _1.service.source_files[path].update_content(lines.join) }
    compare.(path, line, column + 1, :typed_dot, [ruby, extension].map { _1.completion_at(path, line, column + 1) })
    [ruby, extension].each { _1.service.source_files[path] = _1.service.source_files[path].update_content(text) }
  end
end

asked.each { |request, count| puts "#{request}: asked=#{count} different=#{different[request]}" }
[["ruby", ruby], ["extension", extension]].each do |name, one|
  puts "#{name}: #{one.seconds.map { |request, seconds| format("%s=%.1fs", request, seconds) }.join(" ")}"
end
exit 1 if different.any?
