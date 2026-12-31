# Compares what the extension answers of the project in the current directory
# with what `expected/` has: the type of every expression, the diagnostics, the
# language server's answers and the inferred sidecars.
#
# usage: bundle exec ruby expectations.rb
#   UPDATE_EXPECTATIONS=1  writes the files instead
#   CHECKER=ruby           asks the Ruby checker
require_relative "answers"
require_relative "asked_positions"
require "digest"

EXPECTED = Pathname.pwd + "expected"
POSITIONS_PER_FILE = 20

# After an edit, only the files whose answers are not those they had before any.
def checks(service, changes)
  sources, signatures = changes.partition { |path, _| path.extname != ".rbs" }.map(&:to_h)
  first = answers(service, signatures)
  lines = checked_lines("as it is", first)

  service.update(changes: sources.to_h { |path, (change)| [path, [Steep::Services::ContentChange.string("\n#{change.text}")]] })
  lines += checked_lines("unsaved edits", answers(service, signatures))
  service.update(changes: sources)

  path, content = signatures.first
  (path ? EDITS : {}).each do |label, added|
    service.update(changes: { path => [Steep::Services::ContentChange.string("#{content.first.text}\n#{added}")] })
    lines += checked_lines(label, answers(service, signatures).reject { |key, found| first[key] == found })
  end
  lines
end

# Most of a completion is the core library's, so what is written out of it are the
# items the project names. The digest is of every item, with its documentation.
def completion_text(items, names)
  return items.inspect unless items.is_a?(Array)

  own = items.map { JSON.parse(_1) }.select { names.include?(_1["label"]) }
  own = own.map { [_1["label"], _1.dig("labelDetails", "description")].compact.join(" ") }
  "#{items.size} items #{Digest::SHA256.hexdigest(items.join("\n"))[0, 12]} #{own.inspect}"
end

def request_text(request, found, names)
  "#{request} #{%i[completion typed_dot].include?(request) ? completion_text(found, names) : found.inspect}"
end

def typed_dot(asked, path, line, column)
  text = asked.service.source_files.fetch(path).content
  lines = text.lines
  lines[line - 1] = lines[line - 1].dup.insert(column, ".")
  edit(asked.service, path, lines.join)
  asked.completion_at(path, line, column + 1)
ensure
  edit(asked.service, path, text)
end

def edit(service, path, text) = service.update(changes: { path => [Steep::Services::ContentChange.string(text)] })

def positions_asked(changes)
  asked = Asked.new(service(SERVICE))
  asked.service.update(changes: changes)
  names = changes.values.flat_map { |(change)| change.text.scan(/[@$]*\w+[?!]?/) }.to_set
  random = Random.new(1)
  changes.keys.sort.flat_map do |path|
    next [] unless asked.service.project.target_for_source_path(path) && path.extname == ".rb"

    text = changes[path].first.text
    source = parsed(path, text) or next []
    positions(source).sample(POSITIONS_PER_FILE, random: random).sort.flat_map do |line, column|
      answers = { **asked.at(path, line, column), typed_dot: typed_dot(asked, path, line, column) }
      section("#{path}:#{line}:#{column}", answers.map { |request, found| request_text(request, found, names) })
    end
  end
end

def sidecars
  Dir.mktmpdir do |tmp|
    copy = Pathname(tmp).realpath + "project"
    FileUtils.cp_r(".", copy)
    ["from its sidecars", "from the ones written"].flat_map do |label|
      infer(INFERENCE, copy).compact.flat_map do |name, found|
        section("#{label}: #{name}", found.is_a?(String) ? found.gsub(copy.to_s, ".").lines(chomp: true) : found.map { |key, value| "#{key} #{value.inspect}" })
      end
    end
  end
end

service = service(SERVICE)
changes = load_changes(service.project)
service.update(changes: changes)
found = { "types" => types(service), "checks" => checks(service, changes), "positions" => positions_asked(changes), "sidecars" => sidecars }

different = found.reject do |name, lines|
  path = EXPECTED + "#{name}.txt"
  text = lines.map { "#{portable(_1)}\n" }.join
  if ENV["UPDATE_EXPECTATIONS"]
    path.dirname.mkpath
    path.write(text)
  end
  expected = path.file? ? comparable(path.read) : ""
  next true if expected == comparable(text)

  puts difference(name, expected, comparable(text)).first(Integer(ENV.fetch("SHOWN", "60")))
  false
end
puts "#{Pathname.pwd.basename}: #{found.map { |name, lines| "#{name}=#{lines.size}" }.join(" ")} different=#{different.keys}"
exit 1 if different.any?
