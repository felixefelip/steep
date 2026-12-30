# Writes the severity each template of `Steep::Diagnostic::Ruby` gives each
# diagnostic, which the Rust port embeds
# (`crates/steep-check/src/project/diagnostic_templates.txt`).
#
# usage: bundle exec ruby rust/scripts/diagnostic_templates.rb <out.txt>
# lines: the templates' names, then `<diagnostic> <severity>...`, one severity
# per template, `-` where the diagnostic is not reported.
$LOAD_PATH.unshift File.expand_path("../../lib", __dir__)
require "steep/ruby_checker"

TEMPLATES = %i[all_error default strict lenient silent].freeze

lines = Steep::Diagnostic::Ruby::ALL.sort_by(&:name).map do |klass|
  severities = TEMPLATES.map { Steep::Diagnostic::Ruby.public_send(_1).fetch(klass) || "-" }
  [klass.name.split("::").last, *severities].join(" ")
end
File.write(ARGV.fetch(0), "#{[TEMPLATES.join(" "), *lines].join("\n")}\n")
