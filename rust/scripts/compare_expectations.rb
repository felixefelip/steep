# Compares the diagnostics `steep check --save-expectations` saved with the
# ones `steep_check` wrote, and exits non-zero where they differ.
#
# usage: ruby compare_expectations.rb <expectations.yml> <steep_check.tsv>
#   LOOSE=1  drops the numbers of fresh type variables (`U(243)` -> `U(_)`),
#            which are counted across every file a worker checks
require "yaml"

FRESH = /\b([A-Z])\(\d+\)/

def normalize(message) = ENV["LOOSE"] ? message.gsub(FRESH, '\1(_)') : message

check = (YAML.safe_load(File.read(ARGV[0])) || []).flat_map do |entry|
  entry["diagnostics"].map do |d|
    range = d["range"]
    [entry["file"], range["start"]["line"], range["start"]["character"], range["end"]["line"],
     range["end"]["character"], d["severity"], d["code"], normalize(d["message"])]
  end
end

steep_check = File.readlines(ARGV[1], chomp: true).map do |line|
  file, sl, sc, el, ec, severity, code, message = line.split("\t", 8)
  message = message.gsub(/\\(.)/) { _1 == "\\n" ? "\n" : _1[1] }
  [file, sl.to_i, sc.to_i, el.to_i, ec.to_i, severity, code, normalize(message)]
end

missing = check - steep_check
extra = steep_check - check
puts "steep check=#{check.size} steep_check=#{steep_check.size} missing=#{missing.size} extra=#{extra.size}"
missing.each { puts "- #{_1.inspect}" }
extra.each { puts "+ #{_1.inspect}" }
exit(missing.empty? && extra.empty? && check.size == steep_check.size ? 0 : 1)
