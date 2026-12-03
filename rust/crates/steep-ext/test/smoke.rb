# Loads the extension and checks it against what RBS's parser found in each
# file `scripts/parse_summary.rb` listed.
#
# usage: ruby smoke.rb <path to the built steep_ext.so> <summary.tsv>
require ARGV[0]

checked = mismatches = 0
File.foreach(ARGV[1], chomp: true) do |line|
  path, expected = line.split("\t", 2)
  checked += 1
  got = SteepRust.parse_summary(File.read(path, encoding: "UTF-8"))
  next if got == expected.to_s

  mismatches += 1
  warn "mismatch #{path}\n  got      #{got}\n  expected #{expected}" if mismatches <= 5
end
puts "checked=#{checked} mismatches=#{mismatches} resolve_type_names(\"# resolve-type-names: false\\n\")=#{SteepRust.resolve_type_names("# resolve-type-names: false\n").inspect}"
exit 1 unless mismatches.zero?
