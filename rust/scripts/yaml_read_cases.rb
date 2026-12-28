# Writes what `YAML.safe_load(document, aliases: true)` answers for each
# document `yaml_read` is tested with.
#
# usage: ruby yaml_read_cases.rb <crates/steep-check/src/yaml_read_cases.txt>
require "yaml"

SCALARS = %w[
  a abc ~ null Null NULL nullo yes Yes no NO on off true false True tRue y n Y N
  0 1 -1 +1 007 08 010 0b101 -0b11 0x1f 0xFF 0xg 1_000 1,000 1__0 1_ 1, 0_1 12345678901 -0
  1.5 -1.5 +1.5 .5 -.5 1. . -. +. 1e5 1.0e+5 1.0e5 1.5e-10 1.0e+16 123456789012345678.0 0.0001 0.00001 -0.0 1_0.5 1,0.5
  .inf -.inf +.inf .INF .nan .NaN .foo ..
  12:30 1:2 1:2:3 -1:30 12:60 1:2:3:4 12:30.5 1:2:3.25 1:2.
  2020-01-02 2020-13-01 2020-02-30 2020-1-2 2020-01-02T03:04:05Z 2020-01-0 2021-02-29 2020-02-29
  :a :"a" : :: ::Foo Foo::Bar a:b
  Integer? String[] (Integer|String) @ivar_ $x é é1 1é - -a --a -1a 1a 1-2 = == <=> <1 ?a a? [] {} [a,1] {a:\ 1}
]
SCALARS.push("1 2", "a b", "2020-01-02 03:04:05", "2020-01-02 03:04:05 +0900", "(::Integer | nil)", "'1'", "\"1\"", "'yes'", "\"\\n\"", "'it''s'", "''")

DOCUMENTS = [
  "", "\n", "# only a comment\n", "---\n", "--- a\n--- b\n", "a\n...\nb: [\n", "a: [", "a: b: c", "\ta: 1", "\"", "%YAML 1.1\n---\na: 1",
  "a: 1\nb: 2\na: 3", "1: a\n1.5: b\ntrue: c\nnull: d\n[1, 2]: e",
  "a: &x\n  b: 1\nc: *x", "- &x 1\n- *x\n- &x 2\n- *x", "a: *missing",
  "base: &b {x: 1, y: 2}\nd:\n  <<: *b\n  y: 3", "d:\n  y: 3\n  <<: {x: 1, y: 2}", "d:\n  z: 0\n  <<: [{x: 1}, {x: 2, y: 3}]",
  "<<: 1", "<<: [1]", "\"<<\": {a: 1}", "!!str <<: {a: 1}",
  "a: |\n  x\n  y\nb: >\n  x\n  y\n\n  z\nc: |-\n  x\nd: |+\n  x\n\n", "a: x\n  y", "a: 1\n  2", "- - 1\n  - 2\n- - 3", "a:\n- 1\n- b: 2\n  c: 3", "? a\n: b\n? c",
  "!!str 1", "!str 1", "a: !!str yes", "a:", "- ", "- ~\n-", "é: ü", "a: \"\\u00e9\\x41\"", "a: 'x'  # comment", "a: x#y", "a: \xFF"
].freeze

def refused = "refused"

def inspect_value(value)
  case value
  when Hash then "{#{value.map { |k, v| "#{inspect_value(k)} => #{inspect_value(v)}" }.join(", ")}}"
  when Array then "[#{value.map { inspect_value(_1) }.join(", ")}]"
  else value.inspect
  end
end

out = [*SCALARS, *SCALARS.map { "k: #{_1}" }, *DOCUMENTS].uniq.select(&:valid_encoding?).map do |document|
  answer = begin
    inspect_value(YAML.safe_load(document, aliases: true))
  rescue Psych::Exception
    refused
  end
  "#{document}\n----\n#{answer}\n====\n"
end
File.write(ARGV.fetch(0), out.join)
