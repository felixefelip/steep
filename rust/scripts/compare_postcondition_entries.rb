# Compares what `steep_postcondition_entries.rb` records with what
# `steep_check` writes with `POSTCONDITION_ENTRIES`: the same files, in the
# same order, each with the same lines. A file's entries (`E`) are compared
# as a set, since the order `AttrWriterInferrer` adds its own follows each
# definition's method table; its other lines in order.
#
# usage: ruby compare_postcondition_entries.rb <ruby.txt> <rust.txt>
def blocks(path)
  File.readlines(path, chomp: true).slice_before { _1.start_with?("S ") }.map do |head, *lines|
    entries, others = lines.partition { _1.start_with?("E ") }
    [head, entries.sort + others]
  end
end

ruby = blocks(ARGV[0])
rust = blocks(ARGV[1])
mismatches = 0
[ruby.size, rust.size].max.times do |index|
  (ruby_head, ruby_entries), (rust_head, rust_entries) = ruby[index], rust[index]
  if ruby_head != rust_head
    puts "file #{index}: ruby #{ruby_head.inspect}, rust #{rust_head.inspect}"
    mismatches += 1
    next
  end
  next if ruby_entries == rust_entries

  mismatches += 1
  puts ruby_head
  (ruby_entries - rust_entries).each { puts "  < #{_1}" }
  (rust_entries - ruby_entries).each { puts "  > #{_1}" }
end
counts = ruby.flat_map { _2 }.map { _1[0] }.tally.sort.map { |kind, count| "#{kind}=#{count}" }.join(" ")
puts "files=#{ruby.size} #{counts} mismatches=#{mismatches}"
exit(mismatches.zero? ? 0 : 1)
