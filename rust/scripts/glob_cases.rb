# Writes a tree of files and what `Dir.glob` and
# `File.fnmatch(…, File::FNM_PATHNAME)` match in it, which `glob` is tested
# with.
#
# usage: ruby glob_cases.rb <crates/steep-check/src/glob_cases.txt>
# lines, tab separated:
#   P <path>                        a file
#   L <path> <target>               a symbolic link
#   F <pattern> <path> <matches>    `File.fnmatch`
#   G <pattern> <path>...           `Dir.glob`
require "tmpdir"
require "fileutils"

FILES = %w[
  a.rb a/x.rb a/b/c.rb a/b/c.rbs a/b.rb a-b/z.rb a.b/z.rb ab.rb b/x.html.erb b/_p.html.erb b/.hidden/x.rb b/.dot.rb .top.rb
  app/models/user.rb app/models/user/name.rb app/views/users/show.html.erb app/views/pwa/x.erb app/views/pwa/deep/y.erb
  packs/one/app/m.rb packs/two/app/m.rb packs/two/lib/n.rb sig/a.rbs sig/_private/b.rbs é/ü.rb [x]/y.rb {z}/w.rb
].freeze
LINKS = { "linked" => "a", "a/up" => "../b", "broken.rb" => "missing", "file_link.rb" => "a.rb" }.freeze
PATTERNS = %w[
  a app app/ ./app a/../b . .. a.rb missing missing/* * */ ** **/* **/*.rb a/**/*.rb a/** a/**/ **/b **/b/*.rb **/**/*.rb a/**/b/**/*.rb
  *.rb a* a?b a[.-]b a[!.]b a[^-]b [a-b].rb [ab]/x* [a [] []a] \\[x\\]/*.rb \\{z\\}/*.rb {a,b} {a,b}/*.rb {a,a} {b,a}/** a{,.rb} a{.rb,/{x,b}.rb} {a {a,b
  packs/*/app packs/*/app/**/*.rb app/views/**/*.erb app/views/**/*.html.erb app/views/pwa/** .*.rb b/.*/*.rb **/.*.rb linked linked/*.rb linked/**/*.rb */up/*
  broken.rb file_link.rb é é/* ? ?/* *é* **/ü.rb a/b/ a.rb/ **.rb a**/x.rb sig sig/**/*.rbs \\a.rb a/\\*.rb
].freeze
MADE = ["**/", "*", "?", "a", "b", ".", "/", "app", ".rb", "[ab]", "[!a]", "x", "models/", "a/", "**"].freeze

Dir.mktmpdir do |base|
  FILES.each do |path|
    FileUtils.mkdir_p(File.dirname(File.join(base, path)))
    File.write(File.join(base, path), "")
  end
  LINKS.each { |path, to| File.symlink(to, File.join(base, path)) }

  random = Random.new(1)
  made = Array.new(150) { Array.new(random.rand(2..5)) { MADE[random.rand(MADE.size)] }.join }
  made = made.uniq.reject { _1.start_with?("/") || _1.include?("..") || _1.include?("//") || _1 == "**/" }
  lines = FILES.map { ["P", _1] } + LINKS.map { |path, to| ["L", path, to] }
  names = FILES + %w[a app a/.x/y.rb .a/b.rb a/b/c]
  [*PATTERNS, *made].uniq.each do |pattern|
    lines << ["G", pattern, *Dir.glob(pattern, base: base)]
    names.each { |name| lines << ["F", pattern, name, File.fnmatch(pattern, name, File::FNM_PATHNAME)] }
  end
  File.write(ARGV.fetch(0), lines.map { "#{_1.join("\t")}\n" }.join)
end
