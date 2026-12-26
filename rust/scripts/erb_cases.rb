# Writes what `Steep::Source.extract_ruby_from_erb` answers for each template
# `erb` is tested with.
#
# usage: bundle exec ruby rust/scripts/erb_cases.rb <crates/steep-check/src/erb_cases.txt>
require "herb"

PIECES = [
  "<%", "<%=", "<%==", "<%-", "<%#", "<%%", "<%%=", "<%graphql", "%>", "-%>", "=%>", "%%>", "%", ">", "<", "-", "=", "#", " ", "\n", "\n ", "\r\n", "\r", "\t", "\f",
  "<!--", "-->", "--!>", "</", "<p class=\"a\">", "</p>", "<!DOCTYPE html>", "<?xml", "<![CDATA[", "]]>", "/>", "a", "x:y_z", "é", " ", "日本", "😀", " # note", " foo ", " if a", "'%>'", "@post.title", ";"
].freeze

TEMPLATES = [
  "", "plain", "<%= a %>", "<% a -%>\n<b><%== b %></b>\n", "<%# note %>", "<%# one\n two\nthree %>x", "<% # note %>", "<%#%>", "<%%>", "<%%= a %>", "<%% a %%>",
  "<%graphql\n query { a }\n%>", "<% a", "<%# a", "<%", "<%=", "a <%= b <%= c %>", "<% a %", "<% a -%", "<%= \"%\" %>", "<%# a <% b %>",
  "<% if a %>\n  <p>é <%= b %></p>\n<% end %>\n", "<a href=\"<%= url %>\" <%= 'x' if y %>>z</a>", "<%= a\n  .b(1,\n  2) %>\r\n<i>"
].freeze

random = Random.new(1)
made = Array.new(400) { Array.new(random.rand(1..9)) { PIECES[random.rand(PIECES.size)] }.join }
cases = [*TEMPLATES, *made].uniq.map do |template|
  "#{template}\n----\n#{Herb.extract_ruby(template, semicolons: true, comments: true)}\n====\n"
end
File.binwrite(ARGV.fetch(0), cases.join)
