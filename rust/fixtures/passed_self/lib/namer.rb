module Namer
  extend self

  def label(term, upper = true)
    string = term.to_s
    module_eval "def touched; end"
    return "plain" if string.match?(/\A[a-z]*\z/)

    "#{string}_label"
  end
end

class Tag
  def title
    Namer.label(self, true)
  end
end

Tag.new.title
