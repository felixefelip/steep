class Words
  def initialize
    @list = ["fish"]
  end

  def match?(word)
    @list.include?(word)
  end

  def add(word)
    @list = @list + [word]
  end
end

class Rules
  attr_reader :words

  def initialize
    @words = Words.new
  end

  def clear
    @words = Words.new
  end
end

class Speller
  def self.countable?(word)
    rules = Rules.new
    !rules.words.match?(word)
  end
end

Speller.countable?("fish")
Rules.new.clear
Words.new.add("sheep")
