class Words
  def self.parts(name)
    result = []
    name.scan(/::|$/) { result << "#{$`}::Comment" }
    result
  end

  def self.pairs(word)
    result = []
    word.scan(/(\w)(\d)/) { |pair| result << "#{$1}#{$2}#{$&}#{$'}" }
    result
  end
end

Words.parts("Example::Post")
Words.pairs("a1b2")
