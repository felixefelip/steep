class Options
  attr_reader :options

  def initialize(options)
    @options = options
  end

  def mark(value)
    @options[:marked] = value
  end
end

class Marks
  def self.through = Options.new({ through: :taggings }).mark(true)
  def self.plain = Options.new({}).mark(:yes)
end
