class Memo
  class Rules
    attr_reader :items

    def initialize
      @items = []
    end

    def add(item)
      @items.push(item)
    end
  end

  def self.rules
    @rules ||= Rules.new
  end

  rules.add(:a)

  def self.first
    rules.items.first
  end
end
