class Tag
  def initialize(tag)
    @tag = tag
  end

  def self_and_parents
    [self].concat([])
  end
end

class Chain
  attr_reader :defaults

  def self.instance
    @instance ||= new
  end

  def initialize
    @map = {}
    @words = []
    @defaults = []
    compute(:en)
  end

  def [](tag)
    compute(tag)
  end

  def compute(tags, include_defaults = true, exclude = [])
    result = []
    Array(tags).each do |tag|
      tags = [tag].map! { |t| t.to_sym } - exclude
      result += tags
      tags.each { |_tag| result += compute(@map[_tag], false, exclude + result) if @map[_tag] }
    end
    result.push(*defaults) if include_defaults
    result.uniq!
    result.compact!
    result
  end

  def add(words)
    @words += words.map { |word| word.to_s }
  end
end

Chain.instance[:en]
Chain.instance.add([:a])
Tag.new(:en).self_and_parents

class Node
  def self.inherited(subclass)
    super
    subclass.instance_variable_set(:@zeta, 1)
    subclass.instance_variable_set(:@alpha, 2)
  end
end

class Leaf < Node
end

class Entry
  def initialize
    @name = :entry
  end
end

class Registry
  def self.add(name)
    entry = Entry.new
    held = { tags: Entry.new }
    keep(held.except(name).merge!(name => entry))
  end

  def self.keep(value) = value
end

Registry.add(:tags)
