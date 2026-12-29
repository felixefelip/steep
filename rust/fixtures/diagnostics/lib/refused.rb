class Refused
  attr_reader :held

  define_method(:shout) do |word|
    word.nope
    word.upcase
  end

  define_method(:count) { "three" }

  define_method(:undeclared) { nope }

  singleton_class.define_method(:build) do |name|
    name.nope
    new
  end

  def initialize(held)
    @held = held
  end

  def pair(value)
    return value, value.size if value.size > 3
    return value.size, value
  end

  def listed(values)
    return 0, *values
  end

  def untold(value)
    return value.nope, 1
  end

  def looped(values)
    total = 0
    for value in values
      value.nope
      total += value
      last = value
    end
    last.nope
    value.nope
    total
  end

  def empty_loop(values)
    for value in values
    end
  end

  def keyed(pairs)
    for pair in pairs
      pair[0].nope
      break if pair[1] > 3
      next
    end
  end

  def eachless(value)
    for item in value
      item.nope
    end
  end

  def unknown(value)
    for item in value
      item.nope
    end
  end

  def in_ivar(values)
    for @held in values
      @held.nope
    end
  end

  def destructured(pairs)
    for name, count in pairs
      name.nope
    end
  end

  def itself
    for item in self
      item.nope
    end
  end

  def each
    yield 1
  end

  def helped(values)
    values.each(&method(:show))
    values.map(&other.method(:show)).first.nope
    values.map(&other.method(:two)).first.nope
    values.map(&other.method(:generic)).first.nope
    values.map(&other.method(:absent)).first.nope
    values.each(&"text".method(:center))
  end

  def show(value)
    value.to_s
  end

  def two(left, right)
    left + right
  end

  def generic(value)
    value
  end

  def other
    self
  end

  def lambdas
    # @type var block: ^(Integer) -> String
    first = ->(value, &block) { block.call(value).nope }
    # @type var hinted: ^(Integer) { (Integer) -> String } -> String
    hinted = ->(value, &block) { block.call(value) }
    first.nope
    hinted.call(1) { |number| number.to_s }
  end

  def annotated
    first = lambda do |value, &block|
      # @type var value: Integer
      # @type var block: ^(Integer) -> String
      block.call(value)
    end
    second = lambda do |value, &block|
      # @type var block: (^(Integer) -> String)?
      block&.call(1)
    end
    third = lambda do |&block|
      # @type var block: Integer
      block
    end
    first.nope
    second.nope
    third.nope
  end

  def records
    record = { a: 1, "b" => 2 }
    record.each { |key, value| key.nope }
    record.nope
    symbols = { a: 1, b: 2 }
    symbols.each_value { |value| value.nope }
    symbols[:a].nope
    symbols.delete_if { |_, value| value > 1 }
    symbols[:a].nope
    names = { a: "x" }
    names.each { |_, name| name << "y" }
    names[:a].nope
    named = { a: 1 }
    named.reject! { |_, name| name > 1 }
    named[:a].nope
    kept = { a: 1 }
    kept.any? { |_, _| true }
    kept[:a].nope
    kept.any? { |_, name| name > 1 }
    kept[:a].nope
    changed = { a: 1 }
    changed.map { |_, name| name.nope }
    changed[:a].nope
    names.default_proc = ->(hash, key) { hash[key] = "" }
    names.fetch(:b) { 3 }.nope
  end
end

class Outer
  def initialize(inner)
    @inner = inner
  end

  def inner
    @inner
  end

  def mapped
    inner.mapped
  end

  def use(outer)
    mapped { |value| value.nope }
    outer.mapped { |value| value.nope }
  end

  def written(tagged)
    tagged.label = nil
    tagged.label.nope
    self.kept.label = nil
    kept.label.nope
  end

  def kept
    @kept
  end
end

class Inner
  def mapped(&block)
    [1]
  end
end

for item in [1, 2]
  item.nope
end
