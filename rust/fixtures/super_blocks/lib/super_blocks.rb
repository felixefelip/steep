class Rows
  def each_row
    yield 1
  end

  def required(count)
    yield "a"
    "b"
  end

  def keyword(key:)
    yield "a"
    "b"
  end

  def blockless(count) = count

  def pairs
    yield 1, "a"
    [1]
  end

  def generic
    [yield(1)]
  end

  def overloaded(name = nil)
    1
  end

  def self.build
    yield 1
    new
  end
end

class Kid < Rows
  def each_row
    total = 0
    super { |row| total += row }
    super() { |row| row.missing }
    super() do |row|
      row + 1
    end + 1
  end

  def required(count)
    super(count) { |name| name.to_sym }
    super(count) { |name| name }
    super(count) { name = _1; name.to_sym }
    super(count) { it.to_sym }
    super("one") { |name| name.to_sym }
    super() { |name| name.to_sym }
    super(1, 2) { |name| name.to_sym }
    super { |name| name.to_sym }
  end

  def keyword(key:)
    super(key: key) { |name| name.to_sym }
    super(key: "a") { |name| name.to_sym }
    super() { |name| name.to_sym }
    super { |name| name.to_sym }
  end

  def blockless(count)
    super(count) { |x| x }
  end

  def pairs
    super { |count, name| count + name.size }
    super { |count| count }
    super() { |(first, second), third| first }
    super() { _1 + _2.size }
  end

  def generic
    found = super() { |count| count.to_s }
    found.first
    super { |count| break if count > 1; count }
  end

  def overloaded(name = nil)
    super() { |count| count + 1 }
    super("a") { |text| text + "b" }
    super(:a) { |other| other }
  end

  def alone
    super { |x| x }
    super(42) { |x| x }
    super() { _1 }
  end

  def undeclared_block
    super { |x| x }
  end

  def undeclared(x)
    super(x) { |y| y }
    super { |y| y }
  end

  def self.build
    super { |count| count + 1 }
    super() { |count| count + 1 }.each_row
  end
end

class Grandkid < Kid
  def required(count)
    text = "a"
    super(count) { |name| text << name; :a }
    text
  end
end

class Reshaped < Rows
  def required(*)
    super { |name| name.to_sym }
    super { |name| name.size }
    super { _1.to_sym }
  end

  def keyword(key:, &block)
    super { |name| name.to_sym }
    super(key: key) { |name| name.size }
  end

  def overloaded(*) = super { |value| value.anything }
  def generic(*) = super { |count| count.to_s }
  def blockless(*) = super { |x| x }
  def pairs(*, **) = super { it }
end

module Rowed
  def each_row
    super { |row| row + 1 }
  end
end

class Collected < Array
  def map
    super { |x| x.to_s }
    super(&:to_s)
  end
end

super { |x| x }

class Kid
  super() { |x| x }
end
