class Uses
  def fold_blocked
    "a".upcase
  end

  def fold_open
    "a".downcase
  end

  def iterated
    [1, 2].map { |x| x + 1 }
  end

  def iterated_open
    [1, 2].filter_map { |x| x + 1 }
  end

  def by_symbol
    [:a, :b].filter_map(&:to_s)
  end

  def hash_read
    h = { a: 1 }
    h.fetch(:a)
    h[:a]
  end

  def hash_store
    h = { a: 1 }
    h.store(:b, 2)
    h[:b]
  end

  def hash_store_open
    h = { a: 1 }
    h[:b] = 2
    h[:b]
  end

  def hash_open
    h = { a: 1 }
    h.key?(:a)
    h
  end

  def named
    Shadowed.name
  end

  def plain_name
    Plain.name
  end

  def responds
    Plain.new.respond_to?(:foo)
  end

  def responds_open
    Open.new.respond_to?(:foo)
  end

  def given
    block_given?
  end

  def given_then_self
    @x = 1
    block_given?
    @x
  end
end

class Shadowed
  def self.name = "x"
end

class Plain
  def respond_to_missing?(name, include_private = false) = true
end

class Open
end
