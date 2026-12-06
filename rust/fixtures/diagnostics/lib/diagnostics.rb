# Ünïcode text before every diagnostic: positions count characters.

class Box
  # @dynamic nothing_here

  def value=(v)
    "not an integer"
  end

  def name=(s)
    return 1
  end

  def each_value
    yield 1
  end

  def need_block
    yield
  end

  def no_block
    yield
  end

  def keywords(a:, b:)
  end

  def positional(x, y)
  end

  def old_value
    1
  end

  def older_value
    2
  end

  def pick(a, b)
    a
  end

  # @type return: String
  def returns_annotated
    1
  end

  def forward(x)
  end

  def forwarder(...)
    forward(...)
  end

  def masgn_source
    a, b = 1
    a
  end

  def broken_break
    [1].each do
      break
    end
    1
  end

  def record
    { a: 1, b: 2 }
  end

  def mapped
    [1].map { |x| x.to_s }
  end

  def secret
  end

  def misc
    $missing_global
    $other_missing = 1
    old_value
    older_value
    OLD
    $counter = "x"
    need_block
    no_block { }
    keywords(a: 1, c: 2)
    keywords(a: 1)
    keywords(**{})
    positional(1)
    pick(1, "a")
    send(:no_such_method)
    public_send(:secret)
    x = 1 #: String
    if true
      1
    else
      2
    end
    unless true
      3
    else
      4
    end
    1 ? 5 : 6
    case 1
    when Integer then 7
    else 8
    end
    [1].each { break "s" }
    -> { next 1 }
    next 2 if false
    1.no_such_method
    1 + "x"
    [1].map { |y| y.no_such_method }
    redo_this = nil
  end
end

class Mod
end

module Klass
end

class Missing::Inner
end

class Box2 < MissingSuper
end

module MissingModule::Inner
end

super
