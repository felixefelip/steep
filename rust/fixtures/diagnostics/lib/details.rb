# Each diagnostic here prints the subtyping failure path under its header.

class Details
  def tuple
    [1, 2]
  end

  def blocked
  end

  def block_forwarder(...)
    blocked(...)
  end

  # @type var x: String
  def annotated_param(x)
  end

  def calls
    takes_sized(WrongSize.new)
    takes_sized(NoSize.new)
    takes_yielder(BlocklessEach.new)
    takes_taker(EmptyTake.new)
    takes_mapper(FixedMap.new)
    callable = (_ = nil) #: ^(String) -> Integer
    takes_proc(callable)
    takes_number("one")
    takes_symbol(:a)
    bounded("s")
    mixed = (_ = nil) #: Integer | String
    only = mixed #: Integer
    only = mixed
    [1].each do |item|
      # @type var item: String
      item
    end
  end

  def unsolvable_call
    unsolvable([]) do |x|
      # @type var x: String
      x
    end
  end
end
