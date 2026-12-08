class Backend
  def initialize
    @store = {}
  end

  def first(key)
    if @store.key?(key)
      nil
    else
      Object.new
    end
  end

  def second(name)
    if @store.key?(name)
      Object.new
    else
      nil
    end
  end
end

class Locked < Backend
  def initialize
    super
    @lock = Thread::Mutex.new
  end

  def first(key)
    @lock.synchronize { super }
  end

  def second(name)
    @lock.synchronize { super }
  end
end

Locked.new.first(:a)
Locked.new.second(:b)

class Thread::Mutex
  def synchronize
    yield
  end
end
