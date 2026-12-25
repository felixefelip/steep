class Store
  attr_reader :name

  def fetch(key)
    yield key
    key
  end

  def keep(name)
    @name = name
    yield
  end
end

class NamedStore < Store
  def fetch(key)
    super(key) { |found| found.to_s }
  end

  def keep(name)
    @name = :before
    super(:given) { @name }
    @name
  end

  def first = fetch(:id) { |x| x }
  def second = fetch("id") { |x| x }

  def kept
    keep(:here) { 1 }
    name
  end
end

class ConstStore < NamedStore
  def fetch(key)
    super(String) { |found| found }
    super { |found| found }
  end
end
