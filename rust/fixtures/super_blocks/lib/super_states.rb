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

class Settings
  @mode = :strict
  def self.mode = @mode
end

class Reader
  def read(source) = yield(source.mode)
end

class LoudReader < Reader
  def read(source)
    super { |mode| mode }
  end

  def reread(source)
    read(source) { |mode| mode }
  end
end

class DirectReader < Reader
  def read(source)
    super(Settings) { |mode| mode }
  end
end

LoudReader.new.read(Settings) { |mode| mode }
DirectReader.new.read(Settings) { |mode| mode }

class Registry < Hash
  def initialize(*names)
    @names = names
    super() { |hash, key| hash[key] = key }
    @names
  end
end

Registry.new(:a)
