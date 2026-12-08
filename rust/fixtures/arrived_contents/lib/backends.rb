class Backend
  def initialize(options = nil, &default_proc)
    set_backend(default_proc)
    @default_proc = default_proc
  end

  def set_backend(default_proc)
    if default_proc
      @backend = ::Hash.new { |_h, key| default_proc.call(self, key) }
    else
      @backend = {}
    end
  end
end

class Locked < Backend
  def initialize(options = nil, &default_proc)
    super(options, &default_proc)
    @write_lock = Mutex.new
  end
end

class User
  def self.plain = Backend.new
  def self.locked = Locked.new
end
