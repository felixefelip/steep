class Viewer
  def self.find(name)
    name ? new : nil
  end

  def name
    "viewer"
  end

  def active?
    true
  end
end

class Registry
  attr_accessor :user, :tenant

  def self.instance
    new
  end

  def self.user
    instance.user
  end

  def self.user=(value)
    instance.user = value
  end

  def self.tenant
    instance.tenant
  end
end

class Guarded
  def initialize(name:)
    @name = name
    @halted = false
  end

  def current_user
    Viewer.find(@name)
  end

  def halt
    @halted = true
  end

  def named?
    !@name.nil?
  end

  def viewer?
    !current_user.nil?
  end

  def guard_user
    unless current_user
      halt
      return
    end
  end

  def guard_tenant
    unless Registry.tenant
      halt
      return
    end
  end

  def resume(viewer)
    if viewer.active? && named?
      Registry.user = viewer
    end
  end

  def forward(&block)
    with_format(&block)
  end

  def with_format(&block)
    block&.call(:html)
  end
end
