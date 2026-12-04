class String
  def upcase = "override"
end

class Array
  def map = []
end

class Hash
  def fetch(*) = nil
  def store(key, value) = value
end

class Symbol
  def to_proc = super
end

module Kernel
  def block_given? = true
end
