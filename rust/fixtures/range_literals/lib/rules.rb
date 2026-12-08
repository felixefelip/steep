class Rules
  def initialize
    @plurals = []
  end

  def plural(rule, replacement)
    @plurals.prepend([rule, replacement])
    [rule, replacement]
  end

  def irregular(singular, plural)
    s0 = singular[0]
    srest = singular[1..-1]
    prest = plural[1...]
    plural(/(#{s0})#{srest}$/i, '\1' + prest)
  end

  def self.boot
    rules = new
    rules.irregular("person", "people")
    rules
  end
end

Rules.boot
