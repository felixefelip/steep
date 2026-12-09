class Infl
  @__instance__ = {}

  def initialize
    @plurals, @acronyms = [], {}
  end

  def plurals
    @plurals
  end

  def plural(rule)
    @plurals.prepend(rule)
  end

  def self.instance(locale = :en)
    @__instance__[locale] ||= new
  end

  def self.instance_or_fallback(locale)
    instance(locale)
  end
end

Infl.instance_or_fallback(:en).plurals
