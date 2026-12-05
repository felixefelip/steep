# An `each` over a literal collection whose block changes a String held
# outside it, or returns from the method: the passes run in order, and the
# first `break` or `return` taken ends the call.
class UnrolledEach
  def singularize
    result = "categories".dup
    [[/ies\z/, "y"], [/s\z/, ""]].each { |(rule, replacement)| break if result.sub!(rule, replacement) }
    result
  end

  def first_known
    [:pt, :en].each { |locale| return locale if locale == :en }
    nil
  end
end
