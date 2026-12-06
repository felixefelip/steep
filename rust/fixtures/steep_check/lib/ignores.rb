class Ignores
  def run
    1.foo # steep:ignore NoMethod
    1.bar # steep:ignore UnknownConstant
    1.baz # steep:ignore
    2 # steep:ignore
    # steep:ignore:start
    1.qux
    # steep:ignore:end
    # steep:ignore:end
    # steep:ignore:start
    1.quux
  end
end
