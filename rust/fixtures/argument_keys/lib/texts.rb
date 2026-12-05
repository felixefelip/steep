class Texts
  def call(*args, **options, &block) = nil

  def run
    @count = 1
    call("a\"b\\c", "\#{x} #x", "\e\u0001\x7f", "ação", :"foo bar", :foo?, :[]=, :"9a", :Foo=, :@a, :$1, 1, -2, true, false, nil)
    call(/a\/b/mi, /x/, %r{c/d}x)
    call(kind: :"=>", label: "x", items: [1, :a], zero: 0)
    call({ "s" => 1, a: 2, 3 => :x, b?: 4, "q r": 5 })
    call(->(a, b = 1, *r, k:, o: 2, **kw, &blk) { a })
    call(->(&blk) { 1 })
    call { |x| x }
    call(self)
    # @type var fn: ^(Integer, ?String, *Symbol, k: Integer, ?o: String, **Symbol) [self: Texts] ?{ (Integer) [self: Texts] -> void } -> Integer
    fn = ->(a, b = "", *r, k:, o: "", **kw, &blk) { 1 }
    call(fn, method(:run), [1, "two"], { a: 1 }.freeze)
  end
end
