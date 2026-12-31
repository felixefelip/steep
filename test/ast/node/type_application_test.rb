require_relative "../../test_helper"

class AST__Node__TypeApplicationTest < Minitest::Test
  include TestHelper
  include FactoryHelper

  def buffer(string)
    buffer = RBS::Buffer.new(name: "foo.rbs", content: string)
    RBS::Location.new(buffer, 0, string.size)
  end

  def test_one_type
    with_factory({ "a.rbs" => <<~RBS }) do
        class Foo
          class Bar
          end
        end
      RBS
      loc = buffer("$Bar")

      app = Steep::AST::Node::TypeApplication.parse(loc)

      assert_equal "Bar", app.type_str
      app.enum_for(:each_rbs_type, [nil, RBS::TypeName.parse("::Foo")], factory.env, []).to_a.tap do |types|
        assert_equal 1, types.size
        assert_equal "::Foo::Bar", types[0].to_s
        assert_equal "Bar", types[0].location.source
      end
    end
  end

  def test_sequence_type
    with_factory do
      loc = buffer("$ String, Integer")

      app = Steep::AST::Node::TypeApplication.parse(loc)

      assert_equal "String, Integer", app.type_str
      app.enum_for(:each_rbs_type, nil, factory.env, []).to_a.tap do |types|
        assert_equal 2, types.size

        assert_equal "::String", types[0].to_s
        assert_equal "String", types[0].location.source

        assert_equal "::Integer", types[1].to_s
        assert_equal "Integer", types[1].location.source
      end
    end
  end
end
