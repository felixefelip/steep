require_relative "test_helper"

class SpecializationsSidecarRecordTest < Minitest::Test
  include FactoryHelper

  Specializations = Steep::Specializations
  Types = Steep::AST::Types

  def test_a_record_of_objects_with_known_ivars_reads_back_with_them
    with_factory({ "probe.rbs" => "class Probe\n  @options: Hash[Symbol, untyped]\nend\n" }) do |factory|
      probe = factory.type(RBS::Parser.parse_type("::Probe"))
      state = Types::ObjectState.new(back_type: probe, ivars: { "@options": Types::Literal.new(value: :taggings) })
      record = Types::Record.new(elements: { tags: state, count: Types::Literal.new(value: 1) }, required_keys: Set[:tags])
      written = Specializations.sidecar_value(Specializations.sidecar_writable(record))
      store = Specializations::Store.from_hash(
        { "version" => Specializations::SCHEMA_VERSION, "methods" => { "Probe.registry" => { "()" => written } } },
        source: "test", base_dir: Pathname("/"), bodies: {}
      )

      assert_equal record, store.return_type("Probe.registry", "()", factory: factory)
    end
  end
end
