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

  def test_a_class_class_new_built_reads_back_as_one
    with_factory({ "probe.rbs" => "class Relation\nend\n" }) do |factory|
      built = Types::AnonymousClass.new(name: RBS::TypeName.parse("::Relation"))
      tuple = Types::Tuple.new(types: [built, Types::Literal.new(value: 1)])
      written = Specializations.sidecar_value(Specializations.sidecar_writable(tuple))
      store = Specializations::Store.from_hash(
        { "version" => Specializations::SCHEMA_VERSION, "methods" => { "Probe.built" => { "()" => written } } },
        source: "test", base_dir: Pathname("/"), bodies: {}
      )

      assert_equal tuple, store.return_type("Probe.built", "()", factory: factory)
    end
  end

  def test_a_record_keyed_by_classes_reads_back_with_them
    with_factory({ "probe.rbs" => "class Relation\nend\nclass CollectionProxy < Relation\nend\n" }) do |factory|
      record = Types::Record.new(
        elements: { RBS::TypeName.parse("::Relation") => Types::Literal.new(value: :relation), RBS::TypeName.parse("::CollectionProxy") => Types::Literal.new(value: :proxy) },
        required_keys: Set[RBS::TypeName.parse("::Relation"), RBS::TypeName.parse("::CollectionProxy")]
      )
      written = Specializations.sidecar_value(Specializations.sidecar_writable(record))
      store = Specializations::Store.from_hash(
        { "version" => Specializations::SCHEMA_VERSION, "methods" => { "Probe.cache" => { "()" => written } } },
        source: "test", base_dir: Pathname("/"), bodies: {}
      )

      assert_equal record, store.return_type("Probe.cache", "()", factory: factory)
    end
  end
end
