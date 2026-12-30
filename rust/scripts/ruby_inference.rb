# Prepended to `Steep::Services::SidecarInference`, infers the sidecars with the
# Ruby Runners, which write them.
module RubyInference
  # The runs the Runners make at once read the contracts of the run before.
  def run(*)
    project.reload_postconditions!
    project.contracts
    super
  end

  private

  def infer(kind)
    runner = Steep.const_get(kind.capitalize)::Runner.new(project)
    inferred = runner.run
    runner.write(inferred)
    found =
      case kind
      when :postconditions then inferred.to_h { |entry| [key(entry, entry.class_name), entry.ivars.to_h { |name, type| [name.to_s, type.to_s] }] }
      when :contracts then inferred.to_h { |contract| [key(contract, contract.type_name), contract.requires.map { requirement(_1) }] }
      when :specializations then specializations(runner, inferred)
      end
    self.class::Inferred.new(found: found, sidecars: {}, failures: [])
  end

  def specializations(runner, methods)
    self.class::Specializations.new(
      tuples: methods.flat_map { |key, entries| entries.each_key.map { |arguments| "#{key}#{arguments}" } },
      evals: runner.evals.keys,
      unrecorded: runner.unrecorded_receivers
    )
  end

  def key(entry, owner) = "#{owner}#{entry.singleton ? "." : "#"}#{entry.method_name}"

  def requirement(predicate)
    case predicate
    when Steep::Contracts::Predicate::NotNil then "not_nil(#{expression(predicate.expr)})"
    when Steep::Contracts::Predicate::SelfType then "self_type(#{predicate.type})"
    end
  end

  def expression(expr)
    return "self" if expr.is_a?(Steep::Contracts::Expr::SelfRef)

    [expression(expr.receiver), expr.method, *expr.chain].join(".")
  end
end
