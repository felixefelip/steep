module Steep
  class Project
    class ConstructorBindingRegistry
      # The ivars an `inherited` hook sets on the subclass to a new `kind`
      # (`ObjectStates::Inherited.param_births`), and, for a hash, those set
      # by the methods it calls on the subclass and those they call on `self`.
      # `tables`: the registry's instance and singleton methods.
      module HookedBirths
        def self.of(kind, tables)
          hooks = bodies_named(tables, :inherited)
          born = hooks.flat_map { |body| (body.param_births || {}).filter_map { |ivar, how| ivar if how == kind } }
          return born unless kind == :hash

          called = Set[] #: Set[Symbol]
          pending = hooks.flat_map { |body| body.param_sends.to_a }
          while (name = pending.shift)
            pending.concat(bodies_named(tables, name).flat_map { |body| body.self_sends.to_a }) if called.add?(name)
          end
          born + called.flat_map { |name| bodies_named(tables, name).flat_map { |body| body.hash_births.to_a } }
        end

        def self.bodies_named(tables, name) = tables.flat_map { |table| table.each_value.flat_map { |methods| (methods[name] || []).compact } }
      end
    end
  end
end
