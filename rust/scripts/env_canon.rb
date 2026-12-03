# The canonical text of Steep's types and type envs that the record/replay
# oracles write (`steep_logic.rb`, `steep_construction.rb`): types as
# `SteepCanon` writes them, a `Logic::Env` as `(Logic::Env <id> <type>)`
# with its envs numbered per record, trees as `tree_canon.rb` writes them
# without locations.
require_relative "steep_canon"
require_relative "tree_canon"

module EnvCanon
  T = Steep::AST::Types
  module_function

  def name(symbol) = Canon.escape(symbol.to_s)

  # Writes types and envs, numbering the `Logic::Env`s they name.
  class Writer
    def initialize(out)
      @out = out
      @logic_envs = {}.compare_by_identity
    end

    # The envs of every `Logic::Env` written since `reset_logic_envs`, as
    # `V <id> truthy|falsy` blocks; an env may name further ones.
    def logic_env_lines
      lines = []
      written = 0
      while written < @logic_envs.size
        type, id = @logic_envs.to_a[written]
        lines << "V #{id} truthy"
        lines.concat(env(type.truthy))
        lines << "V #{id} falsy"
        lines.concat(env(type.falsy))
        written += 1
      end
      lines
    end

    def reset_logic_envs
      @logic_envs = {}.compare_by_identity
    end

    def tree(node)
      out = +""
      Trees.node(node, out)
      out
    end

    def type(type)
      out = +""
      write_type(type, out)
      out
    end

    def write_type(type, out)
      if type.is_a?(T::Logic::Env)
        id = (@logic_envs[type] ||= @logic_envs.size)
        out << "(Logic::Env " << id.to_s << " "
        write_type(type.type, out)
        return out << ")"
      end
      kind, atom, kids = SteepCanon.describe(type)
      out << "(" << kind << " " << atom
      kids.each { |kid| out << " "; write_type(kid, out) }
      out << ")"
    end

    def optional(type) = type ? type(type) : "-"

    def env(env)
      lines = []
      env.local_variable_types.sort_by { |name, _| name.to_s }.each do |name, (type, enforced)|
        lines << "L #{EnvCanon.name(name)} #{type(type)} #{optional(enforced)}"
      end
      env.instance_variable_types.sort_by { |name, _| name.to_s }.each do |name, type|
        lines << "I #{EnvCanon.name(name)} #{type(type)}"
      end
      env.declared_instance_variable_types.sort_by { |name, _| name.to_s }.each do |name, type|
        lines << "D #{EnvCanon.name(name)} #{type(type)}"
      end
      pure = env.pure_method_calls.map do |node, (call, type)|
        "P #{tree(node)} #{type(call.return_type)} #{optional(type)} #{type(call.receiver_type)}"
      end
      lines.concat(pure.sort)
      env.constant_types.sort_by { |name, _| name.to_s }.each do |name, type|
        lines << "Z #{EnvCanon.name(name)} #{type(type)}"
      end
      lines << "S #{type(env.refined_self_type)}" if env.refined_self_type
      unless env.class_states.empty?
        states = env.class_states.sort_by { |name, _| name.to_s }.map do |name, ivars|
          "#{name}{#{ivars.sort_by { |ivar, _| ivar.to_s }.map { |ivar, ty| "#{ivar}:#{type(ty)}" }.join(",")}}"
        end
        lines << "X #{Canon.escape(states.join(";"))}"
      end
      lines
    end
  end
end
