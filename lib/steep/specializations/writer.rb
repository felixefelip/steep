module Steep
  module Specializations
    class Writer
      def self.write(path, methods, declarations, selves, receivers, exits, loaded:, entering:)
        new(path, methods, declarations, selves, receivers, exits, loaded: loaded, entering: entering).write
      end

      def initialize(path, methods, declarations, selves, receivers, exits, loaded:, entering:)
        @path = path
        @loaded = loaded
        @entering = entering
        @methods = methods
        @declarations = declarations
        @selves = selves
        @receivers = receivers
        @exits = exits
      end

      def write
        @path.parent.mkpath
        @path.write(YAML.dump(payload))
        @path
      end

      private

      def payload
        payload = {
          "version" => SCHEMA_VERSION,
          "methods" => @methods.keys.sort.to_h { |key| [key, @methods[key].sort.to_h] }
        } #: Hash[String, untyped]
        payload["declarations"] = @declarations.sort.to_h unless @declarations.empty?
        payload["selves"] = @selves.sort.to_h unless @selves.empty?
        payload["receivers"] = @receivers.sort.to_h { |site, types| [site, types.sort] } unless @receivers.empty?
        payload["exits"] = @exits.keys.sort.to_h { |key| [key, @exits[key].sort.to_h] } unless @exits.empty?
        payload["loaded"] = @loaded.sort.to_h unless @loaded.empty?
        payload["entering"] = @entering.sort.to_h { |path, classes| [path, classes.sort.to_h] } unless @entering.empty?
        payload
      end
    end
  end
end
