# The extension reads its literal and element tables off Steep's Ruby code.
require "steep"

begin
  # A checkout may be shared by several Rubies: `rake compile` keeps one build each.
  require "steep/#{Gem.ruby_api_version}/steep_ext"
rescue LoadError => error
  raise unless error.path&.end_with?("/steep_ext")

  begin
    require "steep/steep_ext"
  rescue LoadError => error
    raise unless error.path&.end_with?("/steep_ext")

    raise LoadError, "Steep's Rust extension is not built for Ruby #{RUBY_VERSION}: " \
                     "run `bundle exec rake compile` in #{File.expand_path("..", __dir__)}"
  end
end
