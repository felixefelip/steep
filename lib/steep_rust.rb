begin
  # A checkout may be shared by several Rubies: `rake compile` keeps one build each.
  require "steep/#{Gem.ruby_api_version}/steep_ext"
rescue LoadError => error
  raise unless error.path&.end_with?("/steep_ext")

  require "steep/steep_ext"
end
