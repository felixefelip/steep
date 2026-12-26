require "mkmf"
require "rb_sys/mkmf"

create_rust_makefile("steep/steep_ext") do |config|
  config.extra_cargo_args = ["--locked"]
end
