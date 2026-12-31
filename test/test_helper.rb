$LOAD_PATH.unshift File.expand_path('../../lib', __FILE__)

# @rbs use Steep::*

# Setting Encoding.default_external prints a warning under `ruby -w`. Silence it because
# the setting is intentional here.
begin
  verbose, $VERBOSE = $VERBOSE, nil
  Encoding.default_external = Encoding::UTF_8
ensure
  $VERBOSE = verbose
end

require "bundler/setup"
require 'steep'

require 'minitest/autorun'
require "pp"
require "open3"
require "tmpdir"
require 'minitest/hooks/test'
require 'minitest/slow_test'
require 'rbconfig'

unless Minitest.seed
  Minitest.seed = Time.now.to_i
end

require_relative "lsp_double"

Minitest::SlowTest.long_test_time = 5

Rainbow.enabled = false

module PrintNames
  def setup
    super
    method = self.method(self.name) #: Method
    location = method.source_location&.join(":") || "???"
    STDERR.puts "Start: #{self.class_name}##{self.name} #{location}"
  end

  def teardown
    method = self.method(self.name) #: Method
    location = method.source_location&.join(":") || "???"
    STDERR.puts "End: #{self.class_name}##{self.name} (#{location})"
    super
  end
end

class Minitest::Test
  include PrintNames if ENV["CI"]
end

module Steep::AST::Types::Name
  def self.new_singleton(name:)
    name = RBS::TypeName.parse(name.to_s) unless name.is_a?(RBS::TypeName)
    Steep::AST::Types::Name::Singleton.new(name: name)
  end

  def self.new_instance(name:, args: [])
    name = RBS::TypeName.parse(name.to_s) unless name.is_a?(RBS::TypeName)
    Steep::AST::Types::Name::Instance.new(name: name, args: args)
  end
end

module TestHelper
  class <<self
    attr_accessor :timeout
  end

  def file_scheme
    if Gem.win_platform?
      "file:///"
    else
      "file://"
    end
  end

  def assert_any(collection, &block)
    assert collection.any?(&block)
  end

  # @rbs [T] (_Each[T], ?size: Integer) { (T) -> void } -> void
  def assert_any!(collection, size: nil, &block)
    errors = []
    count = 0

    assert_equal size, collection.count if size

    if collection.count == 0
      raise Minitest::Assertion.new("Empty collection cannot satisfy *any* assertion")
    end

    collection.each do |c|
      begin
        block[c]
        count += 1
      rescue Minitest::Assertion => error
        errors << error
      end
    end

    if count == 0
      raise Minitest::Assertion.new(
        "Assertion should hold one of the collection members: [#{collection.map(&:inspect).join(', ')}]\n" +
          "  error: #{errors.last.message}"
      )
    end
  end

  def assert_all(collection, &block)
    assert collection.all?(&block)
  end

  # @rbs [T] (Array[T], ?size: Integer?) { (T) -> void } -> void
  def assert_all!(collection, size: nil)
    assert_equal size, collection.count if size

    collection.each do |c|
      yield c
    end
  end

  # @rbs [T] (Array[T], Integer) { (T) -> boolish } -> void
  def assert_count(collection, count, &block)
    c = 0
    collection.each do |item|
      if yield item
        c += 1
      end
    end

    assert_equal count, c, "Expected #{count} items to satisfy the assertion, but got #{c} items: #{collection.inspect}"
  end

  # @rbs [T] (Array[T], Integer) { (T) -> void } -> void
  def assert_count!(collection, count)
    c = 0
    last_error = nil #: Minitest::Assertion?

    collection.each do |item|
      yield item
      c += 1
    rescue Minitest::Assertion => error
      last_error = error
    end

    assert_equal count, c, "Expected #{count} items to satisfy the assertion, but got #{c} items. Last error: #{last_error&.message}"
  end

  def refute_any(collection, &block)
    refute collection.any?(&block)
  end

  def assert_none!(collection, size: nil)
    assert_equal size, collection.count if size

    result = collection.all? do |c|
      begin
        yield(c)
        false
      rescue Minitest::Assertion
        true
      end
    end

    unless result
      raise Minitest::Assertion.new(
        "Assertion shouldn't hold any of the collection members: [#{collection.map(&:inspect).join(', ')}]"
      )
    end
  end

  def assert_size(size, collection)
    assert_equal size, collection.size
  end

  def finally(timeout: TestHelper.timeout)
    started_at = Time.now
    while Time.now < started_at + timeout
      yield
      sleep 0.2
    end
  end

  def finally_holds(timeout: TestHelper.timeout)
    finally(timeout: timeout) do
      begin
        yield
        return
      rescue Minitest::Assertion
        # ignore
      end
    end

    yield
  end

  def assert_finally(timeout: TestHelper.timeout, &block)
    finally(timeout: timeout) do
      yield.tap do |result|
        return result if result
      end
    end

    assert yield
  end

  def dig(node, *indexes)
    children = node.is_a?(Array) ? node :  node.children

    case indexes.size
    when 0
      node
    when 1
      children[indexes.first]
    else
      dig(children[indexes.first], *indexes.drop(1))
    end
  end

  def lvar_in(node, name)
    if (node.type == :lvar || node.type == :lvasgn) && node.children[0].name == name
      return node
    else
      node.children.each do |child|
        if child.is_a?(AST::Node)
          lvar = lvar_in(child, name)
          return lvar if lvar
        end
      end
      nil
    end
  end

  def flush_queue(queue)
    queue << self

    copy = []

    while true
      ret = queue.pop

      break if ret.nil?
      break if ret.equal?(self)

      copy << ret
    end

    copy
  end

  # Assert `#to_s` of a method type `type` is compatible with `string`.
  #
  # The `string` can contain notation for *fresh* type variables, like `X(a)`.
  #
  # ```
  # assert_method_type("[X(a)] (X(a)) -> X(a)", ...) => compatible with [X(0)] (X(0)) -> X0
  # ```
  def assert_method_type(string, type)
    regexp = Regexp.escape(string)

    ("a".."z").each do |name|
      pat = /\\\(#{name}\\\)/

      regexp = regexp.sub(pat) do |s|
        c = "(?<#{name}>\\d+)"
        "\\(#{c}\\)"
      end

      regexp = regexp.gsub(pat) do |s|
        c = "\\k<#{name}>"
        "\\(#{c}\\)"
      end
    end

    assert_match(/\A#{regexp}\Z/, type.to_s)
  end
end

module SubtypingHelper
  BUILTIN = <<-EOS
class BasicObject
  def initialize: () -> void
  def !: -> bool
end

class Object < BasicObject
  def class: -> class
  def tap: { (instance) -> untyped } -> instance
  def to_s: -> String
  def nil?: -> bool
  def itself: -> self
  def is_a?: (Module) -> bool
  def ===: (untyped) -> bool

private
  def require: (String) -> void
  def puts: (*String) -> void
  def gets: -> String?
end

class Class < Module
  def new: (*untyped, **untyped) ?{ (*untyped, **untyped) -> void } -> void
end

class Module
  def block_given?: -> untyped
  def attr_reader: (*Symbol) -> void
  def ===: (untyped) -> bool
end

class String
  def to_str: -> String
  def `+`: (String) -> String
  def size: -> Integer
  def `-@`: -> String
end

class Numeric
  def `+`: (Numeric) -> Numeric
  def to_int: -> Integer

  def zero?: () -> bool
end

class Integer < Numeric
  def +: (Integer) -> Integer
       | (Numeric) -> Numeric
end

class Float < Numeric
  def +: (Float) -> Float
       | (Integer) -> Float
       | (Numeric) -> Numeric
end

class Symbol
  def id2name: -> String
end

class Range[A]
  def begin: -> A
  def end: -> A
end

class Regexp
end

class Array[unchecked out A]
  def initialize: () -> untyped
                | (Integer, A) -> untyped
                | (Integer) -> untyped
  def `[]`: (Integer) -> A
  def `[]=`: (Integer, A) -> A
  def `<<`: (A) -> self
  def each: { (A) -> untyped } -> self
  def zip: [B] (Array[B]) -> Array[A | B]
  def each_with_object: [B] (B) { (A, B) -> untyped } -> B
  def map: [X] { (A) -> X } -> Array[X]

  def fetch: (Integer) -> A

  def first: () -> A?
  def last: () -> A?
end

class Hash[unchecked out A, unchecked out B]
  def `[]`: (A) -> B
  def `[]=`: (A, B) -> B
  def each: { ([A, B]) -> void } -> self
  def fetch: (A) -> B
end

class NilClass
end

class Proc
  def `[]`: (*untyped) -> untyped
  def call: (*untyped) -> untyped
  def `===`: (*untyped) -> untyped
  def yield: (*untyped) -> untyped
  def arity: -> Integer
end

class TrueClass
end
class FalseClass
end
  EOS
end

module ShellHelper
  def chdir(path)
    if path.relative?
      path = current_dir + path
    end
    dirs.push(path)
    yield
  ensure
    dirs.pop
  end

  def current_dir
    dirs.last
  end

  def push_env(env)
    envs.push env
    yield
  ensure
    envs.pop
  end

  def env_vars
    envs.each.with_object({}) do |update_env, env_vars|
      env_vars.merge!(update_env)
    end
  end

  def sh(*command, **opts)
    Bundler.with_unbundled_env { Open3.capture2(env_vars, *command, chdir: current_dir&.to_s || Dir.pwd, **opts) }
  end

  def sh3(*command)
    Bundler.with_unbundled_env { Open3.capture3(env_vars, *command, chdir: current_dir&.to_s || Dir.pwd) }
  end

  def sh2e(*command)
    Bundler.with_unbundled_env { Open3.capture2e(env_vars, *command, chdir: current_dir&.to_s || Dir.pwd) }
  end

  def sh!(*command, **opts)
    stdout, status = sh(*command, **opts)
    unless status.success?
      raise "Failed to execute: #{command.join(" ")}, #{status.inspect}, stdout=#{stdout.inspect}"
    end

    stdout
  end

  def in_tmpdir(&block)
    Dir.mktmpdir do |dir|
      chdir(Pathname(dir).realpath, &block)
    end
  end
end

module FactoryHelper
  # @rbs @factory: Steep::AST::Types::Factory?

  # @rbs (?Hash[String, String], ?Hash[String, String], ?nostdlib: bool) { (AST::Types::Factory) -> void } -> void
  def with_factory(paths = {}, inline_paths = {}, nostdlib: false)
    Dir.mktmpdir do |dir|
      root = Pathname(dir)
      paths.each do |path, content|
        absolute_path = root + path
        absolute_path.parent.mkpath
        absolute_path.write(content)
      end

      core_root = nostdlib ? nil : RBS::EnvironmentLoader::DEFAULT_CORE_ROOT
      env_loader = RBS::EnvironmentLoader.new(core_root: core_root)
      env_loader.add path: root

      env = RBS::Environment.new()
      env_loader.load(env: env)

      inline_paths.each do |path, content|
        buffer = RBS::Buffer.new(name: Pathname(path), content: content)
        prism = Prism.parse(content, filepath: path)
        result = RBS::InlineParser.parse(buffer, prism)
        env.add_source RBS::Source::Ruby.new(buffer, prism, result.declarations, result.diagnostics)
      end

      env = env.resolve_type_names

      definition_builder = RBS::DefinitionBuilder.new(env: env)

      @factory = Steep::AST::Types::Factory.new(builder: definition_builder)

      yield factory
    ensure
      @factory = nil
    end
  end

  def factory #: Steep::AST::Types::Factory
    @factory or raise "#factory should be called from inside with_factory"
  end

  def parse_type(string, factory: self.factory, variables: [])
    type = RBS::Parser.parse_type(string, variables: variables)
    factory.type(type)
  end

  # @rbs (String, ?factory: AST::Types::Factory) -> Steep::Source
  def parse_ruby(string, factory: self.factory)
    Steep::Source.parse(string, path: Pathname("test.rb"), factory: factory)
  end

  def parse_method_type(string, factory: self.factory, variables: [])
    type = RBS::Parser.parse_method_type(string, variables: variables)
    factory.method_type(type)
  end
end

# A project of the given signatures, asked about code through the extension.
module ExtensionTypingHelper
  include FactoryHelper

  PROJECT = <<~RUBY
    target :app do
      signature "sig"
      check "app"
      implicitly_returns_nil!
    end
  RUBY

  # `signatures` stand on the small core of `SubtypingHelper` unless `with_stdlib`.
  def with_signatures(signatures = "", with_stdlib: false, underscore_casts: true)
    Dir.mktmpdir do |dir|
      root = Pathname(dir).realpath
      steepfile = PROJECT
      steepfile = steepfile.sub("  check", "  underscore_casts!\n  check") if underscore_casts
      unless with_stdlib
        write_file(root + "core/builtin.rbs", SubtypingHelper::BUILTIN)
        write_file(root + "stdlib/stringio/0/stringio.rbs", "")
        steepfile = "stdlib_path core_root: \"core\", stdlib_root: \"stdlib\"\n#{steepfile}"
      end

      project = Steep::Project.new(steepfile_path: root + "Steepfile")
      Steep::Project::DSL.parse(project, steepfile)

      @service = Steep::Services::TypeCheckService.new(project: project)
      @service.update(changes: { Pathname("sig/app.rbs") => [Steep::Services::ContentChange.string(signatures)] })
      @target = project.targets.fetch(0)
      @factory = @service.signature_services.fetch(@target.name).current_factory
      yield
    ensure
      @factory = nil
    end
  end

  # Types a text around a position, for the providers.
  def typing_at
    @service.typing_at(target: @target, path: Pathname("app/a.rb"), factory: factory)
  end

  private

  def write_file(path, content)
    path.parent.mkpath
    path.write(content)
  end
end

module LSPTestHelper
  LSP = LanguageServer::Protocol

  def reader_pipe
    @reader_pipe ||= IO.pipe
  end

  def writer_pipe
    @writer_pipe ||= IO.pipe
  end

  def worker_reader
    @worker_reader ||= LSP::Transport::Io::Reader.new(reader_pipe[0])
  end

  def worker_writer
    @worker_writer ||= LSP::Transport::Io::Writer.new(writer_pipe[1])
  end

  def master_writer
    @master_writer ||= LSP::Transport::Io::Writer.new(reader_pipe[1])
  end

  def master_reader
    @master_reader ||= LSP::Transport::Io::Reader.new(writer_pipe[0])
  end

  def with_master_read_queue()
    read_queue = Queue.new

    read_thread = Thread.new do
      master_reader.read do |response|
        read_queue << response
      end
    end

    yield read_queue

    writer_pipe[1].close()

    read_thread.join
  end
end

TestHelper.timeout = ENV["CI"] ? 50 : 25

RUBY_PATH = File.join(RbConfig::CONFIG["bindir"], RbConfig::CONFIG["ruby_install_name"] + RbConfig::CONFIG["EXEEXT"])
