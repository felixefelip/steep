require_relative "test_helper"

class SidecarInferenceTest < Minitest::Test
  include ShellHelper

  SidecarInference = Steep::Services::SidecarInference

  def dirs
    @dirs ||= []
  end

  STEEPFILE = <<~RUBY
    target :app do
      check "lib"
      signature "sig"
    end
  RUBY

  SIGNATURE = <<~RBS
    class Post
      @title: String?
      attr_reader author: String?
      def set_title: () -> void
      def shout: () -> String
      def label: (String) -> String
    end
  RBS

  SOURCE = <<~'RUBY'
    class Post
      attr_reader :author

      def set_title
        @title = "Hello"
      end

      def shout
        author.upcase
      end

      def label(text)
        "#{text}!"
      end
    end

    Post.new.label("hi")
  RUBY

  def with_project(source: SOURCE, signature: SIGNATURE)
    in_tmpdir do
      { "Steepfile" => STEEPFILE, "lib/post.rb" => source, "sig/post.rbs" => signature }.each do |path, content|
        (current_dir + path).dirname.mkpath
        (current_dir + path).write(content)
      end
      project = Steep::Project.new(steepfile_path: current_dir + "Steepfile")
      Steep::Project::DSL.parse(project, STEEPFILE)
      yield SidecarInference.new(project)
    end
  end

  def sidecar(path)
    YAML.load((current_dir + path).read)
  end

  def test_postconditions
    with_project do |inference|
      answer, = inference.run(:postconditions)

      assert_empty answer.failures
      assert_equal({ "@title" => "::String" }, answer.found.transform_keys { _1.delete_prefix("::") }.fetch("Post#set_title"))
      assert_equal 1, sidecar(SidecarInference::POSTCONDITIONS_PATH)["version"]
    end
  end

  def test_contracts_and_specializations
    with_project do |inference|
      contracts, specializations = inference.run(:contracts, :specializations)

      assert_equal ["not_nil(self.author)"], contracts.found.fetch("Post#shout")
      assert_operator sidecar(SidecarInference::CONTRACTS_PATH)["methods"], :key?, "Post#shout"
      assert(specializations.found.tuples.any? { _1.start_with?("Post#label") })
      assert_operator sidecar(SidecarInference::SPECIALIZATIONS_PATH)["methods"], :key?, "Post#label"
    end
  end

  def test_removes_a_sidecar_with_nothing_left_to_say
    with_project(source: "class Post\nend\n") do |inference|
      stale = current_dir + SidecarInference::CONTRACTS_PATH
      stale.dirname.mkpath
      stale.write("version: 1\nmethods: {}\n")

      inference.run(:contracts)

      refute_predicate stale, :exist?
    end
  end

  def test_signatures_that_do_not_load_leave_the_sidecar
    ["class Post\n", "class Post\nend\nmodule Post\nend\n", "class Missing::Post\nend\n"].each do |signature|
      with_project(signature: signature) do |inference|
        kept = current_dir + SidecarInference::POSTCONDITIONS_PATH
        kept.dirname.mkpath
        kept.write("version: 1\npostconditions: []\n")

        answer, = inference.run(:postconditions)

        assert_match(/the signatures of target `app` do not load: .*(Post|Syntax error)/, answer.message)
        assert_predicate kept, :exist?
      end
    end
  end

  def test_an_error_leaves_the_other_inferences_and_the_sidecar
    with_project do |inference|
      stale = current_dir + SidecarInference::CONTRACTS_PATH
      stale.dirname.mkpath
      stale.write("version: 1\nmethods: {}\n")
      inference.define_singleton_method(:infer) { |kind| kind == :contracts ? raise("broken") : super(kind) }

      contracts, specializations = inference.run(:contracts, :specializations)

      assert_instance_of SidecarInference::Error, contracts
      assert_equal "RuntimeError: broken", contracts.message
      assert_instance_of SidecarInference::Inferred, specializations
      assert_predicate stale, :exist?
    end
  end

  def test_a_process_that_dies
    skip unless Process.respond_to?(:fork)

    with_project do |inference|
      inference.define_singleton_method(:infer) { |_| Process.kill(:KILL, Process.pid) }

      answer, = inference.run(:postconditions)

      assert_instance_of SidecarInference::Error, answer
      assert_match(/SIGKILL/, answer.message)
    end
  end

  def test_an_interrupt_stops_the_processes
    skip unless Process.respond_to?(:fork)

    with_project do |inference|
      reader, writer = IO.pipe
      inference.define_singleton_method(:infer) do |_|
        writer.puts Process.pid
        sleep
      end
      main = Thread.current
      child = Thread.new { reader.gets.to_i.tap { main.raise(Interrupt) } }

      assert_raises(Interrupt) { inference.run(:postconditions) }
      assert_nil wait_for_exit(child.value)
    end
  end

  def wait_for_exit(pid)
    100.times do
      Process.kill(0, pid)
      sleep 0.05
    end
    pid
  rescue Errno::ESRCH
    nil
  end
end
