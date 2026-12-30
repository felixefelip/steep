require_relative "test_helper"

class SteepLoadTest < Minitest::Test
  include ShellHelper
  include TestHelper

  def dirs
    @dirs ||= []
  end

  SCRIPT = <<~'RUBY'
    require "steep"
    require "steep/cli"

    # The hover and the "go to" requests rescue every error.
    unknown_names = []
    TracePoint.new(:raise) { |raised| unknown_names << raised.raised_exception.message if raised.raised_exception.is_a?(NameError) }.enable

    project = Steep::Project.new(steepfile_path: Pathname.pwd + "Steepfile")
    Steep::Project::DSL.eval(project) { target(:app) { check "lib"; signature "sig" } }
    worker = Steep::Server::InteractionWorker.new(project: project, reader: nil, writer: nil)
    goto = Steep::Services::GotoService.new(type_check: worker.service, assignment: Steep::Services::PathAssignment.all)
    path = Pathname("lib/post.rb")
    text = path.read
    worker.service.update(changes: { path => [Steep::Services::ContentChange.string(text)] })

    text.each_line.with_index(1) do |line, number|
      (0..line.chomp.size).step(2) do |column|
        at = { id: 0, path: path, line: number, column: column }
        worker.process_hover(Steep::Server::InteractionWorker::HoverJob.new(**at))
        worker.process_signature_help(Steep::Server::InteractionWorker::SignatureHelpJob.new(**at))
        %i[definition implementation type_definition].each do |request|
          goto.public_send(request, path: project.absolute_path(path), line: number, column: column)
        rescue Steep::Typing::UnknownNodeError
          # The name of a parameter list.
        end
        items = worker.process_completion(Steep::Server::InteractionWorker::CompletionJob.new(**at, trigger: nil))
        abort "completes a local of the checker" if items.attributes[:items].any? { _1.attributes[:label].start_with?("__case") }
      end
    end

    missing = %i[TypeConstruction Contracts Postconditions Specializations].reject { Steep.const_defined?(_1) }
    puts missing.inspect, unknown_names.uniq.inspect
  RUBY

  def test_steep_runs_without_the_ruby_checker
    in_tmpdir do
      (current_dir + "lib").mkpath
      (current_dir + "sig").mkpath
      (current_dir + "Steepfile").write("")
      (current_dir + "lib/post.rb").write(<<~'RUBY')
        class Post
          def initialize(title)
            @title = title
          end

          def kind(count)
            case count + 1
            when 1 then @title.upcase
            else [count].map { |each| each.to_s }.first
            end
          end

          # @type method shout: (Integer) -> String
          def shout(times)
            words = [] #: Array[String]
            words.push(@title * times).join(" ")
          end
        end
      RUBY
      (current_dir + "sig/post.rbs").write(<<~RBS)
        class Post
          @title: String
          def initialize: (String title) -> void
          def kind: (Integer count) -> String?
          def shout: (Integer times) -> String
        end
      RBS

      output, error, status = Open3.capture3({ "RUBYOPT" => "-W0" }, RbConfig.ruby, "-I#{__dir__}/../lib", "-e", SCRIPT, chdir: current_dir.to_s)

      assert_predicate status, :success?, error
      assert_equal <<~OUTPUT, output
        [:TypeConstruction, :Contracts, :Postconditions, :Specializations]
        []
      OUTPUT
    end
  end
end
