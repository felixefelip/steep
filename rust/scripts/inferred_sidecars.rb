# What the inference of the sidecars of a project writes and what `steep check`
# prints of it.
SIDECARS = Steep::Services::SidecarInference.constants.grep(/_PATH\z/).sort.map { Steep::Services::SidecarInference.const_get(_1) }

# The order the methods are found in says nothing.
def sorted(found)
  found.is_a?(Hash) ? found.to_h { |key, value| [key, value.is_a?(String) ? value : value.sort] }.sort : found
end

def infer(dir)
  project = Steep::Project.new(steepfile_path: dir + "Steepfile")
  Steep::Project::DSL.parse(project, project.steepfile_path.read, filename: "Steepfile")
  answers = [[:postconditions], %i[contracts specializations]].flat_map { |kinds| kinds.zip(Steep::Services::SidecarInference.new(project).run(*kinds)) }
  written = SIDECARS.to_h { |path| [path.to_s, (dir + path).file? ? (dir + path).read : nil] }
  printed = answers.to_h do |kind, answer|
    found = answer.is_a?(Exception) ? "failed" : answer.found.to_h
    ["found by #{kind}", sorted(found)]
  end
  written.merge(printed)
end
