class Report
  attr_reader :doc

  def call
    load_doc
    read_doc
  end

  private

  def load_doc
    @doc = "doc"
  end

  def read_doc
    doc
  end
end

Report.new.call
