class Post
  def greet
    user.name
    "ok"
  end

  def assignments
    Proxy.new(self)
  end

  def author_name
    user.name
  end
end

module Post::Exportable
  # @type instance: ::Post & ::Post::Exportable

  def export_name
    user.full_name
  end
end

class Proxy
  def initialize(owner)
    @owner = owner
    probe
  end

  def owner
    @owner
  end

  def probe
    owner.user.name
    "ok"
  end

  def owner_greeting
    @owner.greet
  end

  def show
    self.owner_greeting
  end
end

module Card::Exportable
  # @type instance: ::Card & ::Card::Exportable

  def export
    export_user(creator)
  end

  def export_user(user)
    user.id
  end
end

class Notification
  def user_full_name
    _ = user
    _.full_name
  end

  def self.call_user_full_name
    notification = last!
    notification.user_full_name
  end
end

class Record
  def save
    post.user.name
    true
  end
end

class Builder
  def build
    record = Record.new
    record.post = owner
    record
  end

  def create
    record = build
    record.save
    record
  end
end

class Client
  def run(post)
    post.greet
    post.export_name
    post.assignments
  end

  def run_card(card)
    card.export
  end

  def checked(post)
    if post.user
      post.greet
    end
  end

  def unchecked(post)
    post.greet
  end

  def written(post, user)
    post.user = user
    post.greet
  end

  def notify
    Notification.call_user_full_name
  end

  def author(post)
    if post.user
      post.author_name
    end
  end

  def probe_assignments(post)
    if post.user
      post.assignments.probe
    end
  end
end
