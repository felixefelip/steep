class PostsController
  def set_post
    @post = Post.new
  end

  def show
    @post.title
  end

  def edit
    @post.title
  end

  def index
    Current.user.name
  end

  def missing
    Current.user.name
  end
end

class Post
  def publish
    title.size
  end

  def draft
    title
  end
end
