//! RBS signatures for the Rust port (felixefelip/steep#818), read with the
//! official parser (`ruby-rbs`, the C parser RBS itself uses).

pub mod ast;
pub mod canonical;
pub mod constant_resolver;
pub mod definition;
pub mod env;
pub mod fragment;
mod interface_types;
pub mod loading;
pub mod render;

use std::collections::BTreeMap;

use ruby_rbs::node::{parse, Node};

/// What a signature file declares, counted by kind: declarations, the members
/// of class, module and interface bodies (nested declarations included),
/// method overloads, and `use` directives.
pub type Summary = BTreeMap<&'static str, usize>;

pub fn summarize(source: &str) -> Result<Summary, String> {
    let signature = parse(source)?;
    let mut summary = Summary::new();
    for declaration in signature.declarations().iter() {
        count(&declaration, &mut summary)?;
    }
    let directives = signature.directives().iter().count();
    if directives > 0 {
        summary.insert("use", directives);
    }
    if resolve_type_names(source).is_some() {
        summary.insert("resolve_type_names", 1);
    }
    Ok(summary)
}

/// The value of a `# resolve-type-names: true|false` comment opening the
/// file, which RBS reads outside its C parser (`Parser.magic_comment`).
pub fn resolve_type_names(source: &str) -> Option<bool> {
    let rest = source.strip_prefix('#')?.trim_start();
    let rest = rest.strip_prefix("resolve-type-names")?.trim_start();
    let rest = rest.strip_prefix(':')?;
    let value = rest.trim_start();
    if value.len() == rest.len() {
        return None;
    }
    let (value, after) = if let Some(after) = value.strip_prefix("true") {
        (true, after)
    } else {
        (false, value.strip_prefix("false")?)
    };
    (after.is_empty() || after.starts_with('\n')).then_some(value)
}

fn count(node: &Node<'_>, summary: &mut Summary) -> Result<(), String> {
    let kind = match node {
        Node::Class(_) => "class",
        Node::Module(_) => "module",
        Node::Interface(_) => "interface",
        Node::TypeAlias(_) => "type_alias",
        Node::Constant(_) => "constant",
        Node::Global(_) => "global",
        Node::ClassAlias(_) => "class_alias",
        Node::ModuleAlias(_) => "module_alias",
        Node::MethodDefinition(_) => "def",
        Node::AttrReader(_) => "attr_reader",
        Node::AttrWriter(_) => "attr_writer",
        Node::AttrAccessor(_) => "attr_accessor",
        Node::Alias(_) => "alias",
        Node::Include(_) => "include",
        Node::Extend(_) => "extend",
        Node::Prepend(_) => "prepend",
        Node::InstanceVariable(_) => "ivar",
        Node::ClassInstanceVariable(_) => "civar",
        Node::ClassVariable(_) => "cvar",
        Node::Public(_) => "public",
        Node::Private(_) => "private",
        _ => return Err("unexpected node in a signature body".to_string()),
    };
    *summary.entry(kind).or_default() += 1;
    let members = match node {
        Node::Class(class) => Some(class.members()),
        Node::Module(module) => Some(module.members()),
        Node::Interface(interface) => Some(interface.members()),
        Node::MethodDefinition(method) => {
            *summary.entry("overload").or_default() += method.overloads().iter().count();
            None
        }
        _ => None,
    };
    for member in members.iter().flat_map(|list| list.iter()) {
        count(&member, summary)?;
    }
    Ok(())
}

/// `kind=count,kind=count`, kinds sorted, as `scripts/parse_summary.rb` writes it.
pub fn render(summary: &Summary) -> String {
    summary
        .iter()
        .map(|(kind, n)| format!("{kind}={n}"))
        .collect::<Vec<_>>()
        .join(",")
}

#[cfg(test)]
mod tests {
    use super::*;

    const SOURCE: &str = "use Foo::Bar
module M
  def self.x: () -> void
end
class C[T] < Object
  include M
  attr_reader a: T
  @b: Integer
  private
  def f: () -> T
       | (Integer) -> T
  alias g f
  class Inner
  end
end
interface _I
  def each: () -> void
end
type t = Integer | String
X: Integer
";

    #[test]
    fn counts_declarations_members_and_overloads() {
        let summary = summarize(SOURCE).unwrap();

        assert_eq!(
            render(&summary),
            "alias=1,attr_reader=1,class=2,constant=1,def=3,include=1,interface=1,ivar=1,module=1,overload=4,private=1,type_alias=1,use=1"
        );
    }

    #[test]
    fn reads_the_resolve_type_names_comment_only_where_it_opens_the_file() {
        assert_eq!(
            resolve_type_names("# resolve-type-names: false\nclass A\nend\n"),
            Some(false)
        );
        assert_eq!(
            resolve_type_names("#resolve-type-names :  true\n"),
            Some(true)
        );
        assert_eq!(resolve_type_names("# resolve-type-names:false\n"), None);
        assert_eq!(
            resolve_type_names("class A\nend\n# resolve-type-names: false\n"),
            None
        );
        assert_eq!(resolve_type_names("# resolve-type-names: falsey\n"), None);
    }

    #[test]
    fn a_syntax_error_is_an_error() {
        assert!(summarize("class C\n  def f: (\nend\n").is_err());
    }
}
