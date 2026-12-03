# The canonical text the Rust port is checked against: one rendering of RBS
# types, declarations and members that `steep-rbs` writes byte for byte.
#
# Types render as `(kind atom kid kid …)`. Atoms never depend on Ruby's
# `inspect`, so the Rust side does not have to reproduce it.
module Canon
  Ty = RBS::Types
  module_function

  # A literal value: `i:1`, `s:text`, `y:name`, `b:true`.
  def value(value)
    case value
    when Integer then "i:#{value}"
    when String then "s:#{escape(value)}"
    when Symbol then "y:#{escape(value.to_s)}"
    when true, false then "b:#{value}"
    else raise "unexpected literal #{value.inspect}"
    end
  end

  def escape(text) = text.gsub("\\", "\\\\\\\\").gsub("\n", "\\n").gsub("\t", "\\t").gsub("(", "\\(").gsub(")", "\\)").gsub(" ", "\\s").gsub(",", "\\c").gsub("?", "\\q")

  def flag(bool) = bool ? "1" : "0"

  def describe(type)
    case type
    when RBS::MethodType
      ["MethodType", "#{type.type_params.map(&:name).join(",")}|#{flag(type.block)}", [*type.type_params, type.type, *(type.block ? [type.block] : [])]]
    when RBS::AST::TypeParam
      bounds = [type.upper_bound_type, type.lower_bound_type, type.default_type]
      ["TypeParam", "#{type.name}|#{type.variance}|#{flag(type.unchecked?)}|#{bounds.map { flag(_1) }.join}", bounds.compact]
    when Ty::ClassInstance then ["ClassInstance", type.name.to_s, type.args]
    when Ty::Interface then ["Interface", type.name.to_s, type.args]
    when Ty::Alias then ["Alias", type.name.to_s, type.args]
    when Ty::ClassSingleton then ["ClassSingleton", type.name.to_s, type.args]
    when Ty::Variable then ["Variable", type.name.to_s, []]
    when Ty::Optional then ["Optional", "", [type.type]]
    when Ty::Union then ["Union", "", type.types]
    when Ty::Intersection then ["Intersection", "", type.types]
    when Ty::Tuple then ["Tuple", "", type.types]
    when Ty::Record
      fields = type.all_fields
      ["Record", fields.map { |key, (_, required)| "#{value(key)}#{required ? "" : "?"}" }.join(","), fields.values.map(&:first)]
    when Ty::Literal then ["Literal", value(type.literal), []]
    when Ty::Proc then ["Proc", "#{flag(type.block)}#{flag(type.self_type)}", [type.type, *(type.block ? [type.block] : []), *(type.self_type ? [type.self_type] : [])]]
    when Ty::Function
      params = [*type.required_positionals, *type.optional_positionals, *(type.rest_positionals ? [type.rest_positionals] : []), *type.trailing_positionals,
                *type.required_keywords.values, *type.optional_keywords.values, *(type.rest_keywords ? [type.rest_keywords] : [])]
      shape = [
        type.required_positionals.size, type.optional_positionals.size, flag(type.rest_positionals), type.trailing_positionals.size,
        type.required_keywords.keys.join(","), type.optional_keywords.keys.join(","), flag(type.rest_keywords),
        params.map { _1.name ? _1.name.to_s : "~" }.join(",")
      ].join("|")
      ["Function", shape, [*params.map(&:type), type.return_type]]
    when Ty::UntypedFunction then ["UntypedFunction", "", [type.return_type]]
    when Ty::Block then ["Block", "#{flag(type.required)}#{flag(type.self_type)}", [type.type, *(type.self_type ? [type.self_type] : [])]]
    when Ty::Bases::Base then [type.class.name.split("::").last, "", []]
    else raise "unexpected type #{type.class}"
    end
  end

  def type(type, out = +"")
    kind, atom, kids = describe(type)
    out << "(" << kind << " " << atom
    kids.each { |kid| out << " "; type(kid, out) }
    out << ")"
  end

  def types(list) = "[#{list.map { type(_1) }.join(" ")}]"

  def applied(name, args) = "#{name}#{types(args)}"

  def ivar(member)
    case member.ivar_name
    when false then "~"
    when nil then "-"
    else member.ivar_name.to_s
    end
  end

  # A definition RBS's DefinitionBuilder built: each method, by name, with its
  # accessibility, the method it aliases, and every type it has with where the
  # type is declared and implemented; then the instance and class variables.
  def definition(defn)
    out = +""
    defn.methods.keys.sort.each do |name|
      method = defn.methods[name]
      out << name.to_s << "=" << method.accessibility.to_s << "|" << (method.alias_member ? method.alias_member.old_name.to_s : "-") << "|"
      method.defs.each do |type_def|
        type(type_def.type, out)
        out << "@" << type_def.defined_in.to_s << ">" << (type_def.implemented_in || "-").to_s << ";"
      end
      out << "\n"
    end
    { "IV" => defn.instance_variables, "CV" => defn.class_variables }.each do |tag, variables|
      variables.keys.sort.each do |name|
        variable = variables[name]
        out << tag << " " << name.to_s << ":"
        type(variable.type, out)
        out << "@" << variable.declared_in.to_s << "\n"
      end
    end
    out
  end

  # Every declaration and member of a parsed file, one per line, nested ones
  # indented under their declaration.
  def signature(dirs, decls)
    out = +""
    dirs.each do |dir|
      case dir
      when RBS::AST::Directives::Use
        clauses = dir.clauses.map do |clause|
          case clause
          when RBS::AST::Directives::Use::SingleClause then clause.new_name ? "#{clause.type_name} as #{clause.new_name}" : clause.type_name.to_s
          else "#{clause.namespace}*"
          end
        end
        out << "use " << clauses.join(", ") << "\n"
      else
        out << "resolve_type_names " << dir.value.to_s << "\n"
      end
    end
    decls.each { |decl| declaration(decl, out, "") }
    out
  end

  def declaration(decl, out, indent)
    case decl
    when RBS::AST::Declarations::Class
      super_class = decl.super_class ? applied(decl.super_class.name, decl.super_class.args) : "-"
      out << indent << "class " << decl.name.to_s << " " << types(decl.type_params) << " < " << super_class << "\n"
      body(decl, out, indent)
    when RBS::AST::Declarations::Module
      self_types = decl.self_types.map { applied(_1.name, _1.args) }.join(" ")
      out << indent << "module " << decl.name.to_s << " " << types(decl.type_params) << " self " << self_types << "\n"
      body(decl, out, indent)
    when RBS::AST::Declarations::Interface
      out << indent << "interface " << decl.name.to_s << " " << types(decl.type_params) << "\n"
      body(decl, out, indent)
    when RBS::AST::Declarations::TypeAlias
      out << indent << "type " << decl.name.to_s << " " << types(decl.type_params) << " = " << type(decl.type) << "\n"
    when RBS::AST::Declarations::Constant then out << indent << "const " << decl.name.to_s << " " << type(decl.type) << "\n"
    when RBS::AST::Declarations::Global then out << indent << "global " << decl.name.to_s << " " << type(decl.type) << "\n"
    when RBS::AST::Declarations::ClassAlias then out << indent << "class_alias " << decl.new_name.to_s << " " << decl.old_name.to_s << "\n"
    when RBS::AST::Declarations::ModuleAlias then out << indent << "module_alias " << decl.new_name.to_s << " " << decl.old_name.to_s << "\n"
    else member(decl, out, indent)
    end
  end

  def body(decl, out, indent)
    decl.members.each { |member| declaration(member, out, "#{indent}  ") }
    out << indent << "end\n"
  end

  def member(member, out, indent)
    case member
    when RBS::AST::Members::MethodDefinition
      out << indent << "def " << member.kind.to_s << " " << member.name.to_s << " " << (member.visibility || "-").to_s << " " << flag(member.overloading?) << "\n"
      member.overloads.each { |overload| out << indent << "  | " << type(overload.method_type) << "\n" }
    when RBS::AST::Members::AttrReader, RBS::AST::Members::AttrWriter, RBS::AST::Members::AttrAccessor
      which = member.class.name.split("::").last.sub("Attr", "attr_").downcase
      out << indent << which << " " << member.kind.to_s << " " << member.name.to_s << " " << ivar(member) << " " << (member.visibility || "-").to_s << " " << type(member.type) << "\n"
    when RBS::AST::Members::Alias then out << indent << "alias " << member.kind.to_s << " " << member.new_name.to_s << " " << member.old_name.to_s << "\n"
    when RBS::AST::Members::Include then out << indent << "include " << applied(member.name, member.args) << "\n"
    when RBS::AST::Members::Extend then out << indent << "extend " << applied(member.name, member.args) << "\n"
    when RBS::AST::Members::Prepend then out << indent << "prepend " << applied(member.name, member.args) << "\n"
    when RBS::AST::Members::InstanceVariable then out << indent << "ivar " << member.name.to_s << " " << type(member.type) << "\n"
    when RBS::AST::Members::ClassInstanceVariable then out << indent << "civar " << member.name.to_s << " " << type(member.type) << "\n"
    when RBS::AST::Members::ClassVariable then out << indent << "cvar " << member.name.to_s << " " << type(member.type) << "\n"
    when RBS::AST::Members::Public then out << indent << "public\n"
    when RBS::AST::Members::Private then out << indent << "private\n"
    else raise "unexpected member #{member.class}"
    end
  end
end
