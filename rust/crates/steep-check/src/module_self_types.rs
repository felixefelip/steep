//! `Source::ModuleSelfTypes` and `Source::ErbSelfTypeResolver`: the
//! annotations `sig/generated/.steep_module_self_types.yml` places on a
//! module's methods, on a DSL block and on a module, and the method an ERB
//! template is the body of.

use steep_syntax::builder::Range;
use steep_syntax::{Child, Tree};

use crate::postconditions::Raw;

pub const SIDECAR_PATH: &str = "sig/generated/.steep_module_self_types.yml";

/// The sidecar, keyed by project-relative source path.
#[derive(Default)]
pub struct ModuleSelfTypes {
    table: Vec<(String, Raw)>,
}

impl ModuleSelfTypes {
    /// `load_table`: a sidecar that is not a hash is no table.
    pub fn from_raw(raw: Option<&Raw>) -> ModuleSelfTypes {
        let table = raw
            .map(|raw| {
                raw.pairs()
                    .iter()
                    .filter_map(|(key, entry)| Some((key.to_s()?, entry.clone())))
                    .collect()
            })
            .unwrap_or_default();
        ModuleSelfTypes { table }
    }

    /// `entry_for`: by the path, the path relative to `cwd`, or the key the
    /// path ends with.
    pub fn entry_for(&self, path: &str, cwd: &str) -> Option<&Raw> {
        let lookup = |key: &str| self.table.iter().find(|(k, _)| k == key).map(|(_, e)| e);
        let prefix = format!("{cwd}/");
        let relative = path.strip_prefix(&prefix).unwrap_or(path);
        lookup(path).or_else(|| lookup(relative)).or_else(|| {
            self.table
                .iter()
                .find(|(k, _)| path.ends_with(&format!("/{k}")))
                .map(|(_, e)| e)
        })
    }
}

/// `self_types_of`: an entry's modules, or its top-level anchor as one.
pub fn self_types_of(entry: &Raw) -> Vec<&Raw> {
    let truthy = |raw: &Raw| !matches!(raw, Raw::Nil | Raw::Bool(false));
    if let Raw::Array(modules) = entry.get("modules") {
        if modules.iter().any(truthy) {
            return modules.iter().collect();
        }
    }
    if truthy(entry.get("anchor")) {
        vec![entry]
    } else {
        Vec::new()
    }
}

/// `Source.parse`'s text before the parse: each module's `defs`, then the
/// entry's `blocks`.
pub fn inject(code: &[u8], path: &str, entry: &Raw) -> Vec<u8> {
    let mut code = code.to_vec();
    for module in self_types_of(entry) {
        let Some(anchor) = module.get("anchor").to_s() else {
            continue;
        };
        code = inject_defs(&code, path, module.get("defs"), &anchor);
    }
    if let Raw::Array(blocks) = entry.get("blocks") {
        code = inject_blocks(&code, path, blocks);
    }
    code
}

fn splice(code: &[u8], mut insertions: Vec<(u32, String)>) -> Vec<u8> {
    insertions.sort_by_key(|(offset, _)| std::cmp::Reverse(*offset));
    let mut out = code.to_vec();
    for (offset, text) in insertions {
        let at = offset as usize;
        out.splice(at..at, text.into_bytes());
    }
    out
}

/// `inject_defs`: `# @type self:` on the signature line of each method the
/// anchored scope defines that `defs` names.
pub fn inject_defs(code: &[u8], path: &str, defs: &Raw, anchor: &str) -> Vec<u8> {
    let Raw::Hash(defs) = defs else {
        return code.to_vec();
    };
    let Ok(Some(root)) = steep_syntax::parse(code, path) else {
        return code.to_vec();
    };
    let Some(scope) = deepest_scope(&root, code, anchor) else {
        return code.to_vec();
    };
    let insertions: Vec<(u32, String)> = statements(scope_body(scope))
        .filter(|stmt| stmt.kind == "def")
        .filter_map(|def| {
            let name = name_of(def)?;
            let ty = defs
                .iter()
                .find(|(key, _)| key.to_s().as_deref() == Some(name.as_str()))
                .map(|(_, ty)| ty)?;
            let ty = ty.str().filter(|t| !t.trim().is_empty())?;
            append_to_line(
                code,
                def_signature_end(def)?,
                &format!("# @type self: {ty}"),
            )
        })
        .collect();
    splice(code, insertions)
}

/// `inject`: the annotation lines written into the source, for a reader
/// that parses a source of its own making. Each declaration of the anchored
/// scope gets the lines its own body lacks, above its `end`; a source with
/// no such scope gets the lines it lacks appended.
pub fn inject_annotations(
    code: &[u8],
    path: &str,
    annotations: &[String],
    anchor: &str,
) -> Vec<u8> {
    let missing: Vec<&String> = annotations
        .iter()
        .filter(|line| !contains(code, line.as_bytes()))
        .collect();
    let appended = || {
        if missing.is_empty() {
            code.to_vec()
        } else {
            append_at_end(code, &missing)
        }
    };
    let Ok(Some(root)) = steep_syntax::parse(code, path) else {
        return appended();
    };
    let mut scopes = scope_nodes(&root, code, anchor);
    if scopes.is_empty() {
        return appended();
    }
    scopes.sort_by_key(|scope| std::cmp::Reverse(expression(scope).map_or(0, |r| r.begin)));
    let mut out = code.to_vec();
    for scope in scopes {
        let Some(own) = own_source(code, scope) else {
            return appended();
        };
        let lines: Vec<&String> = annotations
            .iter()
            .filter(|line| !contains(&own, line.as_bytes()))
            .collect();
        if lines.is_empty() {
            continue;
        }
        out = insert_in_body(&out, code, scope, &lines);
    }
    out
}

fn contains(haystack: &[u8], needle: &[u8]) -> bool {
    needle.is_empty()
        || haystack
            .windows(needle.len())
            .any(|window| window == needle)
}

/// `own_source`: the scope's text without the scopes nested in it.
fn own_source(code: &[u8], scope: &Tree) -> Option<Vec<u8>> {
    let range = expression(scope)?;
    let mut nested = Vec::new();
    for child in &scope.children {
        if let Child::Node(child) = child {
            nested_scopes(child, &mut nested);
        }
    }
    nested.sort_by_key(|r: &Range| std::cmp::Reverse(r.begin));
    let mut text = code[range.begin as usize..range.end as usize].to_vec();
    for inner in nested {
        let from = (inner.begin - range.begin) as usize;
        text.drain(from..from + (inner.end - inner.begin) as usize);
    }
    Some(text)
}

fn nested_scopes(node: &Tree, found: &mut Vec<Range>) {
    if matches!(node.kind, "class" | "module") {
        found.extend(expression(node));
        return;
    }
    for child in &node.children {
        if let Child::Node(child) = child {
            nested_scopes(child, found);
        }
    }
}

/// `insert_in_body`: the lines, indented one level past the declaration,
/// on the line before its `end`. `out` is `code` with only later offsets
/// changed.
fn insert_in_body(out: &[u8], code: &[u8], scope: &Tree, lines: &[&String]) -> Vec<u8> {
    let (Some(range), Some(end)) = (expression(scope), part(scope, "end")) else {
        return append_at_end(out, lines);
    };
    let line_start_of = |offset: u32| {
        code[..offset as usize]
            .iter()
            .rposition(|&b| b == b'\n')
            .map_or(0, |at| at + 1)
    };
    let indent = " ".repeat(range.begin as usize - line_start_of(range.begin) + 2);
    let block: String = lines
        .iter()
        .map(|line| format!("{indent}{line}\n"))
        .collect();
    let at = line_start_of(end.begin);
    let mut result = out[..at].to_vec();
    result.extend_from_slice(block.as_bytes());
    result.extend_from_slice(&out[at..]);
    result
}

/// `append_at_end`: the source with its trailing blank space dropped, a
/// blank line, and the lines.
fn append_at_end(code: &[u8], lines: &[&String]) -> Vec<u8> {
    let kept = code
        .iter()
        .rposition(|b| !b.is_ascii_whitespace() && *b != 0)
        .map_or(0, |at| at + 1);
    let mut out = code[..kept].to_vec();
    out.extend_from_slice(b"\n\n");
    let joined: Vec<&str> = lines.iter().map(|line| line.as_str()).collect();
    out.extend_from_slice(joined.join("\n").as_bytes());
    out.push(b'\n');
    out
}

/// `inject_blocks`: `# @implements` on the opener line of each block call a
/// spec names, and its `# @type self:` on each method the block defines.
fn inject_blocks(code: &[u8], path: &str, blocks: &[Raw]) -> Vec<u8> {
    if blocks.is_empty() {
        return code.to_vec();
    }
    let Ok(Some(root)) = steep_syntax::parse(code, path) else {
        return code.to_vec();
    };
    let mut insertions = Vec::new();
    for spec in blocks {
        let call = spec.get("call").to_s().unwrap_or_default();
        let modules: Vec<String> = match spec.get("implements") {
            Raw::Array(names) => names.iter().filter_map(Raw::to_s).collect(),
            Raw::Nil => Vec::new(),
            other => other.to_s().into_iter().collect(),
        };
        let modules: Vec<String> = modules.into_iter().filter(|m| !m.is_empty()).collect();
        if call.is_empty() || modules.is_empty() {
            continue;
        }
        let implements = format!("# @implements {}", modules.join(", "));
        let self_annotation = spec
            .get("self")
            .to_s()
            .filter(|s| !s.is_empty())
            .map(|ty| format!("# @type self: {ty}"));
        let scope = spec
            .get("in")
            .to_s()
            .filter(|s| !s.is_empty())
            .map(|s| normalize_scope(&s));
        let method = spec.get("method").to_s().filter(|s| !s.is_empty());
        let mut found = Vec::new();
        block_calls(
            &root,
            code,
            &call,
            scope.as_deref(),
            method.as_deref(),
            None,
            None,
            &mut found,
        );
        for block in found {
            let Some(open) = part(block, "begin") else {
                continue;
            };
            let opener = block
                .node(1)
                .filter(|args| args.kind == "args")
                .and_then(expression)
                .map_or(open.end, |args| args.end);
            insertions.extend(append_to_line(code, opener, &implements));
            if let Some(annotation) = &self_annotation {
                for def in statements(block.node(2)).filter(|stmt| stmt.kind == "def") {
                    if let Some(end) = def_signature_end(def) {
                        insertions.extend(append_to_line(code, end, annotation));
                    }
                }
            }
        }
    }
    splice(code, insertions)
}

/// `find_block_calls`: the blocks of calls to `call` with no receiver, or
/// made in the method `method`, written in the scope `scope`.
#[allow(clippy::too_many_arguments)]
fn block_calls<'t>(
    node: &'t Tree,
    code: &[u8],
    call: &str,
    scope: Option<&str>,
    method: Option<&str>,
    path: Option<String>,
    enclosing: Option<String>,
    found: &mut Vec<&'t Tree>,
) {
    let inner = scope_path(node, code, path.clone());
    let inner_def = match node.kind {
        "def" => name_of(node),
        "defs" => crate::construction::sym(node.children.get(1)),
        _ => enclosing.clone(),
    };
    if matches!(node.kind, "block" | "numblock" | "itblock") {
        if let Some(send) = node.node(0).filter(|s| s.kind == "send") {
            let named = crate::construction::sym(send.children.get(1)).as_deref() == Some(call);
            let placed = match method {
                Some(method) => enclosing.as_deref() == Some(method),
                None => send.node(0).is_none(),
            };
            if named && placed && scope.is_none_or(|wanted| path.as_deref() == Some(wanted)) {
                found.push(node);
            }
        }
    }
    for child in &node.children {
        if let Child::Node(child) = child {
            block_calls(
                child,
                code,
                call,
                scope,
                method,
                inner.clone(),
                inner_def.clone(),
                found,
            );
        }
    }
}

/// `scope_path`: the scope a class or module body is in.
fn scope_path(node: &Tree, code: &[u8], path: Option<String>) -> Option<String> {
    if !matches!(node.kind, "class" | "module") {
        return path;
    }
    let Some(name) = node
        .node(0)
        .filter(|c| c.kind == "const")
        .and_then(|c| text(code, c))
    else {
        return path;
    };
    if name.starts_with("::") || name.contains("::") {
        return Some(normalize_scope(&name));
    }
    Some(match path {
        Some(path) => format!("{path}::{name}"),
        None => name,
    })
}

fn normalize_scope(name: &str) -> String {
    let name = name.trim();
    name.strip_prefix("::").unwrap_or(name).to_string()
}

/// `append_to_line`: ` <annotation>` at `offset`, where only blank space
/// follows it on its line.
fn append_to_line(code: &[u8], offset: u32, annotation: &str) -> Option<(u32, String)> {
    let at = offset as usize;
    let newline = code[at..]
        .iter()
        .position(|&b| b == b'\n')
        .map_or(code.len(), |n| at + n);
    let blank = String::from_utf8_lossy(&code[at..newline])
        .trim()
        .is_empty();
    blank.then(|| (offset, format!(" {annotation}")))
}

/// `def_signature_end`: past the parameters, or the name.
fn def_signature_end(def: &Tree) -> Option<u32> {
    def.node(1)
        .and_then(expression)
        .or_else(|| part(def, "name"))
        .map(|range| range.end)
}

fn name_of(def: &Tree) -> Option<String> {
    crate::construction::sym(def.children.first())
}

fn scope_body(scope: &Tree) -> Option<&Tree> {
    scope.node(if scope.kind == "class" { 2 } else { 1 })
}

/// A body's statements, as Prism's `StatementsNode` holds them.
fn statements(body: Option<&Tree>) -> impl Iterator<Item = &Tree> {
    let list: Vec<&Tree> = match body {
        Some(body) if body.kind == "begin" => body
            .children
            .iter()
            .filter_map(|c| match c {
                Child::Node(n) => Some(n),
                _ => None,
            })
            .collect(),
        Some(body) => vec![body],
        None => Vec::new(),
    };
    list.into_iter()
}

/// `find_target_scope` and `deepest_scope_node`: the deepest class or
/// module whose path the anchor names, the first of equally deep ones.
pub fn deepest_scope<'t>(root: &'t Tree, code: &[u8], anchor: &str) -> Option<&'t Tree> {
    let mut found: Option<(usize, &Tree)> = None;
    walk_scopes(root, code, 0, None, &mut |node, depth, nesting| {
        if names(nesting, anchor) && found.is_none_or(|(best, _)| depth > best) {
            found = Some((depth, node));
        }
    });
    found.map(|(_, node)| node)
}

/// `scope_nodes`: the anchored scope and every other declaration of the
/// same path in the file.
pub fn scope_nodes<'t>(root: &'t Tree, code: &[u8], anchor: &str) -> Vec<&'t Tree> {
    let Some(target) = deepest_scope(root, code, anchor) else {
        return Vec::new();
    };
    let mut paths: Vec<(&Tree, String)> = Vec::new();
    walk_scopes(root, code, 0, None, &mut |node, _, nesting| {
        paths.push((node, nesting.to_string()));
    });
    let Some(target_path) = paths
        .iter()
        .find(|(node, _)| std::ptr::eq(*node, target))
        .map(|(_, path)| path.clone())
    else {
        return Vec::new();
    };
    paths
        .into_iter()
        .filter(|(_, path)| *path == target_path)
        .map(|(node, _)| node)
        .collect()
}

fn walk_scopes<'t>(
    node: &'t Tree,
    code: &[u8],
    depth: usize,
    nesting: Option<&str>,
    f: &mut impl FnMut(&'t Tree, usize, &str),
) {
    let mut own = None;
    if matches!(node.kind, "class" | "module") {
        let name = node.node(0).and_then(|c| text(code, c)).unwrap_or_default();
        let name = name.strip_prefix("::").unwrap_or(&name).to_string();
        let path = match nesting {
            Some(outer) => format!("{outer}::{name}"),
            None => name,
        };
        f(node, depth, &path);
        own = Some(path);
    }
    let nesting = own.as_deref().or(nesting);
    for child in &node.children {
        if let Child::Node(child) = child {
            walk_scopes(child, code, depth + 1, nesting, f);
        }
    }
}

/// `names?`: the path is the anchor, or ends with it.
fn names(path: &str, anchor: &str) -> bool {
    let path = path.strip_prefix("::").unwrap_or(path);
    let anchor = anchor.strip_prefix("::").unwrap_or(anchor);
    path == anchor || path.ends_with(&format!("::{anchor}"))
}

/// `scope_annotations`: each module's anchor and the annotation lines the
/// sidecar gives it.
pub fn scope_annotations(entry: &Raw) -> Vec<(String, Vec<String>)> {
    self_types_of(entry)
        .into_iter()
        .filter_map(|module| {
            let anchor = module.get("anchor").to_s()?;
            let lines: Vec<String> = match module.get("annotations") {
                Raw::Array(lines) => lines
                    .iter()
                    .filter_map(|l| l.str().map(str::to_string))
                    .collect(),
                _ => Vec::new(),
            };
            (!lines.is_empty()).then_some((anchor, lines))
        })
        .collect()
}

/// A declared path through a method: the type each parameter has on it,
/// and the `self` it travels with.
pub struct DeclaredPath {
    pub when: Vec<(String, String)>,
    pub self_type: String,
}

/// `paths_of`: the paths declared through `method` of the module named
/// `module_name`, each as its `when` pairs and its `self`.
pub fn paths_of(entry: &Raw, module_name: &str, method: &str) -> Option<Vec<DeclaredPath>> {
    let module = self_types_of(entry).into_iter().find(|m| {
        m.get("anchor")
            .to_s()
            .is_some_and(|anchor| names(module_name, &anchor))
    })?;
    let Raw::Hash(_) = module.get("paths") else {
        return None;
    };
    let Raw::Array(entries) = module.get("paths").get(method) else {
        return None;
    };
    if entries.is_empty() {
        return None;
    }
    entries
        .iter()
        .map(|entry| {
            let Raw::Hash(when) = entry.get("when") else {
                return None;
            };
            let self_type = entry.get("self").str()?.to_string();
            let when = when
                .iter()
                .map(|(k, v)| Some((k.to_s()?, v.to_s().unwrap_or_default())))
                .collect::<Option<Vec<_>>>()?;
            Some(DeclaredPath { when, self_type })
        })
        .collect()
}

/// `ErbSelfTypeResolver.resolve`: the class a template under `app/views/`
/// renders as.
pub fn erb_class(path: &str) -> Option<String> {
    const VIEW_PREFIX: &str = "app/views/";
    if !path.ends_with(".erb") {
        return None;
    }
    let at = path.find(VIEW_PREFIX)?;
    let relative = &path[at + VIEW_PREFIX.len()..];
    let relative = [".html.erb", ".turbo_stream.erb"]
        .iter()
        .find_map(|suffix| relative.strip_suffix(suffix))
        .unwrap_or(relative);
    let mut parts: Vec<&str> = relative.split('/').collect();
    let filename = parts.pop()?;
    let partial = filename.starts_with('_');
    let filename = filename.strip_prefix('_').unwrap_or(filename);
    parts.push(filename);
    let segments: String = parts.iter().map(|segment| camelize(segment)).collect();
    let prefix = if partial { "ERBPartial" } else { "ERB" };
    Some(format!("{prefix}{segments}"))
}

/// `camelize`: each `_`/`-` separated word capitalized.
fn camelize(text: &str) -> String {
    text.split(['_', '-'])
        .map(|word| {
            let mut chars = word.chars();
            match chars.next() {
                Some(first) => first
                    .to_uppercase()
                    .chain(chars.flat_map(char::to_lowercase))
                    .collect(),
                None => String::new(),
            }
        })
        .collect()
}

fn text(code: &[u8], node: &Tree) -> Option<String> {
    let range = expression(node)?;
    Some(String::from_utf8_lossy(&code[range.begin as usize..range.end as usize]).into_owned())
}

fn expression(node: &Tree) -> Option<Range> {
    node.loc.as_ref()?.expression
}

fn part(node: &Tree, name: &str) -> Option<Range> {
    node.loc.as_ref()?.get(name)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entry(pairs: Vec<(&str, Raw)>) -> Raw {
        Raw::Hash(
            pairs
                .into_iter()
                .map(|(k, v)| (Raw::Str(k.to_string()), v))
                .collect(),
        )
    }

    fn s(text: &str) -> Raw {
        Raw::Str(text.to_string())
    }

    #[test]
    fn erb_class_names_templates_and_partials() {
        assert_eq!(
            erb_class("app/views/posts/show.html.erb").as_deref(),
            Some("ERBPostsShow")
        );
        assert_eq!(
            erb_class("app/views/admin/user-posts/_form_fields.turbo_stream.erb").as_deref(),
            Some("ERBPartialAdminUserPostsFormFields")
        );
        assert_eq!(erb_class("lib/views/show.html.erb"), None);
        assert_eq!(erb_class("app/views/posts/show.rb"), None);
    }

    #[test]
    fn inject_annotations_writes_the_lines_above_each_declarations_end() {
        let code = b"module A\n  module B\n  end\nend\nmodule A\n  def x; end\nend\n";
        let lines = vec!["# @type instance: Host".to_string()];
        let out = inject_annotations(code, "a.rb", &lines, "A");
        assert_eq!(
            String::from_utf8(out).unwrap(),
            "module A\n  module B\n  end\n  # @type instance: Host\nend\nmodule A\n  def x; end\n  # @type instance: Host\nend\n"
        );
    }

    #[test]
    fn inject_annotations_skips_a_line_the_scope_already_has() {
        let code = b"module A\n  # @type instance: Host\nend\n";
        let lines = vec!["# @type instance: Host".to_string()];
        assert_eq!(inject_annotations(code, "a.rb", &lines, "A"), code.to_vec());
    }

    #[test]
    fn inject_annotations_appends_where_no_scope_is_named() {
        let code = b"module A\nend\n\n";
        let lines = vec!["# @type instance: Host".to_string()];
        let out = inject_annotations(code, "a.rb", &lines, "B");
        assert_eq!(
            String::from_utf8(out).unwrap(),
            "module A\nend\n\n# @type instance: Host\n"
        );
    }

    #[test]
    fn inject_defs_annotates_the_signature_line_of_named_methods() {
        let code = b"module Outer\n  module Mod\n    def a(x)\n    end\n    def b\n    end\n    def self.c; end\n  end\nend\n";
        let module = entry(vec![
            ("anchor", s("Mod")),
            ("defs", entry(vec![("a", s("singleton(A)")), ("c", s("C"))])),
        ]);
        let sidecar = entry(vec![("modules", Raw::Array(vec![module]))]);
        let out = String::from_utf8(inject(code, "x.rb", &sidecar)).unwrap();
        assert_eq!(
            out,
            "module Outer\n  module Mod\n    def a(x) # @type self: singleton(A)\n    end\n    def b\n    end\n    def self.c; end\n  end\nend\n"
        );
    }

    #[test]
    fn inject_blocks_annotates_the_opener_and_its_methods() {
        let code = b"class Host\n  included do |base|\n    def m; end\n    def n(a)\n    end\n  end\n  other do\n  end\nend\n";
        let block = entry(vec![
            ("call", s("included")),
            ("in", s("::Host")),
            ("implements", s("::Mod")),
            ("self", s("singleton(::Host)")),
        ]);
        let sidecar = entry(vec![("blocks", Raw::Array(vec![block]))]);
        let out = String::from_utf8(inject(code, "x.rb", &sidecar)).unwrap();
        assert_eq!(
            out,
            "class Host\n  included do |base| # @implements ::Mod\n    def m; end\n    def n(a) # @type self: singleton(::Host)\n    end\n  end\n  other do\n  end\nend\n"
        );
    }

    #[test]
    fn scope_nodes_finds_every_declaration_of_the_anchored_path() {
        let code =
            b"module A\n  module B; end\nend\nmodule A\n  module B; end\nend\nmodule B; end\n";
        let root = steep_syntax::parse(code, "x.rb").unwrap().unwrap();
        let nodes = scope_nodes(&root, code, "B");
        let starts: Vec<u32> = nodes
            .iter()
            .map(|n| n.loc.as_ref().unwrap().expression.unwrap().begin)
            .collect();
        assert_eq!(starts, vec![11, 40]);
    }
}
