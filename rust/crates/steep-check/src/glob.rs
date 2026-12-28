//! `Dir.glob` and `File.fnmatch(…, File::FNM_PATHNAME)`, as Ruby matches
//! them.

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

/// `File.fnmatch(pattern, path, File::FNM_PATHNAME)`.
pub fn fnmatch(pattern: &str, path: &str) -> bool {
    let segments: Vec<&str> = pattern.split('/').collect();
    let names: Vec<&str> = path.split('/').collect();
    match_segments(&segments, &names)
}

fn match_segments(segments: &[&str], names: &[&str]) -> bool {
    match (segments, names) {
        ([], []) => true,
        (["**", rest @ ..], _) if !rest.is_empty() => (0..names.len())
            .take_while(|&skipped| names[..skipped].iter().all(|name| !name.starts_with('.')))
            .any(|skipped| match_segments(rest, &names[skipped..])),
        ([segment, rest @ ..], [name, others @ ..]) => {
            match_name(segment, name) && match_segments(rest, others)
        }
        _ => false,
    }
}

/// Whether `pattern`, with no `/` in it, matches `name`: a wildcard does not
/// match a leading period.
fn match_name(pattern: &str, name: &str) -> bool {
    let pattern: Vec<char> = pattern.chars().collect();
    let name: Vec<char> = name.chars().collect();
    let literal = match pattern[..] {
        ['\\', first, ..] | [first, ..] => first,
        [] => '\0',
    };
    if name.first() == Some(&'.') && literal != '.' {
        return false;
    }
    match_chars(&pattern, &name)
}

fn match_chars(pattern: &[char], name: &[char]) -> bool {
    match pattern {
        [] => name.is_empty(),
        ['*', rest @ ..] => (0..=name.len()).any(|at| match_chars(rest, &name[at..])),
        ['?', rest @ ..] => !name.is_empty() && match_chars(rest, &name[1..]),
        ['[', rest @ ..] => name.split_first().is_some_and(|(&c, others)| {
            bracket(rest, c).is_some_and(|rest| match_chars(rest, others))
        }),
        ['\\', c, rest @ ..] | [c, rest @ ..] => {
            name.first() == Some(c) && match_chars(rest, &name[1..])
        }
    }
}

/// What follows the set `pattern` starts inside of, where it has `c`.
fn bracket(pattern: &[char], c: char) -> Option<&[char]> {
    let (negated, mut rest) = match pattern {
        ['!' | '^', rest @ ..] => (true, rest),
        _ => (false, pattern),
    };
    let mut found = false;
    loop {
        if let [']', after @ ..] = rest {
            return (found != negated).then_some(after);
        }
        let first;
        (first, rest) = escaped(rest)?;
        let mut last = first;
        if let ['-', after @ ..] = rest {
            if after.first() != Some(&']') {
                (last, rest) = escaped(after)?;
            }
        }
        found |= (first..=last).contains(&c);
    }
}

fn escaped(text: &[char]) -> Option<(char, &[char])> {
    match text {
        ['\\', c, rest @ ..] | [c, rest @ ..] => Some((*c, rest)),
        [] => None,
    }
}

/// `Dir.glob(pattern, base: base)`: the paths the pattern matches, in the
/// order Ruby lists them, a repeated `/` written once. `**/` alone does not
/// list the base, which Ruby writes as `/`.
pub fn glob(base: &Path, pattern: &str) -> Vec<String> {
    let mut found = Vec::new();
    for pattern in expand_braces(pattern) {
        let (root, relative) = match pattern.strip_prefix('/') {
            Some(relative) => ("/", relative),
            None => ("", pattern.as_str()),
        };
        if relative.is_empty() {
            continue;
        }
        let segments: Vec<&str> = relative.split('/').filter(|s| !s.is_empty()).collect();
        let mut matched = BTreeSet::new();
        let directories = relative.ends_with('/');
        walk(
            &base.join(root),
            &mut Vec::new(),
            &segments,
            directories,
            &mut matched,
        );
        found.extend(matched.into_iter().map(|names: Vec<String>| {
            let suffix = if directories { "/" } else { "" };
            format!("{root}{}{suffix}", names.join("/"))
        }));
    }
    found
}

/// The files `extension` ends below `dir`, each relative to it:
/// `dir.glob("**/*<extension>")`.
pub fn files_below(dir: &Path, extension: &str) -> Vec<String> {
    let mut found = glob(dir, &format!("**/*{extension}"));
    found.retain(|path| dir.join(path).is_file());
    found
}

fn walk(
    dir: &Path,
    names: &mut Vec<String>,
    segments: &[&str],
    directories: bool,
    matched: &mut BTreeSet<Vec<String>>,
) {
    let Some((&segment, rest)) = segments.split_first() else {
        if !directories || dir.is_dir() {
            matched.insert(names.clone());
        }
        return;
    };
    let mut descend = |name: String, segments: &[&str]| {
        let below = dir.join(&name);
        names.push(name);
        walk(&below, names, segments, directories, matched);
        names.pop();
    };
    if segment == "**" && (directories || !rest.is_empty()) {
        for (name, kind) in entries(dir) {
            if kind.is_dir() && !name.starts_with('.') {
                descend(name, segments);
            }
        }
        // `**/` alone matches every directory below, not the base itself.
        if !rest.is_empty() || !names.is_empty() {
            walk(dir, names, rest, directories, matched);
        }
    } else if segment.contains(['*', '?', '[']) {
        for (name, _) in entries(dir) {
            if match_name(segment, &name) {
                descend(name, rest);
            }
        }
    } else {
        let name = unescaped(segment);
        if fs::symlink_metadata(dir.join(&name)).is_ok() {
            descend(name, rest);
        }
    }
}

fn entries(dir: &Path) -> Vec<(String, fs::FileType)> {
    let Ok(entries) = fs::read_dir(dir) else {
        return Vec::new();
    };
    entries
        .flatten()
        .filter_map(|entry| {
            Some((
                entry.file_name().into_string().ok()?,
                entry.file_type().ok()?,
            ))
        })
        .collect()
}

fn unescaped(segment: &str) -> String {
    let mut out = String::new();
    let mut chars = segment.chars();
    while let Some(c) = chars.next() {
        out.push(if c == '\\' {
            chars.next().unwrap_or(c)
        } else {
            c
        });
    }
    out
}

/// `ruby_brace_expand`.
fn expand_braces(pattern: &str) -> Vec<String> {
    let mut depth = 0;
    let mut open = None;
    let mut commas = Vec::new();
    let mut chars = pattern.char_indices();
    while let Some((at, c)) = chars.next() {
        match c {
            '\\' => {
                chars.next();
            }
            '{' => {
                depth += 1;
                if depth == 1 {
                    open = Some(at);
                }
            }
            ',' if depth == 1 => commas.push(at),
            '}' if depth > 0 => {
                depth -= 1;
                if depth > 0 {
                    continue;
                }
                let mut start = open.expect("the opening brace") + 1;
                let (before, after) = (&pattern[..start - 1], &pattern[at + 1..]);
                return commas
                    .into_iter()
                    .chain([at])
                    .flat_map(|end| {
                        let choice = &pattern[start..end];
                        start = end + 1;
                        expand_braces(&format!("{before}{choice}{after}"))
                    })
                    .collect();
            }
            _ => {}
        }
    }
    vec![pattern.to_string()]
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A tree, and what `scripts/glob_cases.rb` has Ruby match in it.
    const CASES: &str = include_str!("glob_cases.txt");

    #[test]
    fn matches_what_ruby_matches() {
        let base = std::env::temp_dir().join(format!("steep-glob-{}", std::process::id()));
        fs::create_dir_all(&base).expect("the tree");
        let mut count = 0;
        for line in CASES.lines() {
            let fields: Vec<&str> = line.split('\t').collect();
            match fields[..] {
                ["P", path] => {
                    let path = base.join(path);
                    fs::create_dir_all(path.parent().expect("a directory")).expect("the tree");
                    fs::write(path, "").expect("a file");
                }
                ["L", path, to] => {
                    std::os::unix::fs::symlink(to, base.join(path)).expect("a link");
                }
                ["F", pattern, path, expected] => {
                    assert_eq!(
                        fnmatch(pattern, path),
                        expected == "true",
                        "{pattern:?} {path:?}"
                    );
                    count += 1;
                }
                ["G", pattern, ref expected @ ..] => {
                    assert_eq!(glob(&base, pattern), expected, "{pattern:?}");
                    count += 1;
                }
                _ => panic!("{line:?}"),
            }
        }
        fs::remove_dir_all(&base).expect("the tree");
        assert!(count > 500, "{count} cases");
    }
}
