//! `Project::Pattern`: the paths a target's calls name, and
//! `Services::FileLoader`, which lists them.

use std::path::Path;

use crate::glob;

#[derive(Debug)]
pub struct Pattern {
    pub patterns: Vec<String>,
    ignores: Vec<String>,
    extension: &'static str,
}

impl Pattern {
    pub fn new(patterns: Vec<String>, ignores: Vec<String>, extension: &'static str) -> Pattern {
        Pattern {
            patterns,
            ignores,
            extension,
        }
    }

    /// `=~` of a path relative to the project.
    pub fn matches(&self, path: &str) -> bool {
        self.any(&self.patterns, path) && !self.ignores(path)
    }

    fn ignores(&self, path: &str) -> bool {
        self.any(&self.ignores, path)
    }

    fn any(&self, patterns: &[String], path: &str) -> bool {
        patterns.iter().any(|pattern| {
            glob::fnmatch(pattern, path)
                || glob::fnmatch(&format!("{}**/*{}", prefix(pattern), self.extension), path)
        })
    }

    /// `each_path_in_patterns`: the files below `base`, relative to it,
    /// `given` patterns taking the place of the target's own.
    pub fn paths(&self, base: &Path, given: &[String]) -> Vec<String> {
        let patterns = if given.is_empty() {
            &self.patterns
        } else {
            given
        };
        let mut found = Vec::new();
        for path in patterns
            .iter()
            .flat_map(|pattern| glob::glob(base, pattern))
        {
            let relative = relative(&path, base);
            let absolute = base.join(&path);
            if absolute.is_file() {
                if self.matches(&relative) {
                    found.push(relative);
                }
                continue;
            }
            let dir = if relative == "." {
                String::new()
            } else {
                format!("{relative}/")
            };
            found.extend(
                glob::files_below(&absolute, self.extension)
                    .into_iter()
                    .map(|file| format!("{dir}{file}"))
                    .filter(|file| !self.ignores(file)),
            );
        }
        found
    }
}

/// What a pattern naming a directory has every path below it start with.
fn prefix(pattern: &str) -> String {
    if matches!(pattern, "." | "./") {
        return String::new();
    }
    let pattern = pattern.strip_prefix("./").unwrap_or(pattern);
    format!("{}/", pattern.strip_suffix('/').unwrap_or(pattern))
}

/// `Pathname#relative_path_from` of `path`, itself relative to `base` or
/// absolute.
fn relative(path: &str, base: &Path) -> String {
    let base = base.to_string_lossy();
    let absolute = if path.starts_with('/') {
        clean(path)
    } else {
        clean(&format!("{base}/{path}"))
    };
    let names = |path: &str| -> Vec<String> {
        path.split('/')
            .filter(|n| !n.is_empty())
            .map(str::to_string)
            .collect()
    };
    let (path, base) = (names(&absolute), names(&clean(&base)));
    let common = path.iter().zip(&base).take_while(|(a, b)| a == b).count();
    let up = std::iter::repeat_n("..", base.len() - common);
    let below = path[common..].iter().map(String::as_str);
    let relative: Vec<&str> = up.chain(below).collect();
    if relative.is_empty() {
        ".".to_string()
    } else {
        relative.join("/")
    }
}

/// `Pathname#cleanpath` of an absolute path.
pub fn clean(path: &str) -> String {
    let mut names: Vec<&str> = Vec::new();
    for name in path.split('/') {
        match name {
            "" | "." => {}
            ".." => {
                names.pop();
            }
            _ => names.push(name),
        }
    }
    format!("/{}", names.join("/"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pattern(patterns: &[&str], ignores: &[&str]) -> Pattern {
        let owned = |list: &[&str]| list.iter().map(|s| s.to_string()).collect();
        Pattern::new(owned(patterns), owned(ignores), ".rb")
    }

    #[test]
    fn matches_files_directories_and_globs() {
        let pattern = pattern(&["./app", "lib/a.rb", "x/**/*.erb"], &["app/gen/"]);
        for path in ["app/a.rb", "app/b/c.rb", "lib/a.rb", "x/y/z.erb"] {
            assert!(pattern.matches(path), "{path}");
        }
        for path in ["app/a.erb", "app/gen/a.rb", "lib/b.rb", "application/a.rb"] {
            assert!(!pattern.matches(path), "{path}");
        }
    }

    #[test]
    fn a_path_relative_to_the_project() {
        let base = Path::new("/work/project");
        assert_eq!(relative("app/a.rb", base), "app/a.rb");
        assert_eq!(relative("./app//a.rb", base), "app/a.rb");
        assert_eq!(relative("../lib/a.rb", base), "../lib/a.rb");
        assert_eq!(relative("/work/project/a.rb", base), "a.rb");
        assert_eq!(relative("/other", base), "../../other");
        assert_eq!(relative(".", base), ".");
    }
}
