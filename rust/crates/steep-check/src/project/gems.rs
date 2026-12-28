//! The gems a project's Ruby finds, as RubyGems tells them: under Bundler,
//! the ones its lockfile names.

use std::cmp::Ordering;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const LISTING: &str =
    r#"Gem::Specification.stubs.each { |s| puts [s.name, s.version, s.full_gem_path].join("\t") }"#;

#[derive(Debug, Default)]
pub struct Gems(Vec<Gem>);

#[derive(Debug)]
pub struct Gem {
    pub name: String,
    pub version: Version,
    pub dir: PathBuf,
}

impl Gems {
    /// Asks the `ruby` a command run in `dir` finds, in this process's
    /// environment.
    pub fn installed(dir: &Path) -> Result<Gems, String> {
        let output = Command::new("ruby")
            .args(["-e", LISTING])
            .current_dir(dir)
            .stderr(Stdio::inherit())
            .output()
            .map_err(|error| format!("cannot run ruby: {error}"))?;
        if !output.status.success() {
            return Err("ruby could not list the installed gems".to_string());
        }
        Ok(Gems::listed(&String::from_utf8_lossy(&output.stdout)))
    }

    fn listed(text: &str) -> Gems {
        let gems = text.lines().filter_map(|line| {
            let mut fields = line.splitn(3, '\t');
            Some(Gem {
                name: fields.next()?.to_string(),
                version: Version::parse(fields.next()?)?,
                dir: PathBuf::from(fields.next()?),
            })
        });
        Gems(gems.collect())
    }

    /// `Gem::Specification.find_by_name`: the latest one, a prerelease only
    /// where there is no other.
    pub fn find(&self, name: &str, version: Option<&str>) -> Option<&Gem> {
        let version = match version {
            Some(version) => Some(Version::parse(version)?),
            None => None,
        };
        self.0
            .iter()
            .filter(|gem| gem.name == name)
            .filter(|gem| version.as_ref().is_none_or(|v| *v == gem.version))
            .max_by_key(|gem| (!gem.version.prerelease(), &gem.version))
    }

    /// `EnvironmentLoader.gem_sig_path`: the gem and its `sig` directory.
    pub fn signatures(&self, name: &str, version: Option<&str>) -> Option<(&Gem, PathBuf)> {
        let gem = self.find(name, version)?;
        let sig = gem.dir.join("sig");
        sig.is_dir().then_some((gem, sig))
    }
}

/// `Gem::Version`.
#[derive(Clone, Debug)]
pub struct Version {
    text: String,
    segments: Vec<Segment>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Segment {
    Letters(String),
    Number(u64),
}

impl Version {
    /// `None` where `Gem::Version.correct?` is false.
    pub fn parse(text: &str) -> Option<Version> {
        let text = text.trim();
        let (release, suffix) = match text.split_once('-') {
            Some((release, suffix)) => (release, Some(suffix)),
            None => (text, None),
        };
        let numbered = release
            .split('.')
            .next()
            .is_some_and(|first| !first.is_empty() && first.bytes().all(|b| b.is_ascii_digit()));
        let word = |part: &str, dash: bool| {
            !part.is_empty()
                && part
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || (dash && b == b'-'))
        };
        let correct = numbered
            && release.split('.').all(|part| word(part, false))
            && suffix.is_none_or(|suffix| suffix.split('.').all(|part| word(part, true)));
        (correct || text.is_empty()).then(|| Version {
            text: text.to_string(),
            segments: segments(&text.replace('-', ".pre.")),
        })
    }

    pub fn prerelease(&self) -> bool {
        self.segments
            .iter()
            .any(|segment| matches!(segment, Segment::Letters(_)))
    }

    /// `release`: the version without what makes it a prerelease.
    pub fn release(&self) -> Version {
        let numbers = self
            .segments
            .iter()
            .take_while(|segment| matches!(segment, Segment::Number(_)))
            .cloned();
        Version {
            text: self.text.clone(),
            segments: numbers.collect(),
        }
    }

    pub fn as_str(&self) -> &str {
        &self.text
    }
}

/// The runs of digits and of letters in `text`.
fn segments(text: &str) -> Vec<Segment> {
    let mut found: Vec<String> = Vec::new();
    let mut last = None;
    for c in text.chars() {
        let class = c.is_ascii_alphanumeric().then(|| c.is_ascii_digit());
        if class.is_some() {
            if class != last {
                found.push(String::new());
            }
            found.last_mut().expect("a segment").push(c);
        }
        last = class;
    }
    let segment = |run: String| run.parse().map_or(Segment::Letters(run), Segment::Number);
    found.into_iter().map(segment).collect()
}

/// A missing segment counts as zero.
impl Ord for Version {
    fn cmp(&self, other: &Version) -> Ordering {
        let at = |version: &Version, index: usize| {
            let segment = version.segments.get(index).cloned();
            segment.unwrap_or(Segment::Number(0))
        };
        (0..self.segments.len().max(other.segments.len()))
            .map(|index| at(self, index).cmp(&at(other, index)))
            .find(|order| order.is_ne())
            .unwrap_or(Ordering::Equal)
    }
}

impl PartialOrd for Version {
    fn partial_cmp(&self, other: &Version) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for Version {
    fn eq(&self, other: &Version) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for Version {}

#[cfg(test)]
mod tests {
    use super::*;

    fn version(text: &str) -> Version {
        Version::parse(text).expect("a version")
    }

    #[test]
    fn orders_versions() {
        let ordered = [
            "0.9", "1.0.a", "1.0.b1", "1.0.0", "1.0.1", "1.2", "1.10", "2",
        ];
        for pair in ordered.windows(2) {
            assert!(version(pair[0]) < version(pair[1]), "{pair:?}");
        }
        assert_eq!(version("1.0"), version("1"));
        assert!(version("1.0-beta") < version("1.0"));
        assert_eq!(version("4.1.0.pre.2").release(), version("4.1"));
        for text in ["a", "1..2", "1.", ".gitkeep", "_test", "1.0_1"] {
            assert!(Version::parse(text).is_none(), "{text}");
        }
    }

    #[test]
    fn finds_the_latest_release() {
        let gems =
            Gems::listed("rbs\t4.2.0\t/a\nrbs\t4.10.0\t/b\nrbs\t5.0.0.pre\t/c\nx\t1.pre\t/d\n");
        let dir = |name, version| gems.find(name, version).map(|gem| gem.dir.as_path());
        assert_eq!(dir("rbs", None), Some(Path::new("/b")));
        assert_eq!(dir("rbs", Some("4.2")), Some(Path::new("/a")));
        assert_eq!(dir("rbs", Some("1")), None);
        assert_eq!(dir("x", None), Some(Path::new("/d")));
    }
}
