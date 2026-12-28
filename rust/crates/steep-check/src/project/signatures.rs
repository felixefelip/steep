//! The signature files of what a target's libraries name, in the order
//! `RBS::EnvironmentLoader` loads them: core, then each library's.

use std::fs;
use std::path::{Path, PathBuf};

use steep_types::collections::HashMap;

use super::gems::{Gems, Version};
use super::steepfile::{Collection, Libraries};
use crate::glob;
use crate::postconditions::Raw;
use crate::yaml_read;

/// `RBS::Collection::Config::PATH`.
const COLLECTION: &str = "rbs_collection.yaml";
/// What `rbs collection install` leaves in each gem it copies from git.
const METADATA: &str = ".rbs_meta.yaml";

/// The files `Target.construct_env_loader`'s loader reads.
pub fn files(base_dir: &Path, libraries: &Libraries, gems: &Gems) -> Result<Vec<PathBuf>, String> {
    let rbs = &gems
        .find("rbs", None)
        .ok_or("the rbs gem is not installed")?
        .dir;
    let mut loader = Loader {
        gems,
        bundled: Repository::default(),
        repository: Repository::default(),
        libraries: Vec::new(),
    };
    loader.bundled.add(&rbs.join("stdlib"))?;
    match &libraries.stdlib_root {
        Some(root) => loader.repository.add(&base_dir.join(root))?,
        None => loader.repository.add(&rbs.join("stdlib"))?,
    }
    for path in &libraries.repositories {
        loader.repository.add(&base_dir.join(path))?;
    }
    for library in &libraries.names {
        let (name, version) = match library.split_once(':') {
            Some((name, version)) => (name, Some(version)),
            None => (library.as_str(), None),
        };
        loader.add(name, version);
    }
    if let Some(path) = collection_config(base_dir, &libraries.collection) {
        loader.add_collection(&path)?;
    }

    let core = match &libraries.core_root {
        Some(root) => base_dir.join(root),
        None => rbs.join("core"),
    };
    let mut dirs = vec![core];
    for (name, version) in &loader.libraries {
        let version = version.as_deref();
        let dir = gems
            .signatures(name, version)
            .map(|(_, dir)| dir)
            .or_else(|| loader.repository.find(name, version));
        dirs.push(dir.ok_or_else(|| {
            let version = version.unwrap_or("[nil]");
            format!("Cannot find type definitions for library: {name} ({version})")
        })?);
    }
    Ok(dirs.iter().flat_map(|dir| below(dir)).collect())
}

/// `FileFinder.each_file(dir, skip_hidden: true)`.
fn below(dir: &Path) -> Vec<PathBuf> {
    let mut paths = glob::files_below(dir, ".rbs");
    paths.retain(|path| {
        let directory = path.rsplit_once('/').map_or("", |(directory, _)| directory);
        !directory.split('/').any(|name| name.starts_with('_'))
    });
    paths.sort();
    paths.iter().map(|path| dir.join(path)).collect()
}

struct Loader<'g> {
    gems: &'g Gems,
    /// The signatures the rbs gem ships, which name the libraries a library
    /// needs.
    bundled: Repository,
    repository: Repository,
    libraries: Vec<(String, Option<String>)>,
}

impl Loader<'_> {
    /// A library and the ones its `manifest.yaml` depends on.
    fn add(&mut self, name: &str, version: Option<&str>) {
        if !self.insert(name, version) {
            return;
        }
        let dir = match self.gems.signatures(name, version) {
            Some((_, dir)) => Some(dir),
            None => self.bundled.find(name, version),
        };
        let manifest = dir.and_then(|dir| read(&dir.join("manifest.yaml")));
        let Some(Raw::Array(dependencies)) = manifest.as_ref().map(|m| m.get("dependencies"))
        else {
            return;
        };
        for dependency in dependencies {
            if let Some(name) = dependency.get("name").str() {
                self.add(name, None);
            }
        }
    }

    fn insert(&mut self, name: &str, version: Option<&str>) -> bool {
        let library = (name.to_string(), version.map(str::to_string));
        let new = !self.libraries.contains(&library);
        if new {
            self.libraries.push(library);
        }
        new
    }

    /// `add_collection` of the gems `config`'s lockfile names, which
    /// `rbs collection install` must have copied.
    fn add_collection(&mut self, config: &Path) -> Result<(), String> {
        let lock_path = config.with_extension("lock.yaml");
        for path in [config, &lock_path] {
            if !path.is_file() {
                return Err(format!("{} is missing", path.display()));
            }
        }
        let lock = read(&lock_path).ok_or_else(|| format!("{} is broken", lock_path.display()))?;
        let install = || format!("{}: run `rbs collection install`", lock_path.display());
        let path = lock.get("path").str().ok_or_else(install)?;
        let installed = lock_path.with_file_name(path);
        if !installed.exists() {
            return Err(install());
        }
        self.repository.add(&installed)?;

        let locked = match lock.get("gems") {
            Raw::Array(gems) => gems.as_slice(),
            _ => &[],
        };
        for gem in locked {
            let field = |name| gem.get(name).to_s().ok_or_else(install);
            let (name, version) = (field("name")?, field("version")?);
            let source = gem.get("source");
            let copy = installed.join(&name).join(&version);
            let mut version = Some(version);
            match source.get("type").str() {
                Some("git") | None => {
                    let metadata = read(&copy.join(METADATA));
                    if !metadata.is_some_and(|metadata| metadata_of(&metadata, gem)) {
                        return Err(install());
                    }
                }
                Some("local") if !copy.is_symlink() => return Err(install()),
                Some("rubygems") if self.gems.signatures(&name, version.as_deref()).is_none() => {
                    if let Some((other, _)) = self.gems.signatures(&name, None) {
                        let found = other.version.as_str().to_string();
                        let locked = version.replace(found.clone()).unwrap_or_default();
                        eprintln!(
                            "Loading type definition from gem `{name}-{found}` because locked version `{locked}` is unavailable"
                        );
                    }
                }
                _ => {}
            }
            self.insert(&name, version.as_deref());
        }
        Ok(())
    }
}

/// Whether `metadata` records the copy `locked` asks for.
fn metadata_of(metadata: &Raw, locked: &Raw) -> bool {
    let same = |a: &Raw, b: &Raw, key: &str| a.get(key).to_s() == b.get(key).to_s();
    let (from, source) = (metadata.get("source"), locked.get("source"));
    let directory = |source: &Raw| source.get("repo_dir").to_s().unwrap_or("gems".into());
    ["name", "version"]
        .iter()
        .all(|key| same(metadata, locked, key))
        && ["name", "revision", "remote"]
            .iter()
            .all(|key| same(from, source, key))
        && directory(from) == directory(source)
}

fn collection_config(base_dir: &Path, collection: &Collection) -> Option<PathBuf> {
    match collection {
        Collection::Default => Some(base_dir.join(COLLECTION)).filter(|path| path.is_file()),
        Collection::At(path) => Some(base_dir.join(path)),
        Collection::Disabled => None,
    }
}

fn read(path: &Path) -> Option<Raw> {
    yaml_read::load(&fs::read(path).ok()?)
}

/// `RBS::Repository`: by a gem's name, the directory of each version.
#[derive(Default)]
struct Repository(HashMap<String, Vec<(Version, PathBuf)>>);

impl Repository {
    /// The gems below `dir`, each taking the place of the same version added
    /// before.
    fn add(&mut self, dir: &Path) -> Result<(), String> {
        for (name, path) in
            children(dir).ok_or_else(|| format!("no directory {}", dir.display()))?
        {
            let versions = self.0.entry(name).or_default();
            for (version, path) in children(&path).unwrap_or_default() {
                let Some(version) = Version::parse(&version).filter(|v| !v.prerelease()) else {
                    continue;
                };
                versions.retain(|(known, _)| *known != version);
                versions.push((version, path));
            }
        }
        Ok(())
    }

    /// `lookup`: the latest version up to the one asked for, or the oldest
    /// where every one is later.
    fn find(&self, name: &str, version: Option<&str>) -> Option<PathBuf> {
        let versions = self.0.get(name)?;
        let asked = version.and_then(Version::parse).map(|v| v.release());
        let best = versions
            .iter()
            .filter(|(known, _)| asked.as_ref().is_none_or(|asked| known <= asked))
            .max_by_key(|(known, _)| known)
            .or_else(|| versions.iter().min_by_key(|(known, _)| known))?;
        Some(best.1.clone())
    }
}

fn children(dir: &Path) -> Option<Vec<(String, PathBuf)>> {
    let entries = fs::read_dir(dir).ok()?.flatten();
    let named =
        entries.filter_map(|entry| Some((entry.file_name().into_string().ok()?, entry.path())));
    Some(named.collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_repository_finds_the_version_nearest_below() {
        let versions = ["1.0", "2.0", "2.5"].map(|v| {
            let version = Version::parse(v).expect("a version");
            (version, PathBuf::from(v))
        });
        let mut repository = Repository::default();
        repository.0.insert("a".to_string(), versions.into());
        let find = |version| repository.find("a", version).expect("a version");
        assert_eq!(find(None), Path::new("2.5"));
        assert_eq!(find(Some("2.4.9")), Path::new("2.0"));
        assert_eq!(find(Some("2.5.pre")), Path::new("2.5"));
        assert_eq!(find(Some("0.1")), Path::new("1.0"));
        assert!(repository.find("b", None).is_none());
    }
}
