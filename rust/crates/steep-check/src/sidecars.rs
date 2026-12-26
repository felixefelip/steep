//! The sidecars a project's checks read, found and loaded as the fork's
//! Ruby does.

use std::path::{Path, PathBuf};

use crate::module_self_types::{self, ModuleSelfTypes};
use crate::postconditions::{Parsed, Raw};
use crate::{callbacks, contracts, postconditions, specializations, yaml_read};

/// `Postconditions.load(base_dir)`, and the sidecars it found.
pub fn postconditions(base_dir: &Path) -> (Vec<PathBuf>, postconditions::Store) {
    let paths = below_sig(base_dir, postconditions::SIDECAR_NAME);
    let files: Vec<Raw> = paths.iter().filter_map(|path| read(path)).collect();
    let mut types = steep_types::Types::new();
    let mut parse = |text: &str| match steep_rbs::fragment::parse_type(text, false, &mut types) {
        Ok(Some(_)) => Parsed::Type,
        Ok(None) => Parsed::Empty,
        Err(_) => Parsed::Error,
    };
    let store = postconditions::Store::load(&files, &mut parse);
    (paths, store)
}

/// `Specializations.load(base_dir)`: the sidecar and the harvested bodies.
pub fn specializations(base_dir: &Path) -> specializations::Store {
    specializations::Store::from_raw(
        read(&base_dir.join(specializations::SIDECAR_PATH)).as_ref(),
        read(&base_dir.join(specializations::HARVESTED_PATH)).as_ref(),
        &base_dir.to_string_lossy(),
    )
}

/// `Contracts.load(base_dir)`.
pub fn contracts(base_dir: &Path) -> contracts::Store {
    let path = base_dir.join(contracts::SIDECAR_PATH);
    let path = std::path::absolute(&path).unwrap_or(path);
    read(&path)
        .map(|raw| contracts::Store::from_raw(&raw, &path.to_string_lossy()))
        .unwrap_or_default()
}

/// `Callbacks.load(base_dir)`.
pub fn callbacks(base_dir: &Path) -> callbacks::Store {
    let files: Vec<Raw> = below_sig(base_dir, callbacks::SIDECAR_NAME)
        .iter()
        .filter_map(|path| read(path))
        .collect();
    callbacks::Store::from_raws(&files)
}

/// `Source::ModuleSelfTypes`' table.
pub fn module_self_types(base_dir: &Path) -> ModuleSelfTypes {
    ModuleSelfTypes::from_raw(read(&base_dir.join(module_self_types::SIDECAR_PATH)).as_ref())
}

/// The file at `path` as YAML, `None` where it is missing or does not parse.
fn read(path: &Path) -> Option<Raw> {
    yaml_read::load(&std::fs::read(path).ok()?)
}

/// `Dir.glob("sig/**/<name>")` below `base_dir`, sorted: no hidden directory,
/// and no symlinked one followed.
fn below_sig(base_dir: &Path, name: &str) -> Vec<PathBuf> {
    let mut found = Vec::new();
    collect(&base_dir.join("sig"), name, &mut found);
    found.sort_by(|a, b| {
        let bytes = |path: &PathBuf| path.as_os_str().as_encoded_bytes().to_vec();
        bytes(a).cmp(&bytes(b))
    });
    found
}

fn collect(dir: &Path, name: &str, found: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let Ok(kind) = entry.file_type() else {
            continue;
        };
        let file_name = entry.file_name();
        if kind.is_dir() && !file_name.to_string_lossy().starts_with('.') {
            collect(&entry.path(), name, found);
        } else if !kind.is_dir() && file_name == name {
            found.push(entry.path());
        }
    }
}
