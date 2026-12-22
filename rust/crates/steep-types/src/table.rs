//! The type table the Ruby recorders write: `T <id> <kind> <atom> <kid ids>`
//! lines, tab separated, each kid defined on an earlier line.

use crate::collections::HashMap;

use crate::{TypeId, Types};

#[derive(Default)]
pub struct TypeTable {
    ids: HashMap<u64, TypeId>,
}

impl TypeTable {
    pub fn new() -> TypeTable {
        TypeTable::default()
    }

    /// Reads a `T` line's fields after the tag: `[id, kind, atom, kids]`.
    pub fn define(&mut self, types: &mut Types, fields: &[&str]) -> Result<TypeId, String> {
        let [id, kind, atom, rest @ ..] = fields else {
            return Err(format!("short type line: {fields:?}"));
        };
        let id: u64 = id.parse().map_err(|_| format!("bad type id {id}"))?;
        let kids = self.list(rest.first().copied().unwrap_or(""))?;
        let (kind, atom) = (types.symbol(kind), types.symbol(atom));
        let type_id = types.intern(kind, atom, &kids);
        self.ids.insert(id, type_id);
        Ok(type_id)
    }

    pub fn get(&self, id: &str) -> Result<TypeId, String> {
        let number: u64 = id.parse().map_err(|_| format!("bad type id {id}"))?;
        self.ids
            .get(&number)
            .copied()
            .ok_or_else(|| format!("type {id} used before its line"))
    }

    /// A comma separated list of recorded ids, empty for "".
    pub fn list(&self, ids: &str) -> Result<Vec<TypeId>, String> {
        if ids.is_empty() {
            return Ok(Vec::new());
        }
        ids.split(',').map(|id| self.get(id)).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recorded_ids_name_interned_types() {
        let mut types = Types::new();
        let mut table = TypeTable::new();
        let int = table
            .define(&mut types, &["7", "ClassInstance", "::Integer", ""])
            .unwrap();
        let array = table
            .define(&mut types, &["9", "ClassInstance", "::Array", "7"])
            .unwrap();
        let again = table
            .define(&mut types, &["12", "ClassInstance", "::Integer", ""])
            .unwrap();

        assert_eq!(int, again);
        assert_eq!(table.list("9,12").unwrap(), vec![array, int]);
        assert!(table.get("3").is_err());
    }
}
