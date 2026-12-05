//! `Specializations::Arguments`: the argument types of one call, and the key
//! the specializations store files what they returned and left under.

use steep_types::TypeId;

use crate::type_text::to_s;
use crate::types::Steep;

/// `STATE_MARKER`: where a key goes on to name the receiver's contents.
pub const STATE_MARKER: &str = " with {";
pub const SELF_MARKER: &str = " on ";
pub const BLOCK_MARKER: &str = " &";
pub const BLOCK_RETURN_MARKER: &str = " &-> ";

pub type Ivars = Vec<(String, TypeId)>;

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Arguments {
    pub positionals: Vec<TypeId>,
    /// The keywords the call wrote, by name, in its order.
    pub keywords: Ivars,
    /// What a keyword rest parameter collects: a record.
    pub keyword_rest: Option<TypeId>,
    pub self_type: Option<TypeId>,
    /// The block written at the call, by `block_key`.
    pub block: Option<String>,
    pub block_return: Option<TypeId>,
    pub self_ivars: Ivars,
    pub self_contents: Option<TypeId>,
    /// The class states the body may read, each class by name.
    pub class_states: Vec<(String, Ivars)>,
}

impl Arguments {
    pub fn key(&self, steep: &Steep) -> String {
        let mut key = self.arguments_key(steep);
        if let Some(self_type) = self.self_type {
            key.push_str(SELF_MARKER);
            key.push_str(&to_s(steep, self_type));
        }
        if let Some(block) = &self.block {
            key.push_str(BLOCK_MARKER);
            key.push_str(block);
        } else if let Some(block_return) = self.block_return {
            key.push_str(BLOCK_RETURN_MARKER);
            key.push_str(&to_s(steep, block_return));
        }
        if !self.stateful() {
            return key;
        }
        let mut parts = ivars_key(steep, &self.self_ivars);
        let mut classes: Vec<&(String, Ivars)> = self.class_states.iter().collect();
        classes.sort_by(|a, b| a.0.cmp(&b.0));
        parts.extend(
            classes
                .iter()
                .map(|(name, ivars)| format!("{name}{{{}}}", ivars_key(steep, ivars).join(", "))),
        );
        if let Some(contents) = self.self_contents {
            parts.push(format!("[]: {}", to_s(steep, contents)));
        }
        format!("{key}{STATE_MARKER}{}}}", parts.join(", "))
    }

    pub fn arguments_key(&self, steep: &Steep) -> String {
        let mut parts: Vec<String> = self.positionals.iter().map(|&ty| to_s(steep, ty)).collect();
        let mut keywords: Vec<&(String, TypeId)> = self.keywords.iter().collect();
        keywords.sort_by(|a, b| a.0.cmp(&b.0));
        parts.extend(
            keywords
                .iter()
                .map(|(name, ty)| format!("{name}: {}", to_s(steep, *ty))),
        );
        if let Some(rest) = self.keyword_rest {
            parts.push(format!("**{}", to_s(steep, rest)));
        }
        format!("({})", parts.join(", "))
    }

    pub fn stateful(&self) -> bool {
        !self.self_ivars.is_empty() || !self.class_states.is_empty() || self.self_contents.is_some()
    }
}

fn ivars_key(steep: &Steep, ivars: &[(String, TypeId)]) -> Vec<String> {
    let mut sorted: Vec<&(String, TypeId)> = ivars.iter().collect();
    sorted.sort_by(|a, b| a.0.cmp(&b.0));
    sorted
        .iter()
        .map(|(name, ty)| format!("{name}: {}", to_s(steep, *ty)))
        .collect()
}
