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
    /// `narrows_classes?`: an argument is of a class narrower than its
    /// parameter's.
    pub narrows_classes: bool,
    /// `closed_block?`.
    pub closed_block: bool,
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

    /// `without_self`.
    pub fn without_self(&self) -> Arguments {
        Arguments {
            self_type: None,
            ..self.clone()
        }
    }

    /// `yielded`: a call writing a block, keyed by what the block returns.
    pub fn yielded(&self) -> Option<Arguments> {
        (self.block.is_some() && self.block_return.is_some()).then(|| Arguments {
            block: None,
            closed_block: false,
            ..self.clone()
        })
    }

    /// `alternatives`: one `Arguments` per choice a union of literals
    /// passed leaves open.
    pub fn alternatives(&self, steep: &Steep) -> Vec<Arguments> {
        let values: Vec<TypeId> = self
            .positionals
            .iter()
            .copied()
            .chain(self.keywords.iter().map(|(_, ty)| *ty))
            .collect();
        let choices: Vec<Vec<TypeId>> = values
            .iter()
            .map(|&ty| {
                let union = steep.kind(ty) == steep.k.union
                    && steep
                        .kids(ty)
                        .iter()
                        .all(|&t| steep.kind(t) == steep.k.literal);
                if union {
                    steep.kids(ty).to_vec()
                } else {
                    vec![ty]
                }
            })
            .collect();
        if choices.is_empty() {
            return vec![self.clone()];
        }
        let mut products: Vec<Vec<TypeId>> = vec![Vec::new()];
        for choice in &choices {
            products = products
                .into_iter()
                .flat_map(|prefix| {
                    choice.iter().map(move |&ty| {
                        let mut next = prefix.clone();
                        next.push(ty);
                        next
                    })
                })
                .collect();
        }
        let positionals = self.positionals.len();
        products
            .into_iter()
            .map(|values| Arguments {
                positionals: values[..positionals].to_vec(),
                keywords: self
                    .keywords
                    .iter()
                    .zip(&values[positionals..])
                    .map(|((name, _), &ty)| (name.clone(), ty))
                    .collect(),
                ..self.clone()
            })
            .collect()
    }

    /// `any_block`: the tuple a yielded call is recorded under for a body
    /// that cannot read what its block returns.
    pub fn any_block(&self, steep: &mut Steep) -> Option<Arguments> {
        let block_return = self.block_return?;
        if self.block.is_some() || steep.kind(block_return) == steep.k.any {
            return None;
        }
        let any = steep.base(steep.k.any);
        Some(Arguments {
            block_return: Some(any),
            ..self.clone()
        })
    }

    /// `hands_records?`: the call hands the body a record.
    pub fn hands_records(&self, steep: &Steep) -> bool {
        self.positionals
            .iter()
            .chain(self.keywords.iter().map(|(_, ty)| ty))
            .any(|&ty| steep.kind(ty) == steep.k.record)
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
