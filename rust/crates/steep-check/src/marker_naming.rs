//! `Postconditions::MarkerNaming`: the marker class a method's
//! postcondition is written as.

/// `pascal_case`: `"set_default_name"` as `"SetDefaultName"`, a trailing
/// `?`, `!` or `=` dropped.
pub fn pascal_case(method_name: &str) -> String {
    let sanitized = method_name
        .strip_suffix(['?', '!', '='])
        .unwrap_or(method_name);
    sanitized
        .split('_')
        .map(|part| {
            let mut chars = part.chars();
            match chars.next() {
                Some(first) => first.to_uppercase().chain(chars).collect(),
                None => String::new(),
            }
        })
        .collect()
}

/// `valid_method_name?`.
pub fn valid_method_name(method_name: &str) -> bool {
    !pascal_case(method_name).is_empty()
}

/// `marker_name_for`: `::Class::AfterMethod`.
pub fn marker_name_for(class_name: &str, method_name: &str) -> String {
    let class_name = class_name.strip_prefix("::").unwrap_or(class_name);
    format!("::{class_name}::After{}", pascal_case(method_name))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `(method, pascal_case, valid_method_name?, marker_name_for("::A::B", method))`,
    /// as Steep's Ruby `MarkerNaming` answers them.
    const CASES: &[(&str, &str, bool, &str)] = &[
        (
            "set_default_name",
            "SetDefaultName",
            true,
            "::A::B::AfterSetDefaultName",
        ),
        ("confirmed?", "Confirmed", true, "::A::B::AfterConfirmed"),
        ("[]=", "[]", true, "::A::B::After[]"),
        ("_x", "X", true, "::A::B::AfterX"),
        ("__", "", false, "::A::B::After"),
        ("save!", "Save", true, "::A::B::AfterSave"),
        ("éclair_ok", "ÉclairOk", true, "::A::B::AfterÉclairOk"),
        ("a_b_", "AB", true, "::A::B::AfterAB"),
    ];

    #[test]
    fn names_markers_as_the_ruby_marker_naming_does() {
        for (method, pascal, valid, marker) in CASES {
            assert_eq!(pascal_case(method), *pascal, "pascal_case({method})");
            assert_eq!(
                valid_method_name(method),
                *valid,
                "valid_method_name({method})"
            );
            assert_eq!(
                marker_name_for("::A::B", method),
                *marker,
                "marker_name_for({method})"
            );
        }
    }
}
