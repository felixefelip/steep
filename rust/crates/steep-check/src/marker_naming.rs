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
