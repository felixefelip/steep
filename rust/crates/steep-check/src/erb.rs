//! The Ruby of an ERB template, as Herb extracts it.

use herb::ExtractRubyOptions;

/// `Steep::Source.extract_ruby_from_erb`: `Err` for a template Herb cannot
/// take, one that is not UTF-8 or holds a NUL.
pub fn extract_ruby(template: &[u8]) -> Result<String, String> {
    let template = std::str::from_utf8(template).map_err(|error| error.to_string())?;
    let options = ExtractRubyOptions {
        comments: true,
        ..Default::default()
    };
    herb::extract_ruby_with_options(template, &options)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keeps_positions_comments_and_statement_ends() {
        assert_eq!(
            extract_ruby("<b>é</b><%# note %>\n<%= a %><% b -%>".as_bytes()).as_deref(),
            Ok("           # note   \n    a  ;   b  ; ")
        );
    }

    #[test]
    fn refuses_a_template_herb_cannot_take() {
        assert!(extract_ruby(b"<p>\xe9</p>").is_err());
        assert!(extract_ruby(b"<p>\0</p>").is_err());
    }
}
