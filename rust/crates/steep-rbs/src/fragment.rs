//! `RBS::Parser.parse_type` and `parse_method_type`: one type read out of a
//! string, which `ruby-rbs` does not expose. The vendored C parser has both
//! entry points; this declares them and does what the Ruby extension's
//! `parse_type_try` / `parse_method_type_try` do around them.

use std::ffi::CStr;
use std::ptr::{self, NonNull};

use ruby_rbs::node::{Node, NodeList};
use ruby_rbs_sys::bindings::rbs_encoding_type_t::RBS_ENCODING_UTF_8;
use ruby_rbs_sys::bindings::*;
use steep_types::{TypeId, Types};

extern "C" {
    fn rbs_parse_type(
        parser: *mut rbs_parser_t,
        ty: *mut *mut rbs_node_t,
        void_allowed: bool,
        self_allowed: bool,
        classish_allowed: bool,
    ) -> bool;
    fn rbs_parse_method_type(
        parser: *mut rbs_parser_t,
        method_type: *mut *mut rbs_node_t,
        require_eof: bool,
        classish_allowed: bool,
    ) -> bool;
    fn rbs_parser_advance(parser: *mut rbs_parser_t);
    fn rbs_token_type_str(kind: RBSTokenType) -> *const std::ffi::c_char;
    fn rbs_parser_push_typevar_table(parser: *mut rbs_parser_t, reset: bool);
    fn rbs_parser_insert_typevar(parser: *mut rbs_parser_t, id: rbs_constant_id_t) -> bool;
    fn rbs_constant_pool_insert_constant(
        pool: *mut rbs_constant_pool_t,
        start: *const u8,
        length: usize,
    ) -> rbs_constant_id_t;
}

/// A type read from a fragment, and the byte range of `source` its location
/// covers.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Parsed {
    pub ty: TypeId,
    pub begin: usize,
    pub end: usize,
}

struct Parser(NonNull<rbs_parser_t>);

impl Parser {
    fn new(source: &str) -> Parser {
        unsafe {
            let start = source.as_ptr().cast::<std::os::raw::c_char>();
            let string = rbs_string_new(start, start.add(source.len()));
            let encoding = &rbs_encodings[RBS_ENCODING_UTF_8 as usize] as *const rbs_encoding_t;
            Parser(NonNull::new_unchecked(rbs_parser_new(
                string,
                encoding,
                0,
                source.len() as i32,
            )))
        }
    }

    fn raw(&self) -> *mut rbs_parser_t {
        self.0.as_ptr()
    }

    fn at_eof(&self) -> bool {
        unsafe { (*self.raw()).next_token.type_ == RBSTokenType_pEOF }
    }

    /// `Diagnostic::Signature::SyntaxError.parser_syntax_error_message` of
    /// the `RBS::ParsingError` the Ruby extension raises: the token's type,
    /// and its text where it has one.
    fn error(&self, source: &str) -> Option<String> {
        unsafe {
            let error = (*self.raw()).error;
            if error.is_null() {
                return None;
            }
            let token = (*error).token;
            let kind = CStr::from_ptr(rbs_token_type_str(token.type_)).to_string_lossy();
            let (begin, end) = (token.range.start.byte_pos, token.range.end.byte_pos);
            let text = usize::try_from(begin)
                .ok()
                .zip(usize::try_from(end).ok())
                .and_then(|(begin, end)| source.get(begin..end))
                .unwrap_or("");
            Some(if text.is_empty() {
                format!("Syntax error caused by token `{kind}`")
            } else {
                format!("Syntax error caused by token `{kind}` ({text})")
            })
        }
    }

    /// `require_eof` after a type: the next token has to end the input.
    fn expect_eof(&self) -> Result<(), String> {
        unsafe {
            rbs_parser_advance(self.raw());
            if (*self.raw()).current_token.type_ != RBSTokenType_pEOF {
                return Err("expected a token `pEOF`".to_string());
            }
        }
        Ok(())
    }

    fn read(
        &self,
        node: *mut rbs_node_t,
        source: &str,
        types: &mut Types,
    ) -> Result<Parsed, String> {
        let mut cell = rbs_node_list_node {
            node,
            next: ptr::null_mut(),
        };
        let mut list = rbs_node_list {
            allocator: ptr::null_mut(),
            head: &mut cell,
            tail: &mut cell,
            length: 1,
        };
        let node: Node<'_> = NodeList::new(self.0, &mut list)
            .iter()
            .next()
            .expect("one node");
        let ty = crate::ast::read_type(&node, source, types)?;
        let location = unsafe { (*cell.node).location };
        Ok(Parsed {
            ty,
            begin: location.start_byte as usize,
            end: location.end_byte as usize,
        })
    }
}

impl Drop for Parser {
    fn drop(&mut self) {
        unsafe { rbs_parser_free(self.raw()) }
    }
}

/// `RBS::Parser.parse_type(source, require_eof:)`, with no type variables
/// and void, `self` and `instance`/`class` allowed: `None` for an input with
/// no tokens.
pub fn parse_type(
    source: &str,
    require_eof: bool,
    types: &mut Types,
) -> Result<Option<Parsed>, String> {
    let parser = Parser::new(source);
    if parser.at_eof() {
        return Ok(None);
    }
    let mut node = ptr::null_mut();
    let ok = unsafe { rbs_parse_type(parser.raw(), &mut node, true, true, true) };
    if let Some(error) = parser.error(source) {
        return Err(error);
    }
    if !ok || node.is_null() {
        return Err("syntax error".to_string());
    }
    if require_eof {
        parser.expect_eof()?;
    }
    parser.read(node, source, types).map(Some)
}

/// `RBS::Parser.parse_type(source, variables:)`: each of `variables` read
/// as a type variable rather than a class name.
pub fn parse_type_with_variables(
    source: &str,
    variables: &[String],
    types: &mut Types,
) -> Result<Option<Parsed>, String> {
    let parser = Parser::new(source);
    if parser.at_eof() {
        return Ok(None);
    }
    unsafe {
        let raw = parser.raw();
        rbs_parser_push_typevar_table(raw, true);
        for name in variables {
            let id = rbs_constant_pool_insert_constant(
                &mut (*raw).constant_pool,
                name.as_ptr(),
                name.len(),
            );
            if !rbs_parser_insert_typevar(raw, id) {
                return Err(format!("type variable {name}"));
            }
        }
    }
    let mut node = ptr::null_mut();
    let ok = unsafe { rbs_parse_type(parser.raw(), &mut node, true, true, true) };
    if let Some(error) = parser.error(source) {
        return Err(error);
    }
    if !ok || node.is_null() {
        return Err("syntax error".to_string());
    }
    parser.read(node, source, types).map(Some)
}

/// `RBS::Parser.parse_method_type(source, require_eof:)`, with no type
/// variables.
pub fn parse_method_type(
    source: &str,
    require_eof: bool,
    types: &mut Types,
) -> Result<Option<Parsed>, String> {
    let parser = Parser::new(source);
    if parser.at_eof() {
        return Ok(None);
    }
    let mut node = ptr::null_mut();
    let ok = unsafe { rbs_parse_method_type(parser.raw(), &mut node, require_eof, true) };
    if let Some(error) = parser.error(source) {
        return Err(error);
    }
    if !ok || node.is_null() {
        return Err("syntax error".to_string());
    }
    parser.read(node, source, types).map(Some)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn canonical(source: &str, require_eof: bool) -> Result<Option<String>, String> {
        let mut types = Types::new();
        Ok(parse_type(source, require_eof, &mut types)?.map(|parsed| {
            let mut text = String::new();
            types.canonical(parsed.ty, &mut text);
            format!("{text} {}-{}", parsed.begin, parsed.end)
        }))
    }

    #[test]
    fn reads_one_type_and_where_it_ends() {
        assert_eq!(
            canonical(" Array[String] ", false).unwrap().unwrap(),
            "(ClassInstance Array (ClassInstance String)) 1-14"
        );
        assert_eq!(
            canonical("Integer junk", false).unwrap().unwrap(),
            "(ClassInstance Integer) 0-7"
        );
        assert!(canonical("Integer junk", true).is_err());
        assert_eq!(canonical("   ", false).unwrap(), None);
        assert!(canonical("[", false).is_err());
    }

    #[test]
    fn reads_the_variables_it_is_given_as_type_variables() {
        let mut types = Types::new();
        let parsed = parse_type_with_variables("Array[T] | U", &["T".to_string()], &mut types)
            .unwrap()
            .unwrap();
        let mut text = String::new();
        types.canonical(parsed.ty, &mut text);
        assert_eq!(
            text,
            "(Union  (ClassInstance Array (Variable T)) (ClassInstance U))"
        );
    }

    #[test]
    fn reads_a_method_type_with_its_own_parameters() {
        let mut types = Types::new();
        let parsed = parse_method_type("[T] (T) -> Array[T]", false, &mut types)
            .unwrap()
            .unwrap();
        let mut text = String::new();
        types.canonical(parsed.ty, &mut text);
        assert_eq!(
            text,
            "(MethodType T|0 (TypeParam T|invariant|0|000) (Function 1|0|0|0|||0|~ (Variable T) (ClassInstance Array (Variable T))))"
        );
    }
}

/// The `RBS::ParsingError` `RBS::Parser.parse_signature` raises: its
/// message, and the byte range of the token it names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignatureError {
    pub message: String,
    pub token: String,
    pub begin: usize,
    pub end: usize,
}

/// `RBS::Parser.parse_signature` of `source`, as far as whether it raises.
pub fn signature_error(source: &str) -> Option<SignatureError> {
    let parser = Parser::new(source);
    unsafe {
        let mut signature: *mut rbs_signature_t = ptr::null_mut();
        if rbs_parse_signature(parser.raw(), &mut signature) {
            return None;
        }
        let error = (*parser.raw()).error;
        if error.is_null() {
            return None;
        }
        let token = (*error).token;
        let message = if (*error).message.is_null() {
            String::new()
        } else {
            CStr::from_ptr((*error).message)
                .to_string_lossy()
                .into_owned()
        };
        let kind = CStr::from_ptr(rbs_token_type_str(token.type_))
            .to_string_lossy()
            .into_owned();
        let begin = usize::try_from(token.range.start.byte_pos).unwrap_or(0);
        let end = usize::try_from(token.range.end.byte_pos).unwrap_or(begin);
        Some(SignatureError {
            message,
            token: kind,
            begin,
            end,
        })
    }
}
