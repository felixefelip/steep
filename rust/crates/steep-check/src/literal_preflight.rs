//! `LiteralIntrinsics::ENTRIES`' preflights: which operands a core method is
//! known to answer for by calling nothing a program can redefine, apart from
//! what the entry `depends_on`.

use crate::literal::Value;

const MAX_LITERAL_WIDTH: usize = 64;
const MAX_INTEGER_BITS: u32 = 256;
const MAX_COLLECTION_SIZE: i64 = 64;

/// Whether the entry `key` takes these operands, `None` where the table has
/// no such entry. The arguments' count is the entry's own already.
pub(crate) fn passes(key: &str, receiver: &Value, arguments: &[Value]) -> Option<bool> {
    let first = arguments.first().unwrap_or(&Value::Nil);
    Some(match key {
        "::String#upcase"
        | "::String#downcase"
        | "::String#capitalize"
        | "::String#reverse"
        | "::String#strip"
        | "::String#length"
        | "::String#empty?"
        | "::String#to_sym"
        | "::String#to_s"
        | "::Integer#abs"
        | "::Integer#succ"
        | "::Integer#to_s"
        | "::Symbol#to_s"
        | "::Array#prepend"
        | "::Array#unshift"
        | "::Array#push"
        | "::Array#<<"
        | "::Array#length"
        | "::Array#size"
        | "::Array#last"
        | "::Array#empty?"
        | "::Array#compact"
        | "::Array#compact!"
        | "::Array#freeze"
        | "::Kernel#freeze" => true,
        "::String#+" => match (receiver, first) {
            (Value::Str(a), Value::Str(b)) => a.len() + b.len() <= MAX_LITERAL_WIDTH,
            _ => false,
        },
        "::String#*" => match (receiver, first) {
            (Value::Str(text), Value::Int(times)) => times.parse::<usize>().is_ok_and(|times| {
                times <= MAX_LITERAL_WIDTH && text.len() * times <= MAX_LITERAL_WIDTH
            }),
            _ => false,
        },
        "::String#sub" | "::String#sub!" | "::String#gsub" => {
            pattern(first) && matches!(arguments.get(1), Some(Value::Str(_)))
        }
        // Without a separator `split` reads `$;`, a global this cannot see.
        "::String#==" | "::String#delete_suffix" | "::Regexp.escape" | "::String#split" => {
            string(first)
        }
        "::String#tr" | "::String#start_with?" => arguments.iter().all(string),
        "::String#[]" => arguments.iter().all(integer) || lone_range(arguments),
        // A tuple answers the index alone by position.
        "::Array#[]" => {
            (arguments.len() == 2 && arguments.iter().all(integer)) || lone_range(arguments)
        }
        // A regexp searches too, but leaves its `MatchData` in `$~`.
        "::String#rindex" => string(first) && position(arguments),
        "::Integer#+" | "::Integer#-" | "::Integer#*" | "::Integer#>" | "::Integer#<"
        | "::Integer#>=" | "::Integer#<=" => integer(first),
        "::Integer#/" | "::Integer#%" => matches!(first, Value::Int(divisor) if divisor != "0"),
        "::Integer#**" => power(receiver, first),
        "::Regexp#match?" => subject(first) && position(arguments),
        "::Regexp#=~" => subject(first),
        "::String#match?" | "::Symbol#match?" => pattern(first) && position(arguments),
        "::String#=~" | "::Symbol#=~" => matches!(first, Value::Regexp(..)),
        "::Array#flatten" => (arguments.is_empty() || integer(first)) && every(receiver, &flattens),
        "::Array#join" => string(first) && every(receiver, &subject),
        "::Array#concat" => arguments.iter().all(array),
        "::Array#+" => array(first),
        "::Array#include?" | "::Set#include?" => comparable(first) && every(receiver, &comparable),
        "::Array#intersect?" | "::Array#-" => {
            array(first) && every(receiver, &comparable) && every(first, &comparable)
        }
        "::Array#uniq" | "::Array#uniq!" => every(receiver, &comparable),
        "::Enumerable#to_set" => every(receiver, &comparable) || short_range(receiver),
        "::Kernel#Array" => array(first) || subject(first) || matches!(first, Value::Nil),
        _ => return None,
    })
}

fn string(value: &Value) -> bool {
    matches!(value, Value::Str(_))
}

fn integer(value: &Value) -> bool {
    matches!(value, Value::Int(_))
}

fn array(value: &Value) -> bool {
    matches!(value, Value::Array(_))
}

/// What a pattern is matched against without a call: a symbol is read as its
/// name in C.
fn subject(value: &Value) -> bool {
    matches!(value, Value::Str(_) | Value::Sym(_))
}

fn pattern(value: &Value) -> bool {
    matches!(value, Value::Regexp(..) | Value::Str(_))
}

/// `COMPARABLE_ELEMENTS`.
fn comparable(value: &Value) -> bool {
    subject(value) || integer(value)
}

fn position(arguments: &[Value]) -> bool {
    arguments.get(1).is_none_or(integer)
}

fn lone_range(arguments: &[Value]) -> bool {
    matches!(arguments, [Value::Range(..)])
}

fn every(collection: &Value, holds: &dyn Fn(&Value) -> bool) -> bool {
    match collection {
        Value::Array(elements) | Value::Set(elements) => elements.iter().all(holds),
        _ => false,
    }
}

fn flattens(value: &Value) -> bool {
    subject(value) || (array(value) && every(value, &flattens))
}

/// A range with few enough integers for its set to fit in any budget.
fn short_range(value: &Value) -> bool {
    let Value::Range(Some(first), Some(last), _) = value else {
        return false;
    };
    let (Ok(first), Ok(last)) = (first.parse::<i64>(), last.parse::<i64>()) else {
        return false;
    };
    last.saturating_sub(first) <= MAX_COLLECTION_SIZE
}

/// An integer past 128 bits has more than half the bits a result may have,
/// and a power of one or less still fits.
fn power(base: &Value, exponent: &Value) -> bool {
    let (Value::Int(base), Value::Int(exponent)) = (base, exponent) else {
        return false;
    };
    let Ok(base) = base.trim_start_matches('-').parse::<u128>() else {
        return exponent == "0" || exponent == "1";
    };
    if base <= 1 {
        return !exponent.starts_with('-');
    }
    exponent.parse::<u32>().is_ok_and(|exponent| {
        exponent <= MAX_INTEGER_BITS && (128 - base.leading_zeros()) * exponent <= MAX_INTEGER_BITS
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::literal_method_registry::Tables;

    fn int(number: &str) -> Value {
        Value::Int(number.to_string())
    }

    fn str(text: &str) -> Value {
        Value::Str(text.as_bytes().to_vec())
    }

    #[test]
    fn every_entry_has_a_preflight() {
        let tables = Tables::embedded();
        assert!(!tables.literal_entries.is_empty());
        for key in tables.literal_entries.keys() {
            assert!(passes(key, &Value::Nil, &[]).is_some(), "{key}");
        }
        assert_eq!(passes("::String#crypt", &str("a"), &[str("b")]), None);
    }

    #[test]
    fn a_power_is_bounded_by_the_bits_of_its_result() {
        let power = |base, exponent| passes("::Integer#**", &int(base), &[int(exponent)]);
        assert_eq!(power("2", "128"), Some(true));
        assert_eq!(power("2", "129"), Some(false));
        assert_eq!(power("-3", "3"), Some(true));
        assert_eq!(power("2", "-1"), Some(false));
        assert_eq!(power("1", "99999999999999999999"), Some(true));
        let wide = "9".repeat(60);
        assert_eq!(power(&wide, "1"), Some(true));
        assert_eq!(power(&wide, "2"), Some(false));
    }

    #[test]
    fn a_method_that_would_call_the_program_does_not_fold() {
        let list = |elements| Value::Array(elements);
        let join = |elements| passes("::Array#join", &list(elements), &[str(",")]);
        assert_eq!(join(vec![str("a"), Value::Sym(b"b".to_vec())]), Some(true));
        assert_eq!(join(vec![int("1")]), Some(false));
        let to_set = |receiver| passes("::Enumerable#to_set", &receiver, &[]);
        assert_eq!(
            to_set(Value::Range(Some("1".into()), Some("3".into()), false)),
            Some(true)
        );
        assert_eq!(
            to_set(Value::Range(Some("1".into()), None, false)),
            Some(false)
        );
    }
}
