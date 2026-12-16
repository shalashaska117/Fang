// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The exact-instance generator, version 4, as revision 7 ran it.
//!
//! Each module ports one Python file and keeps its structure, so that the two can be read side
//! by side:
//!
//! | module | revision 7 |
//! |---|---|
//! | `v8` | generator/generate-v8.py, and generator_name in entry/check.py |
//! | `recipe` | recipe/equality/generate-cnf.py and generate-quantified.py |
//! | `certificate` | recipe/equality/generate-certificate.py |
//! | `validate`, `emit` | recipe/mixed/generate.py |
//! | `rectify` | recipe/mixed/generate-rectify.py |
//! | `skolem` | recipe/mixed/generate-skolem.py and generate-transform.py |
//! | `split` | recipe/mixed/generate-split-transform.py and generate-split-declarations.py |
//! | `removal`, `clausifier` | recipe/mixed/generate-removal.py and generate-clausifier.py |
//!
//! Witness values are untrusted suggestions; Lean checks every equation on the sealed bytes.
//! A refusal has the class revision 7 reported: a failed check, which Python raised as a
//! ValueError, is `Rejected`; a TypeError, KeyError or IndexError on a malformed witness is
//! `Error`. `py` holds the Python semantics this needs.

mod certificate;
mod clausifier;
mod emit;
mod py;
mod recipe;
mod rectify;
mod removal;
mod skolem;
mod split;
mod v8;
mod validate;
mod witness;

pub use v8::{Generated, generate, selected_recipe};

/// Why no modules were generated, with revision 7's class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// A construction rejection: Python raised a ValueError.
    Rejected(String),
    /// Any other exception Python raised while generating.
    Error(String),
}

impl Refusal {
    pub fn class(&self) -> &'static str {
        match self {
            Refusal::Rejected(_) => "Rejected",
            Refusal::Error(_) => "Error",
        }
    }

    pub fn message(&self) -> &str {
        match self {
            Refusal::Rejected(message) | Refusal::Error(message) => message,
        }
    }
}

pub(crate) type Outcome<T> = Result<T, Refusal>;

pub(crate) fn rejected(message: impl Into<String>) -> Refusal {
    Refusal::Rejected(message.into())
}

pub(crate) fn require(condition: bool, message: &str) -> Outcome<()> {
    if condition {
        Ok(())
    } else {
        Err(rejected(message))
    }
}

/// Generated modules in Python dict order: assigning an existing name keeps its position.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Modules {
    entries: Vec<(String, String)>,
}

impl Modules {
    pub(crate) fn new() -> Modules {
        Modules::default()
    }

    pub(crate) fn set(&mut self, name: impl Into<String>, text: String) {
        let name = name.into();
        match self
            .entries
            .iter_mut()
            .find(|(existing, _)| *existing == name)
        {
            Some(entry) => entry.1 = text,
            None => self.entries.push((name, text)),
        }
    }

    pub(crate) fn get(&self, name: &str) -> Option<&String> {
        self.entries
            .iter()
            .find(|(existing, _)| existing == name)
            .map(|(_, text)| text)
    }

    pub(crate) fn contains(&self, name: &str) -> bool {
        self.get(name).is_some()
    }

    pub(crate) fn names(&self) -> Vec<String> {
        self.entries.iter().map(|(name, _)| name.clone()).collect()
    }

    /// `dict.update`.
    pub(crate) fn update(&mut self, other: Modules) {
        for (name, text) in other.entries {
            self.set(name, text);
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (&str, &str)> {
        self.entries
            .iter()
            .map(|(name, text)| (name.as_str(), text.as_str()))
    }

    pub(crate) fn into_entries(self) -> Vec<(String, String)> {
        self.entries
    }
}

/// `", ".join(items)` for anything displayable.
pub(crate) fn join<T: std::fmt::Display>(
    items: impl IntoIterator<Item = T>,
    separator: &str,
) -> String {
    let mut text = String::new();
    for (index, item) in items.into_iter().enumerate() {
        if index > 0 {
            text.push_str(separator);
        }
        text.push_str(&item.to_string());
    }
    text
}

/// `json.dumps(text)`: a JSON string with Python's default ensure_ascii escaping.
pub(crate) fn json_string(text: &str) -> Outcome<String> {
    json_dumps(&fang_json::Value::String(text.to_owned()))
}

/// The escape letters Lean 4.35's string-literal parser accepts after `\`: `isQuotableCharDefault` (`\\`, `\"`,
/// `\'`, `r`, `n`, `t`) and the `x` and `u` hex escapes of `quotedCharCoreFn` in Lean/Parser/Basic.lean. Every
/// other letter is "invalid escape sequence" there.
fn lean_escape_letter(letter: char) -> bool {
    matches!(letter, '\\' | '"' | '\'' | 'r' | 'n' | 't' | 'x' | 'u')
}

/// The character a JSON single-letter escape stands for (RFC 8259, section 7). `\u` is not a single-letter escape.
fn json_escape_value(letter: char) -> Option<char> {
    Some(match letter {
        '"' => '"',
        '\\' => '\\',
        '/' => '/',
        'b' => '\u{8}',
        'f' => '\u{c}',
        'n' => '\n',
        'r' => '\r',
        't' => '\t',
        _ => return None,
    })
}

/// Appends the body of a JSON string literal (without its quotes) to a Lean literal. Escapes Lean also has are
/// copied; a JSON escape Lean lacks (json.dumps writes `\b` and `\f`) is written as the `\u` escape of the
/// character it stands for.
fn push_lean_escapes(json_body: &str, literal: &mut String) -> Outcome<()> {
    let mut characters = json_body.chars();
    while let Some(character) = characters.next() {
        if character != '\\' {
            literal.push(character);
            continue;
        }
        let Some(letter) = characters.next() else {
            return Err(Refusal::Error("Unterminated JSON escape".to_owned()));
        };
        if lean_escape_letter(letter) {
            literal.push('\\');
            literal.push(letter);
        } else if let Some(value) = json_escape_value(letter) {
            literal.push_str(&format!("\\u{:04x}", u32::from(value)));
        } else {
            return Err(Refusal::Error(format!("Unexpected JSON escape \\{letter}")));
        }
    }
    Ok(())
}

/// A sealed text (the source or the certificate) as a Lean string literal whose value is exactly `text`.
///
/// ASCII runs are written as `json_string` writes them, so an ASCII text without backspace or form feed keeps
/// the literal it had before. JSON escapes that Lean's string literals lack (`\b` and `\f`) become `\u0008` and
/// `\u000c`. Each non-ASCII scalar is written as itself: Lean's string-literal parser takes every character other
/// than `"` and `\` as it is, while its `\u` escape has exactly four hex digits and passes them to `Char.ofNat`,
/// which turns a surrogate into NUL, so the JSON surrogate pairs that `json_string` writes for characters above
/// U+FFFF cannot be used. Every result is decoded again with Lean's rules (`decode_lean_literal`) and refused
/// unless it gives `text` back.
pub(crate) fn lean_string_literal(text: &str) -> Outcome<String> {
    let mut literal = String::with_capacity(text.len() + 2);
    let mut ascii = String::new();
    let flush = |ascii: &mut String, literal: &mut String| -> Outcome<()> {
        if !ascii.is_empty() {
            let quoted = json_string(ascii)?;
            push_lean_escapes(&quoted[1..quoted.len() - 1], literal)?;
            ascii.clear();
        }
        Ok(())
    };
    literal.push('"');
    for character in text.chars() {
        if character.is_ascii() {
            ascii.push(character);
        } else {
            flush(&mut ascii, &mut literal)?;
            literal.push(character);
        }
    }
    flush(&mut ascii, &mut literal)?;
    literal.push('"');
    require(
        decode_lean_literal(&literal).as_deref() == Some(text),
        "Source literal does not decode to the sealed bytes",
    )?;
    Ok(literal)
}

/// The value Lean 4.35's `Lean.Syntax.decodeStrLit` gives a plain string literal (`decodeStrLitAux` with
/// `decodeQuotedChar` and `decodeStringGap` of Init/Meta/Defs.lean), or None where Lean refuses it. Only the
/// generator's own check uses it.
pub(crate) fn decode_lean_literal(literal: &str) -> Option<String> {
    fn hex(digit: char) -> Option<u32> {
        digit.to_digit(16)
    }
    // `Char.isWhitespace`.
    fn white(character: char) -> bool {
        matches!(character, ' ' | '\t' | '\r' | '\n')
    }
    fn of_nat(code: u32) -> char {
        char::from_u32(code).unwrap_or('\0')
    }
    let mut characters = literal.chars().peekable();
    if characters.next()? != '"' {
        return None;
    }
    let mut value = String::new();
    loop {
        let character = characters.next()?;
        match character {
            '"' => return characters.next().is_none().then_some(value),
            '\\' => match characters.next()? {
                '\\' => value.push('\\'),
                '"' => value.push('"'),
                '\'' => value.push('\''),
                'r' => value.push('\r'),
                'n' => value.push('\n'),
                't' => value.push('\t'),
                'x' => {
                    let high = hex(characters.next()?)?;
                    let low = hex(characters.next()?)?;
                    value.push(of_nat(16 * high + low));
                }
                'u' => {
                    let mut code = 0;
                    for _ in 0..4 {
                        code = 16 * code + hex(characters.next()?)?;
                    }
                    value.push(of_nat(code));
                }
                gap if white(gap) => {
                    while characters.peek().is_some_and(|next| white(*next)) {
                        characters.next();
                    }
                }
                _ => return None,
            },
            other => value.push(other),
        }
    }
}

/// `json.dumps(value)` with the default separators.
pub(crate) fn json_dumps(value: &fang_json::Value) -> Outcome<String> {
    fang_json::dumps(value, &fang_json::DumpOptions::default())
        .map_err(|error| Refusal::Error(error.0))
}

/// Python's `str` of a list of naturals: `[1, 2]`.
pub(crate) fn list_text(values: &[u64]) -> String {
    format!("[{}]", join(values, ", "))
}

/// The witness namespace check every emitter repeats: `[A-Z][A-Za-z0-9]*`.
pub(crate) fn require_namespace(namespace: &str, message: &str) -> Outcome<()> {
    let mut characters = namespace.chars();
    let first = characters
        .next()
        .is_some_and(|character| character.is_ascii_uppercase());
    require(
        first && characters.all(|character| character.is_ascii_alphanumeric()),
        message,
    )
}

#[cfg(test)]
mod tests {
    use super::{decode_lean_literal, json_string, lean_string_literal};

    #[test]
    fn ascii_sources_without_backspace_or_form_feed_keep_the_json_literal() {
        let most: String = (0u8..128)
            .filter(|byte| !matches!(byte, 0x08 | 0x0c))
            .map(char::from)
            .collect();
        for text in [
            "",
            "cnf(a,axiom,p).\n",
            "% \"quoted\" \\ back\r\n\tfof(b,axiom,q).\u{b}",
            "% \\b and \\f stay two characters\n",
            most.as_str(),
        ] {
            assert_eq!(
                lean_string_literal(text).unwrap_or_default(),
                json_string(text).unwrap()
            );
        }
    }

    #[test]
    fn every_ascii_source_decodes_exactly() {
        let every: String = (0u8..128).map(char::from).collect();
        let literal = lean_string_literal(&every).unwrap();
        assert_eq!(
            decode_lean_literal(&literal).as_deref(),
            Some(every.as_str())
        );
        let json = json_string(&every).unwrap();
        assert_eq!(
            literal,
            json.replacen(r"\b", r"\u0008", 1)
                .replacen(r"\f", r"\u000c", 1)
        );
    }

    #[test]
    fn backspace_and_form_feed_are_written_as_unicode_escapes() {
        // json_string writes \b and \f, which Lean's string literals do not have.
        assert_eq!(decode_lean_literal(r#""\b""#), None);
        assert_eq!(decode_lean_literal(r#""\f""#), None);
        for text in [
            " \t\n\u{b}\u{c}\rfof(a,axiom,(p=>q)). \t\n\u{b}\u{c}\rfof(b,axiom,p).fof(c,axiom,~q).",
            "fof\t(a,\raxiom,\n!\u{b}[X]\u{c}:\t(p(X)\r&\n~p(X))).",
            "% \u{e9}\u{8}\n",
            "% \u{e9}\u{c}\n",
        ] {
            let literal = lean_string_literal(text).unwrap();
            assert!(!literal.contains(r"\b") && !literal.contains(r"\f"));
            assert_eq!(decode_lean_literal(&literal).as_deref(), Some(text));
        }
        assert_eq!(
            lean_string_literal("\u{c}\u{8}").unwrap(),
            r#""\u000c\u0008""#
        );
    }

    #[test]
    fn json_escapes_are_lean_escapes_or_have_a_value() {
        // Every single-letter escape RFC 8259 defines is either one Lean parses or is rewritten.
        for letter in ['"', '\\', '/', 'b', 'f', 'n', 'r', 't'] {
            assert!(
                super::lean_escape_letter(letter) || super::json_escape_value(letter).is_some()
            );
        }
        let mut literal = String::new();
        assert!(super::push_lean_escapes(r"\q", &mut literal).is_err());
        assert!(super::push_lean_escapes("\\", &mut literal).is_err());
    }

    #[test]
    fn non_ascii_scalars_are_written_as_themselves_and_decode_exactly() {
        let text = "% caf\u{e9} \u{3bb} \u{4e2d}\u{6587} \u{1f600} \u{10ffff}\n/* \u{80}\u{7ff}\u{800}\u{ffff}\u{10000} */\ncnf(a,axiom,'q\"\\').\n";
        let literal = lean_string_literal(text).unwrap();
        assert!(
            literal.contains('\u{1f600}')
                && literal.contains('\u{e9}')
                && literal.contains('\u{10ffff}')
        );
        assert!(!literal.contains(r"\u"));
        assert!(literal.contains(r"\n") && literal.contains(r#"\""#) && literal.contains(r"\\"));
        assert_eq!(decode_lean_literal(&literal).as_deref(), Some(text));
    }

    #[test]
    fn json_surrogate_pairs_do_not_decode_to_the_source() {
        // The reason json_string cannot carry characters above U+FFFF into Lean.
        let json = json_string("% \u{1f600}\n").unwrap();
        assert!(json.contains(r"\ud83d\ude00"));
        assert_eq!(decode_lean_literal(&json).as_deref(), Some("% \0\0\n"));
    }

    #[test]
    fn decoder_follows_lean_rules() {
        assert_eq!(
            decode_lean_literal(r#""a\x41\u00e9\t""#).as_deref(),
            Some("aA\u{e9}\t")
        );
        assert_eq!(decode_lean_literal("\"a\\\n   b\"").as_deref(), Some("ab"));
        assert_eq!(decode_lean_literal(r#""\ud800""#).as_deref(), Some("\0"));
        assert_eq!(decode_lean_literal(r#""unterminated"#), None);
        assert_eq!(decode_lean_literal(r#""a" trailing"#), None);
        assert_eq!(decode_lean_literal(r#""\u12""#), None);
    }
}
