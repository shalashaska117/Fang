// The generated module's forms, as an allow-list. The text is split into tokens the way Lean splits
// it for the forms the generator emits, and every token must be one the generator emits:
// - the header imports modules of a fixed list, then every command starts at column 0 with
//   `namespace EprGeneratedFront`, `end EprGeneratedFront`, `open`, `set_option` (four names),
//   `def`, `theorem`, `@[cbv_eval] theorem` or `#print axioms`, and these words occur nowhere else;
// - a declared or printed name is a name the generator declares (digit runs compared as one digit);
// - every other identifier is one the generator writes, and every run of operator characters is
//   one it writes; brackets, commas, numbers, `N#suffix` literals and plain string literals may
//   appear anywhere;
// - a line comment must start at column 0; block comments, tabs, `«»`, quotations, `$`, `%` and
//   every character the generator does not write are refused.
// The vocabulary (`forms.tsv`) is the token set of the generator's kernel-mode output on its
// fourteen retained certificate cases, produced by `vocabulary` from those modules, and `.tptp`:
// none of those cases includes a file from the `tptp` root, and a bundle that does (SYN103-1 of the
// EPR development set) adds exactly that token, in the root field of a file key, where `.base`
// stands for the other root. The verifier builds the claim's file keys from the roots the wrapper
// read, so both roots get the same sealing and citation. It also holds `.And`, the conjunction
// constructor that declarations.rs, skolem.rs and removal.rs write and none of those cases used.
// The generator's forms_tests fail when any constructor its emitters can write, or any token of
// the kernel modules of its fixture corpus, is missing here.

use std::collections::BTreeSet;
use std::sync::OnceLock;

/// The modules the generated module may import (the verifier checks the same list).
pub const IMPORTS: [&str; 8] = [
    "FangEprKernelFront",
    "EqualityBridgeKernel",
    "QuantifiedKernelPrimitives",
    "TransformPrimitives",
    "RemovalPrimitives",
    "EprNamingPrimitives",
    "EprNamedBlocks",
    "ModelEntries",
];
/// Options the generated module may set.
pub const OPTIONS: [&str; 4] = [
    "autoImplicit",
    "maxRecDepth",
    "maxHeartbeats",
    "cbv.maxSteps",
];
const HEADS: [&str; 7] = [
    "import",
    "namespace",
    "end",
    "open",
    "set_option",
    "def",
    "theorem",
];
const NAMESPACE: &str = "EprGeneratedFront";
const ATTRIBUTE: &str = "@[cbv_eval]";
const BRACKETS: &str = "()[]{}⟨⟩,";
/// Characters that form operator runs; a run must be one the generator writes.
const OPERATORS: &str = ":=;·-+&×≤∧↓|¬←<>?!*/.∀∃∈→↔≠⁻▸";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Ident,
    Number,
    Scalar,
    Text,
    Bracket,
    Operator,
    Print,
    Attribute,
}

#[derive(Clone, Debug)]
pub struct Token<'a> {
    pub kind: Kind,
    pub text: &'a str,
    pub line: usize,
    pub column: usize,
}

fn ident_start(character: char) -> bool {
    character.is_ascii_alphabetic() || character == '_'
}

fn ident_rest(character: char) -> bool {
    character.is_ascii_alphanumeric()
        || matches!(character, '_' | '\'' | '!' | '?')
        || ('₀'..='₉').contains(&character)
}

/// Splits the module into tokens; comments are dropped.
pub fn lex(module: &str) -> Result<Vec<Token<'_>>, String> {
    let characters: Vec<(usize, char)> = module.char_indices().collect();
    let end_of = |index: usize| characters.get(index).map_or(module.len(), |entry| entry.0);
    let mut tokens = Vec::new();
    let mut index = 0;
    let mut line = 1;
    let mut line_start = 0;
    while let Some(&(offset, character)) = characters.get(index) {
        let column = index - line_start;
        let next = characters.get(index + 1).map(|entry| entry.1);
        let at = |text: &str| module[offset..].starts_with(text);
        let start = index;
        let kind = if character == '\n' {
            index += 1;
            line += 1;
            line_start = index;
            continue;
        } else if character == ' ' {
            index += 1;
            continue;
        } else if at("--") {
            if column != 0 {
                return Err(format!("line {line}: comment inside a line"));
            }
            while characters.get(index).is_some_and(|entry| entry.1 != '\n') {
                index += 1;
            }
            continue;
        } else if at("/-") {
            return Err(format!("line {line}: block comment"));
        } else if character == '"' {
            index += 1;
            loop {
                match characters.get(index).map(|entry| entry.1) {
                    Some('"') => break,
                    Some('\\') => match characters.get(index + 1).map(|entry| entry.1) {
                        Some('"' | '\\') => index += 2,
                        Some('u')
                            if (2..6).all(|step| {
                                characters
                                    .get(index + step)
                                    .is_some_and(|entry| entry.1.is_ascii_hexdigit())
                            }) =>
                        {
                            index += 6
                        }
                        _ => return Err(format!("line {line}: string escape outside the forms")),
                    },
                    Some('\n') | None => {
                        return Err(format!("line {line}: unterminated string"));
                    }
                    Some(_) => index += 1,
                }
            }
            index += 1;
            Kind::Text
        } else if character.is_ascii_digit() {
            while characters
                .get(index)
                .is_some_and(|entry| entry.1.is_ascii_digit())
            {
                index += 1;
            }
            if characters.get(index).is_some_and(|entry| entry.1 == '#')
                && characters
                    .get(index + 1)
                    .is_some_and(|entry| ident_start(entry.1))
            {
                index += 1;
                while characters
                    .get(index)
                    .is_some_and(|entry| ident_rest(entry.1))
                {
                    index += 1;
                }
                Kind::Scalar
            } else {
                Kind::Number
            }
        } else if ident_start(character) || (character == '.' && next.is_some_and(ident_start)) {
            if character == '.' {
                index += 1;
            }
            loop {
                while characters
                    .get(index)
                    .is_some_and(|entry| ident_rest(entry.1))
                {
                    index += 1;
                }
                let dot = characters.get(index).is_some_and(|entry| entry.1 == '.');
                let more = characters
                    .get(index + 1)
                    .is_some_and(|entry| ident_start(entry.1));
                if dot && more {
                    index += 1;
                } else {
                    break;
                }
            }
            Kind::Ident
        } else if at("#print ") && column == 0 {
            index += "#print".chars().count();
            Kind::Print
        } else if at(ATTRIBUTE) && column == 0 {
            index += ATTRIBUTE.chars().count();
            Kind::Attribute
        } else if BRACKETS.contains(character) {
            index += 1;
            Kind::Bracket
        } else if OPERATORS.contains(character) {
            // A `.` before a digit is a projection; a `.` before a letter starts a field name.
            while characters.get(index).is_some_and(|entry| {
                OPERATORS.contains(entry.1)
                    && !(entry.1 == '.'
                        && characters
                            .get(index + 1)
                            .is_some_and(|after| ident_start(after.1)))
            }) {
                index += 1;
            }
            if index == start {
                index += 1;
            }
            Kind::Operator
        } else {
            return Err(format!(
                "line {line}: character U+{:04X} outside the generated forms",
                character as u32
            ));
        };
        tokens.push(Token {
            kind,
            text: &module[offset..end_of(index)],
            line,
            column,
        });
    }
    Ok(tokens)
}

/// A name with every run of ASCII digits replaced by one `0`, so `formula12` reads `formula0`.
pub fn normalize(name: &str) -> String {
    let mut out = String::with_capacity(name.len());
    let mut digits = false;
    for character in name.chars() {
        if character.is_ascii_digit() {
            if !digits {
                out.push('0');
            }
            digits = true;
        } else {
            out.push(character);
            digits = false;
        }
    }
    out
}

/// The tokens the generator emits, by kind: `ident`, `decl`, `operator`, `scalar`.
#[derive(Default)]
pub struct Vocabulary {
    pub idents: BTreeSet<String>,
    pub decls: BTreeSet<String>,
    pub operators: BTreeSet<String>,
    pub scalars: BTreeSet<String>,
}

impl Vocabulary {
    pub fn parse(text: &str) -> Result<Vocabulary, String> {
        let mut vocabulary = Vocabulary::default();
        for line in text.lines().filter(|line| !line.is_empty()) {
            let Some((kind, token)) = line.split_once('\t') else {
                return Err("malformed vocabulary line".into());
            };
            let set = match kind {
                "ident" => &mut vocabulary.idents,
                "decl" => &mut vocabulary.decls,
                "operator" => &mut vocabulary.operators,
                "scalar" => &mut vocabulary.scalars,
                _ => return Err("malformed vocabulary line".into()),
            };
            set.insert(token.to_owned());
        }
        Ok(vocabulary)
    }

    pub fn write(&self) -> String {
        let mut text = String::new();
        for (kind, set) in [
            ("decl", &self.decls),
            ("ident", &self.idents),
            ("operator", &self.operators),
            ("scalar", &self.scalars),
        ] {
            for token in set {
                text.push_str(&format!("{kind}\t{token}\n"));
            }
        }
        text
    }
}

fn frozen() -> &'static Result<Vocabulary, String> {
    static FROZEN: OnceLock<Result<Vocabulary, String>> = OnceLock::new();
    FROZEN.get_or_init(|| Vocabulary::parse(include_str!("forms.tsv")))
}

/// What the structure pass does with the tokens outside the command heads.
enum Mode<'a> {
    Check(&'a Vocabulary),
    Collect(&'a mut Vocabulary),
}

fn simple(token: &Token) -> bool {
    token.kind == Kind::Ident && !token.text.contains('.')
}

/// The structure pass, shared by the check and by the derivation of the vocabulary.
fn walk(tokens: &[Token], mut mode: Mode) -> Result<(), String> {
    let refuse = |token: &Token, what: &str| Err(format!("line {}: {what}", token.line));
    let mut index = 0;
    let mut imports = BTreeSet::new();
    while let Some(token) = tokens.get(index)
        && token.kind == Kind::Ident
        && token.text == "import"
        && token.column == 0
    {
        let Some(name) = tokens.get(index + 1) else {
            return refuse(token, "import without a module");
        };
        if name.line != token.line || !IMPORTS.contains(&name.text) || !imports.insert(name.text) {
            return refuse(token, "import outside the pinned set");
        }
        index += 2;
    }
    if imports.is_empty() {
        return Err("the module imports nothing".into());
    }
    let mut inside = false;
    // The rest of the line after a head must be exactly `expected`, in order.
    let exact = |index: usize, expected: &[&str]| {
        let head = &tokens[index];
        let rest: Vec<&str> = tokens[index + 1..]
            .iter()
            .take_while(|token| token.line == head.line)
            .map(|token| token.text)
            .collect();
        rest == expected
    };
    while let Some(token) = tokens.get(index) {
        let head = token.column == 0
            && (token.kind == Kind::Print
                || token.kind == Kind::Attribute
                || (token.kind == Kind::Ident && HEADS.contains(&token.text)));
        if token.kind == Kind::Ident && HEADS.contains(&token.text) && token.column != 0 {
            return refuse(token, &format!("{} inside a line", token.text));
        }
        if !head {
            match token.kind {
                Kind::Ident => {
                    let name = normalize(token.text);
                    match &mut mode {
                        Mode::Check(vocabulary) if !vocabulary.idents.contains(&name) => {
                            return refuse(
                                token,
                                &format!("{} is outside the generated forms", token.text),
                            );
                        }
                        Mode::Check(_) => {}
                        Mode::Collect(vocabulary) => {
                            vocabulary.idents.insert(name);
                        }
                    }
                }
                Kind::Operator => match &mut mode {
                    Mode::Check(vocabulary) if !vocabulary.operators.contains(token.text) => {
                        return refuse(
                            token,
                            &format!("operator {} is outside the generated forms", token.text),
                        );
                    }
                    Mode::Check(_) => {}
                    Mode::Collect(vocabulary) => {
                        vocabulary.operators.insert(token.text.to_owned());
                    }
                },
                Kind::Scalar => {
                    let suffix = token.text.split_once('#').map_or("", |pair| pair.1);
                    match &mut mode {
                        Mode::Check(vocabulary) if !vocabulary.scalars.contains(suffix) => {
                            return refuse(token, "scalar literal outside the generated forms");
                        }
                        Mode::Check(_) => {}
                        Mode::Collect(vocabulary) => {
                            vocabulary.scalars.insert(suffix.to_owned());
                        }
                    }
                }
                Kind::Number | Kind::Text | Kind::Bracket => {}
                Kind::Print | Kind::Attribute => {
                    return refuse(token, "command inside a line");
                }
            }
            index += 1;
            continue;
        }
        let mut declared = |name: &Token| -> Result<(), String> {
            if !simple(name) || name.line != token.line {
                return refuse(name, "declared name is not a simple name");
            }
            match &mut mode {
                Mode::Check(vocabulary) if !vocabulary.decls.contains(&normalize(name.text)) => {
                    refuse(
                        name,
                        &format!("{} is not a name the generator declares", name.text),
                    )
                }
                Mode::Check(_) => Ok(()),
                Mode::Collect(vocabulary) => {
                    vocabulary.decls.insert(normalize(name.text));
                    Ok(())
                }
            }
        };
        match (token.kind, token.text) {
            (Kind::Ident, "import") => return refuse(token, "import after the header"),
            (Kind::Ident, "namespace") => {
                if inside || !exact(index, &[NAMESPACE]) {
                    return refuse(token, "namespace outside the generated forms");
                }
                inside = true;
                index += 2;
            }
            (Kind::Ident, "end") => {
                if !inside || !exact(index, &[NAMESPACE]) {
                    return refuse(token, "end outside the generated forms");
                }
                inside = false;
                index += 2;
            }
            (Kind::Ident, "open") => {
                let mut count = 0;
                index += 1;
                while let Some(item) = tokens.get(index)
                    && item.line == token.line
                {
                    match item.kind {
                        Kind::Ident => {
                            let name = normalize(item.text);
                            match &mut mode {
                                Mode::Check(vocabulary) if !vocabulary.idents.contains(&name) => {
                                    return refuse(
                                        item,
                                        &format!(
                                            "open {} is outside the generated forms",
                                            item.text
                                        ),
                                    );
                                }
                                Mode::Check(_) => {}
                                Mode::Collect(vocabulary) => {
                                    vocabulary.idents.insert(name);
                                }
                            }
                            count += 1;
                        }
                        Kind::Bracket if item.text == "(" || item.text == ")" => {}
                        _ => return refuse(item, "open outside the generated forms"),
                    }
                    index += 1;
                }
                if !inside || count == 0 {
                    return refuse(token, "open outside the generated forms");
                }
            }
            (Kind::Ident, "set_option") => {
                let name = tokens.get(index + 1);
                let value = tokens.get(index + 2);
                let after = tokens.get(index + 3);
                let well_formed = name
                    .is_some_and(|name| name.line == token.line && OPTIONS.contains(&name.text))
                    && value.is_some_and(|value| {
                        value.line == token.line
                            && (value.kind == Kind::Number
                                || value.text == "false"
                                || value.text == "true")
                    })
                    && after.is_none_or(|after| after.line != token.line);
                if !inside || !well_formed {
                    return refuse(token, "set_option outside the generated forms");
                }
                index += 3;
            }
            (Kind::Ident, "def" | "theorem") => {
                if !inside {
                    return refuse(token, "declaration outside the namespace");
                }
                let name = tokens.get(index + 1).ok_or("declaration without a name")?;
                declared(name)?;
                index += 2;
            }
            (Kind::Attribute, _) => {
                let keyword = tokens.get(index + 1);
                if !inside
                    || !keyword.is_some_and(|keyword| {
                        keyword.line == token.line && keyword.text == "theorem"
                    })
                {
                    return refuse(token, "attribute outside the generated forms");
                }
                let name = tokens.get(index + 2).ok_or("declaration without a name")?;
                declared(name)?;
                index += 3;
            }
            (Kind::Print, _) => {
                let name = tokens.get(index + 2);
                let well_formed = tokens
                    .get(index + 1)
                    .is_some_and(|word| word.line == token.line && word.text == "axioms")
                    && tokens
                        .get(index + 3)
                        .is_none_or(|after| after.line != token.line);
                if !inside || !well_formed {
                    return refuse(token, "#print outside the generated forms");
                }
                declared(name.ok_or("#print without a name")?)?;
                index += 3;
            }
            _ => return refuse(token, "command outside the generated forms"),
        }
    }
    if inside {
        return Err("namespace left open".into());
    }
    Ok(())
}

/// Checks the generated module against the frozen vocabulary.
pub fn check(module: &str) -> Result<(), String> {
    let vocabulary = frozen().as_ref().map_err(Clone::clone)?;
    walk(&lex(module)?, Mode::Check(vocabulary))
}

/// The vocabulary of a set of modules, for `forms.tsv`.
pub fn derive(modules: &[String]) -> Result<Vocabulary, String> {
    let mut vocabulary = Vocabulary::default();
    for module in modules {
        walk(&lex(module)?, Mode::Collect(&mut vocabulary))?;
    }
    Ok(vocabulary)
}

#[cfg(test)]
mod tests {
    use super::*;

    const CNF: &str = include_str!("../tests/fixtures/cnf.lean");

    /// Words that run code, change elaboration, define syntax or add assumptions.
    const DANGEROUS: [&str; 60] = [
        "axiom",
        "instance",
        "attribute",
        "macro",
        "macro_rules",
        "syntax",
        "notation",
        "notation3",
        "infix",
        "infixl",
        "infixr",
        "prefix",
        "postfix",
        "elab",
        "elab_rules",
        "declare_syntax_cat",
        "initialize",
        "builtin_initialize",
        "unsafe",
        "partial",
        "opaque",
        "local",
        "scoped",
        "export",
        "deriving",
        "structure",
        "inductive",
        "class",
        "mutual",
        "run_cmd",
        "run_elab",
        "run_meta",
        "run_tac",
        "by_elab",
        "native_decide",
        "sorry",
        "admit",
        "stop",
        "noncomputable",
        "implemented_by",
        "extern",
        "Lean",
        "IO",
        "System",
        "ofReduceBool",
        "trustCompiler",
        "abbrev",
        "letI",
        "haveI",
        "binder_predicate",
        "simproc",
        "dsimproc",
        "unif_hint",
        "example",
        "s!",
        "m!",
        "f!",
        "meta",
        "module",
        "variable",
    ];

    #[test]
    fn frozen_vocabulary_has_no_dangerous_word() {
        let vocabulary = frozen().as_ref().expect("vocabulary");
        for word in DANGEROUS {
            assert!(!vocabulary.idents.contains(word), "{word}");
            assert!(!vocabulary.decls.contains(word), "{word}");
        }
    }

    #[test]
    fn retained_module_passes() {
        assert_eq!(check(CNF), Ok(()));
    }

    #[test]
    fn other_forms_are_refused() {
        let anchor = "namespace EprGeneratedFront\nopen Fang.TptpCandidate\n";
        assert!(CNF.contains(anchor));
        for (inserted, reason) in [
            (
                "def Fang.NativeLimits.byteLimit : Nat := 2048 * 1024\n",
                "simple name",
            ),
            ("abbrev frame2 := 1\n", "abbrev"),
            ("def frame := letI := 1; 2\n", "letI"),
            (
                "binder_predicate x \" > \" y:term => y\n",
                "binder_predicate",
            ),
            ("notation3 \"T\" => True\n", "notation3"),
            (
                "instance (priority := high) evil : OfNat UInt8 32 := ⟨UInt8.ofNat 33⟩\n",
                "instance",
            ),
            ("axiom cheat : False\n", "axiom"),
            ("macro_rules | _ => default\n", "macro_rules"),
            (
                "macro_rules | `(theorem t : $_ := $_) => `(theorem t : True := trivial)\n",
                "character",
            ),
            ("set_option hygiene false in\n", "set_option"),
            ("set_option maxHeartbeats 0 in\n", "set_option"),
            ("open Lean in\n", "open"),
            ("#eval 1\n", "character"),
            ("#print \"x\"\n", "#print"),
            ("/-- doc -/\n", "block comment"),
            ("def frame2 := 1 -- note\n", "comment"),
            ("def frame := s!\"x\"\n", "s!"),
            ("def frame2 := «IO».println\n", "character"),
            ("def frame2 := `x\n", "character"),
            ("\tdef frame2 := 1\n", "character"),
            ("@[simp] theorem frame2 : True := trivial\n", "character"),
            ("import EprNamedBlocks\n", "import"),
            (
                "theorem ByteUnsatisfiable : True := trivial\n",
                "not a name the generator declares",
            ),
            ("  def frame2 := 1\n", "inside a line"),
            ("simproc frame2 (x) := fun _ => pure .continue\n", "simproc"),
            ("example : True := trivial\n", "example"),
            ("def frame2 := 1 %[1]\n", "character"),
            ("def frame2 := \"a\\nb\"\n", "string escape"),
        ] {
            let module = CNF.replacen(anchor, &format!("{anchor}{inserted}"), 1);
            let refused = check(&module).expect_err(inserted);
            assert!(refused.contains(reason), "{inserted}: {refused}");
        }
    }

    #[test]
    fn both_roots_of_a_file_key_pass() {
        assert!(CNF.contains("root := .base"));
        assert_eq!(
            check(&CNF.replace("root := .base", "root := .tptp")),
            Ok(())
        );
        let refused = check(&CNF.replace("root := .base", "root := .other")).unwrap_err();
        assert!(
            refused.contains(".other is outside the generated forms"),
            "{refused}"
        );
    }

    #[test]
    fn late_and_missing_headers_are_refused() {
        assert!(check(&format!("{CNF}import EprNamedBlocks\n")).is_err());
        let body = CNF.split_once("\n\n").expect("header").1;
        assert!(check(body).is_err());
        assert!(check(&CNF.replacen("end EprGeneratedFront\n", "", 1)).is_err());
    }

    #[test]
    fn derivation_reproduces_the_frozen_vocabulary_for_its_tokens() {
        let derived = derive(&[CNF.to_owned()]).expect("derive");
        let vocabulary = frozen().as_ref().expect("vocabulary");
        assert!(derived.idents.is_subset(&vocabulary.idents));
        assert!(derived.decls.is_subset(&vocabulary.decls));
        assert!(derived.operators.is_subset(&vocabulary.operators));
    }

    #[test]
    fn normalization_merges_digit_runs() {
        assert_eq!(normalize("removal_source12_eq"), "removal_source0_eq");
        assert_eq!(normalize("Forall₂"), "Forall₂");
    }
}
