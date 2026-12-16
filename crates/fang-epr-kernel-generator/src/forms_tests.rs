// The EPR kernel wrapper refuses a generated module with any token outside its vocabulary
// (fang-epr-runtime/src/forms.rs and forms.tsv). These tests fail when the generator can write a token the
// vocabulary lacks: every constructor each formula, term and literal emitter can write, and the whole kernel
// module of each fixture under tests/fixtures/forms (inputs, the producer's certificate, the selection).

#[path = "../../fang-epr-runtime/src/forms.rs"]
#[allow(dead_code)]
mod forms;

use super::{Output, Piece, expression, generate};
use crate::{conversion, declarations, removal, skolem};
use fang::syntax::{Literal, Term};
use fang_equality_inference_core::Atom;
use fang_quantified_fof_core::{Formula, Nnf};
use fang_tptp_coverage_candidate::Root;
use fang_tptp_signed_roles::Selection;
use std::collections::BTreeSet;
use std::path::Path;

fn vocabulary() -> forms::Vocabulary {
    forms::Vocabulary::parse(include_str!("../../fang-epr-runtime/src/forms.tsv")).unwrap()
}

/// The tokens of a module fragment that the vocabulary lacks, as `kind token`.
fn outside(fragment: &str) -> BTreeSet<String> {
    let vocabulary = vocabulary();
    let mut found = BTreeSet::new();
    for token in forms::lex(fragment).unwrap() {
        let known = match token.kind {
            forms::Kind::Ident => vocabulary.idents.contains(&forms::normalize(token.text)),
            forms::Kind::Operator => vocabulary.operators.contains(token.text),
            forms::Kind::Scalar => vocabulary
                .scalars
                .contains(token.text.split_once('#').map_or("", |pair| pair.1)),
            _ => true,
        };
        if !known {
            found.insert(format!("{:?} {}", token.kind, token.text));
        }
    }
    found
}

// Each match is exhaustive and each arm names its variant by a constant index into the list beside it. A new
// variant stops these tests from compiling until it has an arm; an index past the end of the list is a compile
// error (`unconditional_panic`); and the test compares the variants the samples reach with the whole list, so a
// listed variant that no sample renders fails it.
const TERMS: [&str; 2] = ["Var", "Fun"];

fn term_variants(value: &Term, seen: &mut BTreeSet<&'static str>) {
    match value {
        Term::Var(_) => {
            seen.insert(TERMS[0]);
        }
        Term::Fun(_, arguments) => {
            seen.insert(TERMS[1]);
            arguments
                .iter()
                .for_each(|argument| term_variants(argument, seen));
        }
    }
}

const FORMULAS: [&str; 9] = [
    "Atom", "True", "False", "Not", "And", "Or", "Implies", "Forall", "Exists",
];

fn formula_variants(value: &Formula, seen: &mut BTreeSet<&'static str>) {
    let name = match value {
        Formula::Atom(_, arguments) => {
            arguments
                .iter()
                .for_each(|argument| term_variants(argument, seen));
            FORMULAS[0]
        }
        Formula::True => FORMULAS[1],
        Formula::False => FORMULAS[2],
        Formula::Not(body) => {
            formula_variants(body, seen);
            FORMULAS[3]
        }
        Formula::And(left, right) => {
            formula_variants(left, seen);
            formula_variants(right, seen);
            FORMULAS[4]
        }
        Formula::Or(left, right) => {
            formula_variants(left, seen);
            formula_variants(right, seen);
            FORMULAS[5]
        }
        Formula::Implies(left, right) => {
            formula_variants(left, seen);
            formula_variants(right, seen);
            FORMULAS[6]
        }
        Formula::Forall(_, body) => {
            formula_variants(body, seen);
            FORMULAS[7]
        }
        Formula::Exists(_, body) => {
            formula_variants(body, seen);
            FORMULAS[8]
        }
    };
    seen.insert(name);
}

const NNFS: [&str; 8] = [
    "Literal+", "Literal-", "True", "False", "And", "Or", "Forall", "Exists",
];

fn nnf_variants(value: &Nnf, seen: &mut BTreeSet<&'static str>) {
    let name = match value {
        Nnf::Literal(literal) => {
            literal
                .arguments
                .iter()
                .for_each(|argument| term_variants(argument, seen));
            if literal.positive { NNFS[0] } else { NNFS[1] }
        }
        Nnf::True => NNFS[2],
        Nnf::False => NNFS[3],
        Nnf::And(left, right) => {
            nnf_variants(left, seen);
            nnf_variants(right, seen);
            NNFS[4]
        }
        Nnf::Or(left, right) => {
            nnf_variants(left, seen);
            nnf_variants(right, seen);
            NNFS[5]
        }
        Nnf::Forall(_, body) => {
            nnf_variants(body, seen);
            NNFS[6]
        }
        Nnf::Exists(_, body) => {
            nnf_variants(body, seen);
            NNFS[7]
        }
    };
    seen.insert(name);
}

const GROUND_NNFS: [&str; 6] = ["Literal+", "Literal-", "True", "False", "And", "Or"];

fn ground_nnf_variants(value: &fang_fof_core::Nnf, seen: &mut BTreeSet<&'static str>) {
    use fang_fof_core::Nnf as Ground;
    let name = match value {
        Ground::Literal(literal) => {
            literal
                .arguments
                .iter()
                .for_each(|argument| term_variants(argument, seen));
            if literal.positive {
                GROUND_NNFS[0]
            } else {
                GROUND_NNFS[1]
            }
        }
        Ground::True => GROUND_NNFS[2],
        Ground::False => GROUND_NNFS[3],
        Ground::And(left, right) => {
            ground_nnf_variants(left, seen);
            ground_nnf_variants(right, seen);
            GROUND_NNFS[4]
        }
        Ground::Or(left, right) => {
            ground_nnf_variants(left, seen);
            ground_nnf_variants(right, seen);
            GROUND_NNFS[5]
        }
    };
    seen.insert(name);
}

const ATOMS: [&str; 2] = ["Predicate", "Equal"];

fn atom_variant(value: &Atom) -> &'static str {
    match value {
        Atom::Predicate(..) => ATOMS[0],
        Atom::Equal(..) => ATOMS[1],
    }
}

/// The union of the lists; their names must be distinct within each list.
fn all(lists: &[&[&'static str]]) -> BTreeSet<&'static str> {
    for list in lists {
        let distinct: BTreeSet<_> = list.iter().collect();
        assert_eq!(distinct.len(), list.len(), "duplicate variant name");
    }
    lists.iter().flat_map(|list| list.iter().copied()).collect()
}

fn terms() -> Vec<Term> {
    vec![
        Term::Var(0),
        Term::Fun(3, vec![Term::Var(1), Term::Fun(4, Vec::new())]),
    ]
}

fn literal(positive: bool, arguments: Vec<Term>) -> Literal {
    Literal {
        positive,
        predicate: 2,
        arguments,
    }
}

fn every_formula() -> Formula {
    let atom = Formula::Atom(2, terms());
    let constant = Formula::Atom(5, Vec::new());
    let connectives = Formula::And(
        Box::new(atom),
        Box::new(Formula::Or(
            Box::new(Formula::Not(Box::new(Formula::True))),
            Box::new(Formula::Implies(
                Box::new(Formula::False),
                Box::new(constant),
            )),
        )),
    );
    Formula::Forall(0, Box::new(Formula::Exists(1, Box::new(connectives))))
}

fn every_nnf() -> Nnf {
    let body = Nnf::And(
        Box::new(Nnf::Literal(literal(true, terms()))),
        Box::new(Nnf::Or(
            Box::new(Nnf::Literal(literal(false, Vec::new()))),
            Box::new(Nnf::And(Box::new(Nnf::True), Box::new(Nnf::False))),
        )),
    );
    Nnf::Forall(0, Box::new(Nnf::Exists(1, Box::new(body))))
}

fn every_ground_nnf() -> fang_fof_core::Nnf {
    use fang_fof_core::Nnf as Ground;
    Ground::And(
        Box::new(Ground::Literal(literal(true, terms()))),
        Box::new(Ground::Or(
            Box::new(Ground::Literal(literal(false, Vec::new()))),
            Box::new(Ground::And(Box::new(Ground::True), Box::new(Ground::False))),
        )),
    )
}

#[test]
fn every_emitted_constructor_is_in_the_vocabulary() {
    let formula = every_formula();
    let mut seen = BTreeSet::new();
    formula_variants(&formula, &mut seen);
    assert_eq!(seen, all(&[&FORMULAS, &TERMS]));
    let nnf = every_nnf();
    let mut seen = BTreeSet::new();
    nnf_variants(&nnf, &mut seen);
    assert_eq!(seen, all(&[&NNFS, &TERMS]));
    let ground = every_ground_nnf();
    let mut seen = BTreeSet::new();
    ground_nnf_variants(&ground, &mut seen);
    assert_eq!(seen, all(&[&GROUND_NNFS, &TERMS]));
    let numeric = vec![literal(true, terms()), literal(false, Vec::new())];
    let equality = vec![
        fang_equality_inference_core::Literal {
            positive: true,
            atom: Atom::Equal(Term::Var(0), Term::Fun(3, vec![Term::Var(1)])),
        },
        fang_equality_inference_core::Literal {
            positive: false,
            atom: Atom::Predicate(2, terms()),
        },
    ];
    let atoms: BTreeSet<_> = equality
        .iter()
        .map(|literal| atom_variant(&literal.atom))
        .collect();
    assert_eq!(atoms, all(&[&ATOMS]));

    let mut out = Output::default();
    let mut write = || -> std::fmt::Result {
        declarations::formula(&mut out, &formula)?;
        out.0.push('\n');
        expression(&mut out, Piece::Formula(&formula))?;
        out.0.push('\n');
        skolem::nnf(&mut out, &nnf)?;
        out.0.push('\n');
        removal::nnf(&mut out, &ground)?;
        out.0.push('\n');
        for bridge in [true, false] {
            conversion::numeric(&mut out, &numeric, bridge)?;
            out.0.push('\n');
            conversion::numeric(&mut out, &Vec::new(), bridge)?;
            out.0.push('\n');
            conversion::equality(&mut out, &equality, bridge)?;
            out.0.push('\n');
            conversion::equality(&mut out, &Vec::new(), bridge)?;
            out.0.push('\n');
        }
        Ok(())
    };
    write().unwrap();
    let missing = outside(&out.0);
    assert!(
        missing.is_empty(),
        "outside forms.tsv: {missing:?}\n{}",
        out.0
    );
}

fn selection(text: &str) -> Selection {
    match text.trim() {
        "inputs" => Selection::Inputs,
        other => Selection::Goal(other.strip_prefix("goal ").unwrap().parse().unwrap()),
    }
}

#[test]
fn every_fixture_module_passes_the_wrapper_forms_check() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/forms");
    let mut cases: Vec<_> = std::fs::read_dir(&root)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    cases.sort();
    assert!(cases.len() >= 15, "{cases:?}");
    let frozen = vocabulary();
    let mut failures = Vec::new();
    let mut missing = BTreeSet::new();
    for case in &cases {
        let input = std::fs::read(case.join("input.p")).unwrap();
        let certificate = std::fs::read_to_string(case.join("certificate")).unwrap();
        let selected = selection(&std::fs::read_to_string(case.join("selection")).unwrap());
        let module = generate(
            vec![(Root::Base, "top.p".to_owned(), input)],
            selected,
            "kernel",
            Some(&certificate),
        )
        .unwrap_or_else(|error| panic!("{}: {error}", case.display()));
        if let Err(error) = forms::check(&module) {
            failures.push(format!("{}: {error}", case.display()));
        }
        let derived = forms::derive(&[module]).unwrap();
        for (kind, set, known) in [
            ("ident", &derived.idents, &frozen.idents),
            ("decl", &derived.decls, &frozen.decls),
            ("operator", &derived.operators, &frozen.operators),
            ("scalar", &derived.scalars, &frozen.scalars),
        ] {
            missing.extend(
                set.difference(known)
                    .map(|token| format!("{kind}\t{token}")),
            );
        }
    }
    assert!(
        failures.is_empty() && missing.is_empty(),
        "{failures:#?}\nmissing:\n{}",
        missing.into_iter().collect::<Vec<_>>().join("\n")
    );
}
