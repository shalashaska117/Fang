// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Development-benchmark inputs whose kernel replay ended in Error: the generated modules Lean refused or linted.
use std::path::PathBuf;

use fang_v8_kernel::generator::generate;

const FINISH: &str = "  all_goals (repeat' constructor)\n";

fn module(case: &str, name: &str) -> String {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/kernel-errors")
        .join(case);
    let read = |file: &str| std::fs::read(root.join(file)).unwrap();
    let generated = generate(&read("input.p"), &read("proof.fang"), &read("witness.json")).unwrap();
    let (_, text) = generated
        .modules
        .iter()
        .find(|(module, _)| module == name)
        .unwrap();
    String::from_utf8(text.clone()).unwrap()
}

#[test]
fn form_feed_and_vertical_tab_sources_use_lean_escapes() {
    for case in ["occ-0067", "occ-0157"] {
        for name in ["EqInstanceDecoded", "EqInstanceFixedAudit"] {
            let text = module(case, name);
            assert!(
                text.contains(r"\u000c") && text.contains(r"\u000b"),
                "{case} {name}"
            );
            assert!(
                !text.contains(r"\f") && !text.contains(r"\b"),
                "{case} {name}"
            );
        }
    }
}

#[test]
fn constant_axioms_get_no_finishing_tactic() {
    // fof(a,axiom,$false).: simp proves axioms_eq alone.
    let text = module("occ-0146", "EqInstanceEncoded");
    assert!(text.contains("theorem axioms_eq "));
    assert!(!text.contains("all_goals"));
    // fof(a,axiom,![Unused]:$false).: the binder leaves goals for the finishing tactic.
    let text = module("occ-0070", "EqInstanceEncoded");
    assert_eq!(text.matches(FINISH).count(), 1);
    // A propositional input keeps it too.
    let text = module("occ-0157", "EqInstanceEncoded");
    assert!(text.matches(FINISH).count() >= 1);
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

#[test]
fn form_feed_in_a_certificate_uses_a_lean_escape() {
    // The certificate lexer takes VT and FF as layout, so a certificate may contain them too.
    let root =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/kernel-errors/occ-0146");
    let read = |file: &str| std::fs::read(root.join(file)).unwrap();
    let certificate = read("proof.fang");
    let changed = String::from_utf8(certificate.clone())
        .unwrap()
        .replacen("(input 0 0)", "(input\u{c}0\u{b}0)", 1)
        .into_bytes();
    assert_ne!(changed, certificate);
    let witness = String::from_utf8(read("witness.json")).unwrap().replacen(
        &hex(&certificate),
        &hex(&changed),
        1,
    );
    let generated = generate(&read("input.p"), &changed, witness.as_bytes()).unwrap();
    for name in ["EqInstanceDecoded", "EqInstanceFixedAudit"] {
        let (_, text) = generated
            .modules
            .iter()
            .find(|(module, _)| module == name)
            .unwrap();
        let text = String::from_utf8(text.clone()).unwrap();
        assert!(text.contains(r"(input\u000c0\u000b0)"), "{name}");
        assert!(!text.contains(r"\f") && !text.contains(r"\b"), "{name}");
    }
}
