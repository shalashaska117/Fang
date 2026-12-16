use super::{certificate_constructor, node_equations, node_equations_v4};

const PROOF: &str = "(fang-proof 8
 (preprocessing expanded-fof-equality-skolem-distributive-v1)
 (input 0 0)
 (eq-factor 1 0 (clause) (clause (pos (eq (f 0 (v 7)) (f 2))))
   (f 0 (v 9)) (f 1) (f 0 (v 7)) (f 2)
   (subst (7 (v 0)) (9 (v 0)))
   (clause (neg (eq (f 1) (f 2))) (pos (eq (f 0 (v 0)) (f 2)))))
 (final 1))";

#[test]
fn factoring_constructor_preserves_terms_residuals_and_bindings() {
    let (_, steps, last) = certificate_constructor(PROOF.as_bytes()).unwrap();
    assert_eq!(last, "1");
    assert_eq!(steps.len(), 2);
    assert_eq!(steps[0], "(.input 0)");
    assert_eq!(
        steps[1],
        "(.equalityFactoring 0 [] [⟨true, .equal (.app 0 [(.var 7)]) (.app 2 [])⟩] (.app 0 [(.var 9)]) (.app 1 []) (.app 0 [(.var 7)]) (.app 2 []) [(7, (.var 0)), (9, (.var 0))] [⟨false, .equal (.app 1 []) (.app 2 [])⟩, ⟨true, .equal (.app 0 [(.var 0)]) (.app 2 [])⟩])"
    );
}

#[test]
fn version_specific_suffix_equations_keep_the_same_bytes_and_values() {
    let (_, steps, last) = certificate_constructor(PROOF.as_bytes()).unwrap();
    let legacy = node_equations(PROOF.as_bytes(), &steps, &last).unwrap();
    let current = node_equations_v4(PROOF.as_bytes(), &steps, &last).unwrap();
    assert_eq!(legacy.len(), 3);
    assert_eq!(current.len(), 3);
    for (old, new) in legacy.iter().zip(&current) {
        assert!(old.contains("Fang.EqualityOrderedCertificateInput.nodes "));
        assert!(!old.contains("v4Nodes"));
        assert_eq!(
            new,
            &old.replace(
                "Fang.EqualityOrderedCertificateInput.nodes ",
                "Fang.EqualityOrderedCertificateInput.v4Nodes "
            )
        );
    }
}

#[test]
fn malformed_factoring_fields_and_negative_parent_are_refused() {
    let short = PROOF.replace(
        "(f 0 (v 9)) (f 1) (f 0 (v 7)) (f 2)",
        "(f 0 (v 9)) (f 1) (f 2)",
    );
    assert!(certificate_constructor(short.as_bytes()).is_err());
    let negative = PROOF.replace("(eq-factor 1 0", "(eq-factor 1 -1");
    assert!(certificate_constructor(negative.as_bytes()).is_err());
}

#[test]
fn factoring_does_not_remove_the_node_cap() {
    let mut oversized =
        String::from("(fang-proof 8 (preprocessing expanded-fof-equality-skolem-distributive-v1)");
    for index in 0..101 {
        oversized.push_str(&format!("(input {index} 0)"));
    }
    oversized.push_str("(final 100))");
    assert!(certificate_constructor(oversized.as_bytes()).is_err());
}
