// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
use fang_models::problem::{self, Task};
use fang_models::{Found, Settings, find};
use fang_tptp_coverage_candidate::Root;
use std::time::{Duration, Instant};

fn run(text: &str, task: Task, to: u32) -> Found {
    let problem = problem::load(vec![(
        Root::Base,
        "input.p".into(),
        text.as_bytes().to_vec(),
    )])
    .expect("input");
    let mut settings = Settings::new(Instant::now() + Duration::from_secs(20));
    settings.to = to;
    settings.self_check = true;
    find(&problem, task, &settings).expect("task")
}

fn certificate(found: Found) -> (u32, String) {
    match found {
        Found::Certificate { size, text, .. } => (size, text),
        other => panic!("no model: {other:?}"),
    }
}

#[test]
fn two_elements_for_a_predicate_and_its_negation() {
    let (size, text) = certificate(run(
        "fof(a,axiom,? [X] : p(X)).\nfof(b,axiom,? [X] : ~ p(X)).\n",
        Task::All,
        4,
    ));
    assert_eq!(size, 2);
    assert!(text.starts_with("fang-model 1\ndomain 2\n") && text.ends_with("end\n"));
    // Only the input predicate has a table; the Skolem constants do not.
    assert_eq!(
        text.lines()
            .filter(|line| line.starts_with("predicate 70 1 "))
            .count(),
        1
    );
    assert!(!text.contains("function"));
}

#[test]
fn contradiction_has_no_model() {
    match run("fof(a,axiom,p).\nfof(b,axiom,~ p).\n", Task::All, 4) {
        Found::FunctionFreeExhausted { last } => assert_eq!(last, 1),
        other => panic!("{other:?}"),
    }
}

#[test]
fn distinct_objects_get_different_elements() {
    let (size, text) = certificate(run("fof(a,axiom,f(\"x\") = \"y\").\n", Task::All, 4));
    assert_eq!(size, 2);
    // "x" and "y" are named with their leading 0x00 byte.
    assert!(text.contains("function 0078 0 dense"));
    assert!(text.contains("function 0079 0 dense"));
}

#[test]
fn countermodel_makes_the_goal_false() {
    let input = "fof(a,axiom,p(c)).\nfof(g,conjecture,q(c)).\n";
    match run(input, Task::Goal(0), 4) {
        Found::Certificate { size, item, .. } => {
            assert_eq!(size, 1);
            assert_eq!(item, Some((0, 1)));
        }
        other => panic!("{other:?}"),
    }
}

#[test]
fn entailed_goal_has_no_countermodel() {
    let input =
        "fof(a,axiom,! [X] : (p(X) => q(X))).\nfof(b,axiom,p(c)).\nfof(g,conjecture,q(c)).\n";
    assert!(matches!(
        run(input, Task::Goal(0), 5),
        Found::FunctionFreeExhausted { last: 1 }
    ));
}

#[test]
fn equations_and_nested_terms() {
    // A group of order two where the generator is not the identity.
    let input = "fof(identity,axiom,! [X] : f(e,X) = X).\n\
                 fof(inverse,axiom,! [X] : f(i(X),X) = e).\n\
                 fof(associative,axiom,! [X,Y,Z] : f(f(X,Y),Z) = f(X,f(Y,Z))).\n\
                 fof(generator,axiom,g != e).\n";
    let (size, _) = certificate(run(input, Task::All, 4));
    assert_eq!(size, 2);
}

#[test]
fn skolem_constants_are_included_in_the_function_free_bound() {
    let (size, _) = certificate(run(
        "fof(witnesses,axiom,? [X,Y,Z] : (X != Y & X != Z & Y != Z)).\n",
        Task::All,
        8,
    ));
    assert_eq!(size, 3);
}

#[test]
fn dependent_skolem_functions_disable_the_small_domain_bound() {
    let (size, _) = certificate(run(
        "fof(witness,axiom,! [X] : ? [Y] : X != Y).\n",
        Task::All,
        4,
    ));
    assert_eq!(size, 2);
}

#[test]
fn function_free_search_respects_an_explicit_larger_start_domain() {
    let problem = problem::load(vec![(
        Root::Base,
        "input.p".into(),
        b"fof(premise,axiom,! [X] : p(X)).\n".to_vec(),
    )])
    .unwrap();
    let mut settings = Settings::new(Instant::now() + Duration::from_secs(20));
    settings.from = 16;
    settings.to = 32;
    settings.self_check = true;
    let (size, _) = certificate(find(&problem, Task::All, &settings).unwrap());
    assert_eq!(size, 16);
}

#[test]
fn pairwise_distinct_constants_bound_the_domain_from_below() {
    // c0..c4 are pairwise distinct and c5 differs from c0 only; one non-unit clause and one binary function do not
    // count.
    let mut text = String::new();
    for first in 0..5 {
        for second in first + 1..5 {
            text.push_str(&format!(
                "cnf(d{first}_{second},axiom,c{first} != c{second}).\n"
            ));
        }
    }
    text.push_str(
        "cnf(e,axiom,c5 != c0).\ncnf(f,axiom,c5 != c1 | p).\ncnf(g,axiom,f(c0,c1) != c2).\n",
    );
    let problem = problem::load(vec![(
        Root::Base,
        "input.p".into(),
        text.clone().into_bytes(),
    )])
    .unwrap();
    let settings = Settings::new(Instant::now() + Duration::from_secs(20));
    let prepared = fang_models::prepare(&problem, Task::All, &settings).unwrap();
    assert_eq!(
        fang_models::search::distinct_constants(&prepared.signature, &prepared.flat),
        5
    );
    // The search starts at 5 and the model there passes the evaluation of the original formulas.
    let (size, _) = certificate(run(&text, Task::All, 8));
    assert_eq!(size, 5);
}

#[test]
fn exhausted_constant_domain_remains_a_failed_search() {
    let result = run(
        "fof(a,axiom,p(a)).\nfof(b,axiom,~p(a)).\nfof(c,axiom,q(b)).\n",
        Task::All,
        64,
    );
    assert!(matches!(result, Found::FunctionFreeExhausted { last: 2 }));
}

#[test]
fn stopping_below_the_small_model_bound_does_not_exhaust_it() {
    let result = run(
        "fof(witnesses,axiom,? [X,Y,Z] : (X != Y & X != Z & Y != Z)).\n",
        Task::All,
        2,
    );
    assert!(matches!(result, Found::Exhausted { last: 2 }));
}

#[test]
fn starting_above_one_does_not_claim_all_domains_were_exhausted() {
    let problem = problem::load(vec![(
        Root::Base,
        "input.p".into(),
        b"fof(a,axiom,p).\nfof(b,axiom,~p).\n".to_vec(),
    )])
    .unwrap();
    let mut settings = Settings::new(Instant::now() + Duration::from_secs(20));
    settings.from = 3;
    settings.to = 8;
    assert!(matches!(
        find(&problem, Task::All, &settings).unwrap(),
        Found::Exhausted { last: 3 }
    ));
}

#[test]
fn the_least_herbrand_model_comes_first_for_a_horn_input() {
    let problem = problem::load(vec![(
        Root::Base,
        "input.p".into(),
        b"cnf(a,axiom,p(a)).\ncnf(b,axiom,~p(X) | q(f(X))).\n".to_vec(),
    )])
    .expect("input");
    let mut settings = Settings::new(Instant::now() + Duration::from_secs(20));
    settings.herbrand = true;
    let (found, details) = fang_models::find_reporting(&problem, Task::All, &settings);
    assert_eq!(details.herbrand, "built");
    // a, f(a) and the junk element.
    let (size, text) = certificate(found.expect("task"));
    assert_eq!(size, 3);
    assert!(text.contains("function 66 1 sparse 2 1 0 1\n"));
    // From a later domain size, as when a slice resumes, the search runs alone.
    settings.from = 2;
    let (_, details) = fang_models::find_reporting(&problem, Task::All, &settings);
    assert_eq!(details.herbrand, "");
    // Without Horn clauses the builder says why and the search answers.
    settings.from = 1;
    let problem = problem::load(vec![(
        Root::Base,
        "input.p".into(),
        b"cnf(a,axiom,p(a) | q(a)).\n".to_vec(),
    )])
    .expect("input");
    let (found, details) = fang_models::find_reporting(&problem, Task::All, &settings);
    assert_eq!(details.herbrand, "not Horn");
    assert!(matches!(found, Ok(Found::Certificate { .. })));
}

fn herbrand(text: &str, task: Task) -> (u32, String) {
    let problem = problem::load(vec![(
        Root::Base,
        "input.p".into(),
        text.as_bytes().to_vec(),
    )])
    .expect("input");
    let mut settings = Settings::new(Instant::now() + Duration::from_secs(20));
    settings.herbrand = true;
    let (found, details) = fang_models::find_reporting(&problem, task, &settings);
    assert_eq!(details.herbrand, "built");
    certificate(found.expect("task"))
}

#[test]
fn the_least_herbrand_model_keeps_a_junk_element() {
    // No constant and no fact: the junk element alone.
    let (size, text) = herbrand("cnf(c,axiom,~p(X) | q(X)).\n", Task::All);
    assert_eq!(size, 1);
    assert!(text.contains("predicate 70 1 sparse 0 0\n"));
    // A Skolem constant of a negative clause is the junk element, where the conjecture fails.
    let (size, text) = herbrand(
        "fof(a,axiom,p(a)).\nfof(c,conjecture,![X]: p(X)).\n",
        Task::Goal(0),
    );
    assert_eq!(size, 2);
    assert!(text.contains("predicate 70 1 sparse 0 1 0\n"));
    // The witness of `? [X] : ~ p(X)` is the junk element, so `q` need not hold.
    let (size, text) = herbrand(
        "fof(a,axiom,p(a)).\nfof(b,axiom,(?[X]: ~p(X)) | q).\n",
        Task::All,
    );
    assert_eq!(size, 2);
    assert!(text.contains("predicate 71 0 dense 0\n"));
}

#[test]
fn formulas_are_read_to_the_native_height_on_request() {
    // 100 nested negations: past the coverage default height 64, within FORMULA_DEPTH_CEILING (2,984).
    let mut text = String::from("fof(a,axiom,");
    for _ in 0..100 {
        text.push_str("~ ");
    }
    text.push_str("p).\n");
    let files = || vec![(Root::Base, "input.p".to_string(), text.as_bytes().to_vec())];
    assert!(problem::load(files()).is_err());
    let problem =
        problem::load_to_depth(files(), fang_tptp_coverage_candidate::FORMULA_DEPTH_CEILING)
            .expect("input");
    let mut settings = Settings::new(Instant::now() + Duration::from_secs(20));
    settings.self_check = true;
    let (size, _) = certificate(find(&problem, Task::All, &settings).expect("task"));
    assert_eq!(size, 1);
}
