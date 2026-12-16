// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
use fang_models::problem::{self, Task};
use fang_models::{Details, Engine, Found, Settings, find_reporting};
use fang_tptp_coverage_candidate::Root;
use std::time::{Duration, Instant};

const CONFIGURATIONS: [(Engine, bool); 3] = [
    (Engine::Sliced, false),
    (Engine::Incremental, false),
    (Engine::Incremental, true),
];

fn run_with(
    text: &str,
    task: Task,
    from: u32,
    to: u32,
    engine: Engine,
    sizes: bool,
) -> (Found, Details) {
    let problem = problem::load(vec![(
        Root::Base,
        "input.p".into(),
        text.as_bytes().to_vec(),
    )])
    .expect("input");
    let mut settings = Settings::new(Instant::now() + Duration::from_secs(20));
    settings.from = from;
    settings.to = to;
    settings.self_check = true;
    settings.engine = engine;
    settings.sort_sizes = sizes;
    let (found, details) = find_reporting(&problem, task, &settings);
    (found.expect("task"), details)
}

/// The outcome without the certificate text, which may differ between engines.
fn outcome(found: &Found) -> String {
    match found {
        Found::Certificate {
            size,
            item,
            self_checked,
            ..
        } => {
            assert!(
                self_checked,
                "every certificate here is small enough to self-check"
            );
            format!("model {size} {item:?}")
        }
        other => format!("{other:?}"),
    }
}

/// Every configuration gives the same outcome, and every model passes the evaluation of the original formulas.
fn agree(text: &str, task: Task, from: u32, to: u32) -> String {
    let outcomes: Vec<String> = CONFIGURATIONS
        .iter()
        .map(|&(engine, sizes)| outcome(&run_with(text, task, from, to, engine, sizes).0))
        .collect();
    assert!(
        outcomes.iter().all(|other| *other == outcomes[0]),
        "{text}: {outcomes:?}"
    );
    outcomes[0].clone()
}

#[test]
fn engines_agree_on_the_finder_fixtures() {
    let cases: [(&str, Task, u32, u32, &str); 11] = [
        (
            "fof(a,axiom,? [X] : p(X)).\nfof(b,axiom,? [X] : ~ p(X)).\n",
            Task::All,
            1,
            4,
            "model 2 None",
        ),
        (
            "fof(a,axiom,p).\nfof(b,axiom,~ p).\n",
            Task::All,
            1,
            4,
            "FunctionFreeExhausted { last: 1 }",
        ),
        (
            "fof(a,axiom,f(\"x\") = \"y\").\n",
            Task::All,
            1,
            4,
            "model 2 None",
        ),
        (
            "fof(a,axiom,p(c)).\nfof(g,conjecture,q(c)).\n",
            Task::Goal(0),
            1,
            4,
            "model 1 Some((0, 1))",
        ),
        (
            "fof(a,axiom,! [X] : (p(X) => q(X))).\nfof(b,axiom,p(c)).\nfof(g,conjecture,q(c)).\n",
            Task::Goal(0),
            1,
            5,
            "FunctionFreeExhausted { last: 1 }",
        ),
        (
            "fof(identity,axiom,! [X] : f(e,X) = X).\nfof(inverse,axiom,! [X] : f(i(X),X) = e).\n\
             fof(associative,axiom,! [X,Y,Z] : f(f(X,Y),Z) = f(X,f(Y,Z))).\nfof(generator,axiom,g != e).\n",
            Task::All,
            1,
            4,
            "model 2 None",
        ),
        (
            "fof(witnesses,axiom,? [X,Y,Z] : (X != Y & X != Z & Y != Z)).\n",
            Task::All,
            1,
            8,
            "model 3 None",
        ),
        (
            "fof(witness,axiom,! [X] : ? [Y] : X != Y).\n",
            Task::All,
            1,
            4,
            "model 2 None",
        ),
        (
            "fof(a,axiom,p(a)).\nfof(b,axiom,~p(a)).\nfof(c,axiom,q(b)).\n",
            Task::All,
            1,
            64,
            "FunctionFreeExhausted { last: 2 }",
        ),
        (
            "fof(witnesses,axiom,? [X,Y,Z] : (X != Y & X != Z & Y != Z)).\n",
            Task::All,
            1,
            2,
            "Exhausted { last: 2 }",
        ),
        (
            "fof(a,axiom,p).\nfof(b,axiom,~p).\n",
            Task::All,
            3,
            8,
            "Exhausted { last: 3 }",
        ),
    ];
    for (text, task, from, to, expected) in cases {
        assert_eq!(agree(text, task, from, to), expected, "{text}");
    }
}

#[test]
fn engines_agree_on_larger_sizes() {
    // Seven distinct constants, a successor without fixed points and a commutative function: sizes 1 to 6 are refuted
    // first. One statement per disequation keeps the formulas shallow.
    let input = format!(
        "{}fof(s,axiom,! [X] : s(X) != X).\nfof(m,axiom,! [X,Y] : m(X,Y) = m(Y,X)).\n",
        distinct(7)
    );
    assert_eq!(agree(&input, Task::All, 1, 10), "model 7 None");
    // Seventeen values pass the pairwise threshold of the at-most-one encoding.
    let input = format!("{}fof(f,axiom,! [X] : f(X) != X).\n", distinct(17));
    assert_eq!(agree(&input, Task::All, 1, 20), "model 17 None");
}

fn distinct(count: usize) -> String {
    let mut text = String::new();
    for first in 0..count {
        for second in first + 1..count {
            text.push_str(&format!(
                "fof(d{first}_{second},axiom,c{first} != c{second}).\n"
            ));
        }
    }
    text
}

#[test]
fn a_monotone_sort_keeps_a_smaller_size_and_the_model_is_extended() {
    // The constants need three elements; the sort of q, r and the witness needs one.
    let input = "fof(a,axiom,(a != b & b != c & a != c)).\n\
                 fof(q,axiom,! [X] : (q(X) | r(X))).\n\
                 fof(e,axiom,? [Y] : ~ q(Y)).\n\
                 fof(link,axiom,! [X] : (s(X) => p(X))).\n\
                 fof(p,axiom,(p(a) & s(b))).\n";
    let (found, details) = run_with(input, Task::All, 1, 8, Engine::Incremental, true);
    assert_eq!(outcome(&found), "model 3 None");
    assert!(details.extended, "{details:?}");
    assert_eq!(details.extension_check, "passed");
    assert!(!details.fallback);
    assert_eq!(details.sorts, 2);
    assert_eq!(details.monotone, 2);
    let mut sizes = details.sizes.clone();
    sizes.sort_unstable();
    assert_eq!(sizes, vec![1, 3]);
    // With equal sizes nothing is extended.
    let (found, details) = run_with(input, Task::All, 1, 8, Engine::Incremental, false);
    assert_eq!(outcome(&found), "model 3 None");
    assert!(!details.extended);
}

#[test]
fn a_bounded_sort_is_never_extended() {
    // `X = a | X = b` bounds every element, so the unsorted problem has no model, although its sorted form has one
    // with two elements in one sort and three in the other. The five constants bound the search.
    let input = "fof(two,axiom,! [X] : (X = a | X = b)).\n\
                 fof(ab,axiom,a != b).\n\
                 fof(three,axiom,(c1 != c2 & c2 != c3 & c1 != c3)).\n";
    assert_eq!(
        agree(input, Task::All, 1, 6),
        "FunctionFreeExhausted { last: 5 }"
    );
}

#[test]
fn an_extended_model_too_large_to_write_is_not_produced() {
    // Four distinct constants need four elements; the twelve argument sorts of p need one each, so the extended
    // table of p would have 4^12 cells.
    let input = format!(
        "{}fof(p,axiom,! [X1,X2,X3,X4,X5,X6,X7,X8,X9,X10,X11,X12] : p(X1,X2,X3,X4,X5,X6,X7,X8,X9,X10,X11,X12)).\n",
        distinct(4)
    );
    let (found, details) = run_with(&input, Task::All, 1, 4, Engine::Incremental, true);
    assert!(
        matches!(
            found,
            Found::Stopped {
                size: 4,
                reason: "model size"
            }
        ),
        "{found:?} {details:?}"
    );
}

#[test]
fn an_extended_model_is_written_with_folded_tables() {
    // The second argument of p has a sort of its own with one element, so p's extended table repeats one column four
    // times: plain it is a dense line of 16 cells, folded over 4 x 1 a line of 4.
    let input = "fof(a,axiom,(a != b & a != c & a != d & b != c & b != d & c != d)).\n\
                 fof(p,axiom,! [Y] : (p(a,Y) & ~ p(b,Y) & p(c,Y) & ~ p(d,Y))).\n";
    let (found, details) = run_with(input, Task::All, 1, 8, Engine::Incremental, true);
    assert_eq!(details.extension_check, "passed");
    match found {
        Found::Certificate { size, text, .. } => {
            assert_eq!(size, 4);
            assert!(text.contains("predicate 70 2 folded 4 1 dense"), "{text}");
        }
        other => panic!("{other:?}"),
    }
}

#[test]
fn the_sliced_engine_tries_per_sort_sizes_when_equal_sizes_pass_the_literal_budget() {
    // Two distinct constants need two elements; the fifteen argument sorts of p and q need one each. At two elements
    // the clause alone grounds to 2^15 clauses of two literals, above the literal budget of 1 MiB (43,690 literals).
    let variables: Vec<String> = (1..=15).map(|index| format!("X{index}")).collect();
    let list = variables.join(",");
    let input = format!(
        "{}fof(pq,axiom,! [{list}] : (p({list}) | q({list}))).\n",
        distinct(2)
    );
    let problem =
        problem::load(vec![(Root::Base, "input.p".into(), input.into_bytes())]).expect("input");
    let mut settings = Settings::new(Instant::now() + Duration::from_secs(20));
    settings.memory_bytes = 1 << 20;
    settings.self_check = true;
    settings.per_sort_after_instance = false;
    let (found, details) = find_reporting(&problem, Task::All, &settings);
    assert!(
        matches!(
            found,
            Ok(Found::Stopped {
                size: 2,
                reason: "instance size"
            })
        ),
        "{found:?}"
    );
    assert!(!details.per_sort_after_instance);
    settings.per_sort_after_instance = true;
    let (found, details) = find_reporting(&problem, Task::All, &settings);
    assert!(details.per_sort_after_instance, "{details:?}");
    assert!(details.extended, "{details:?}");
    assert_eq!(details.extension_check, "passed");
    match found {
        Ok(Found::Certificate {
            size,
            text,
            self_checked,
            ..
        }) => {
            assert_eq!(size, 2);
            assert!(self_checked);
            // Both 15-ary tables are constant, so each takes one line without cells.
            assert!(text.len() < 200, "{text}");
        }
        other => panic!("{other:?}"),
    }
}

#[test]
fn without_a_per_sort_model_the_sliced_stop_is_reported() {
    // The same clause with a third constant that every element equals: the unsorted problem has no model of two
    // elements, and the per-sort search finds none either, so the sliced engine's stop stands.
    let variables: Vec<String> = (1..=15).map(|index| format!("X{index}")).collect();
    let list = variables.join(",");
    let input = format!(
        "{}fof(one,axiom,! [Y] : Y = c0).\nfof(pq,axiom,! [{list}] : (p({list}) | q({list}))).\n",
        distinct(2)
    );
    let problem =
        problem::load(vec![(Root::Base, "input.p".into(), input.into_bytes())]).expect("input");
    let mut settings = Settings::new(Instant::now() + Duration::from_secs(20));
    settings.memory_bytes = 1 << 20;
    settings.to = 2;
    let (found, _) = find_reporting(&problem, Task::All, &settings);
    assert!(!matches!(found, Ok(Found::Certificate { .. })), "{found:?}");
}

/// An argument at or above its position's bound reads the cell of element 0 there.
fn copies_element_zero(cells: &[usize], bounds: &[u32], size: usize) -> bool {
    if bounds.is_empty() {
        return true;
    }
    (0..cells.len()).all(|cell| {
        let mut rest = cell;
        let mut clamped = 0usize;
        let mut scale = 1usize;
        for &bound in bounds.iter().rev() {
            let argument = rest % size;
            rest /= size;
            let kept = if argument < bound as usize {
                argument
            } else {
                0
            };
            clamped += kept * scale;
            scale *= size;
        }
        cells[cell] == cells[clamped]
    })
}

#[test]
fn extended_tables_copy_element_zero_and_the_restricted_check_agrees() {
    // The fixture of a_monotone_sort_keeps_a_smaller_size_and_the_model_is_extended.
    let input = "fof(a,axiom,(a != b & b != c & a != c)).\n\
                 fof(q,axiom,! [X] : (q(X) | r(X))).\n\
                 fof(e,axiom,? [Y] : ~ q(Y)).\n\
                 fof(link,axiom,! [X] : (s(X) => p(X))).\n\
                 fof(p,axiom,(p(a) & s(b))).\n";
    let problem = problem::load(vec![(
        Root::Base,
        "input.p".into(),
        input.as_bytes().to_vec(),
    )])
    .expect("input");
    let settings = Settings::new(Instant::now() + Duration::from_secs(20));
    let prepared = fang_models::prepare(&problem, Task::All, &settings).expect("task");
    let options = fang_models::incremental::Options {
        from: 1,
        to: 8,
        deadline: settings.deadline,
        initial_conflicts: 1000,
        literal_budget: settings.memory_bytes / 24,
        memory_bytes: settings.memory_bytes as u64 / 4 * 3,
        trace: false,
        sorts: true,
        sort_sizes: true,
        reset_heuristics: false,
    };
    let answer = fang_models::incremental::search(&prepared.signature, &prepared.flat, &options);
    assert!(answer.extended);
    let fang_models::search::Search::Model(model) = answer.search else {
        panic!("no model");
    };
    let size = model.size as usize;
    for (cells, bounds) in model.functions.iter().zip(&model.function_bounds) {
        let cells: Vec<usize> = cells.iter().map(|&value| value as usize).collect();
        assert!(copies_element_zero(&cells, bounds, size));
    }
    for (cells, bounds) in model.predicates.iter().zip(&model.predicate_bounds) {
        let cells: Vec<usize> = cells.iter().map(|&value| usize::from(value)).collect();
        assert!(copies_element_zero(&cells, bounds, size));
    }
    let full = fang_models::evaluate::check(&model, &prepared.formulas, &problem.objects);
    let restricted =
        fang_models::evaluate::check_extension(&model, &prepared.formulas, &problem.objects, None);
    assert_eq!(full, Ok(true));
    assert_eq!(restricted, Ok(true));
}
