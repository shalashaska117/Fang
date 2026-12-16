// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Resource and serializer boundaries of the integrated candidate producer.
use fang_models::certificate::{MAXIMUM_BYTES, MAXIMUM_WRITTEN_CELLS, render};
use fang_models::problem::{self, Problem, Symbol, Task};
use fang_models::search::Model;
use fang_models::{Engine, Found, Settings, find};
use fang_tptp_coverage_candidate::Root;
use std::collections::BTreeSet;
use std::time::{Duration, Instant};

fn tables(arities: &[usize]) -> (Problem, Model, BTreeSet<u32>) {
    let problem = Problem {
        functions: vec![],
        predicates: arities
            .iter()
            .enumerate()
            .map(|(i, &arity)| Symbol {
                name: format!("p{i}"),
                arity,
            })
            .collect(),
        statements: vec![],
        objects: vec![],
    };
    let model = Model {
        size: 2,
        functions: vec![],
        predicates: arities
            .iter()
            .map(|&arity| (0..1usize << arity).map(|i| i % 2 == 0).collect())
            .collect(),
        function_bounds: vec![],
        predicate_bounds: vec![],
    };
    (problem, model, (0..arities.len() as u32).collect())
}

#[test]
fn written_cell_limit_refuses_before_the_byte_limit() {
    let (problem, model, selected) = tables(&[16, 16, 16, 16, 16, 16, 16, 15]);
    let accepted = render(&problem, &model, &BTreeSet::new(), &selected).unwrap();
    assert!(accepted.len() < MAXIMUM_BYTES);
    assert!(model.predicates.iter().map(Vec::len).sum::<usize>() < MAXIMUM_WRITTEN_CELLS);
    let (problem, model, selected) = tables(&[16, 16, 16, 16, 16, 16, 16, 15, 14]);
    let cells = model.predicates.iter().map(Vec::len).sum::<usize>();
    assert!(cells > MAXIMUM_WRITTEN_CELLS);
    // Dense boolean values take two bytes each; the headers fit in the remaining byte allowance.
    assert!(cells * 2 + 1000 < MAXIMUM_BYTES);
    assert_eq!(
        render(&problem, &model, &BTreeSet::new(), &selected),
        Err("certificate size")
    );
}

#[test]
fn certificate_byte_limit_includes_the_hexadecimal_names() {
    let (mut problem, model, selected) = tables(&[0]);
    let small = render(&problem, &model, &BTreeSet::new(), &selected).unwrap();
    let overhead = small.len() - 2 * problem.predicates[0].name.len();
    let name_bytes = (MAXIMUM_BYTES - overhead) / 2;
    problem.predicates[0].name = "p".repeat(name_bytes);
    let boundary = render(&problem, &model, &BTreeSet::new(), &selected).unwrap();
    assert!(boundary.len() <= MAXIMUM_BYTES && boundary.len() + 2 > MAXIMUM_BYTES);
    problem.predicates[0].name.push('p');
    assert_eq!(
        render(&problem, &model, &BTreeSet::new(), &selected),
        Err("certificate size")
    );
}

fn input() -> Problem {
    problem::load(vec![(
        Root::Base,
        "input.p".into(),
        b"cnf(p,axiom,p(a)).\n".to_vec(),
    )])
    .unwrap()
}

#[test]
fn expired_deadline_never_returns_a_candidate() {
    let problem = input();
    for (engine, sort_sizes) in [
        (Engine::Sliced, false),
        (Engine::Incremental, false),
        (Engine::Incremental, true),
    ] {
        let mut settings = Settings::new(Instant::now() - Duration::from_secs(1));
        settings.engine = engine;
        settings.sort_sizes = sort_sizes;
        assert!(matches!(
            find(&problem, Task::All, &settings).unwrap(),
            Found::Stopped { reason: "time", .. }
        ));
    }
}

#[test]
fn zero_instance_budget_never_returns_a_candidate() {
    let problem = input();
    for (engine, sort_sizes) in [
        (Engine::Sliced, false),
        (Engine::Incremental, false),
        (Engine::Incremental, true),
    ] {
        let mut settings = Settings::new(Instant::now() + Duration::from_secs(5));
        settings.memory_bytes = 0;
        settings.engine = engine;
        settings.sort_sizes = sort_sizes;
        assert!(matches!(
            find(&problem, Task::All, &settings).unwrap(),
            Found::Stopped {
                reason: "instance size",
                ..
            }
        ));
    }
}

#[test]
fn instance_size_stop_names_a_resume_memory_that_cannot_ground_it() {
    // Six distinct constants rule out sizes below 6; a 6-ary predicate makes the instances grow fast.
    let mut text = String::new();
    for first in 0..6 {
        for second in first + 1..6 {
            text.push_str(&format!(
                "cnf(d{first}_{second},axiom,c{first}!=c{second}).\n"
            ));
        }
    }
    text.push_str("cnf(p,axiom,p(X1,X2,X3,X4,X5,X6)|q(X1)).\n");
    let problem = problem::load(vec![(Root::Base, "input.p".into(), text.into_bytes())]).unwrap();
    let stop = |resume: Option<usize>| {
        let mut settings = Settings::new(Instant::now() + Duration::from_secs(10));
        settings.memory_bytes = 1 << 20;
        settings.per_sort_after_instance = false;
        settings.resume_memory_bytes = resume;
        find(&problem, Task::All, &settings).unwrap()
    };
    let Found::Stopped {
        size,
        reason: "instance size",
    } = stop(None)
    else {
        panic!("the small memory stops on the instance size");
    };
    // The same memory cannot ground the stopped domain either.
    assert!(matches!(
        stop(Some(1 << 20)),
        Found::Stopped { size: beyond, reason: fang_models::BEYOND_RESUME } if beyond == size
    ));
    // A resume memory that grounds the stopped domain keeps the plain reason.
    assert!(matches!(
        stop(Some(1 << 40)),
        Found::Stopped {
            reason: "instance size",
            ..
        }
    ));
}

#[test]
fn expanded_tables_share_one_model_byte_budget() {
    let mut text = String::new();
    for first in 0..8 {
        for second in first + 1..8 {
            text.push_str(&format!(
                "cnf(d{first}_{second},axiom,c{first}!=c{second}).\n"
            ));
        }
    }
    // Every table is below the per-table cap, but their expanded vectors need 125 MiB in total.
    for symbol in 0..500 {
        text.push_str(&format!(
            "cnf(p{symbol},axiom,p{symbol}(X1,X2,X3,X4,X5,X6)).\n"
        ));
    }
    let problem = problem::load(vec![(Root::Base, "input.p".into(), text.into_bytes())]).unwrap();
    let mut settings = Settings::new(Instant::now() + Duration::from_secs(10));
    settings.memory_bytes = 16 << 20;
    settings.engine = Engine::Incremental;
    settings.sort_sizes = true;
    settings.to = 8;
    assert!(matches!(
        find(&problem, Task::All, &settings).unwrap(),
        Found::Stopped {
            reason: "model size",
            ..
        }
    ));
}
