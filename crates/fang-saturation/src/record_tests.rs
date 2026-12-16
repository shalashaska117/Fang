// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The stats record of a search that finds nothing: why each slice and each lane stopped, the counters of the signed
//! route's slices, and the sampled trace.

use crate::options::Options;
use crate::portfolio::take_reports;
use crate::producer::{Refutation, refute_prepared_portfolio};
use crate::search::{Limits, Search, Stop};
use std::time::{Duration, Instant};

/// Unprovable and endless: the conjecture's atom occurs nowhere else, and the axioms build ever more terms.
const ENDLESS: &[u8] = b"fof(a,axiom,p(a)). fof(f,axiom,![X]:(p(X)=>p(f(X)))). \
    fof(h,axiom,![X]:(p(X)=>p(h(X)))). fof(c,conjecture,q).";

fn prepared() -> fang_tptp_signed_roles::Prepared {
    fang_tptp_signed_roles::prepare_task(
        ENDLESS,
        fang_tptp_signed_roles::Selection::Goal(0),
        &fang_tptp_signed_roles::Limits::default(),
    )
    .unwrap()
}

fn options(settings: &[(&str, &str)]) -> Options {
    let settings: Vec<(String, String)> = settings
        .iter()
        .map(|(key, value)| (key.to_string(), value.to_string()))
        .collect();
    Options::from_settings(&settings).unwrap()
}

#[test]
fn a_sequential_pass_records_why_each_slice_stopped() {
    let _ = take_reports();
    let options = options(&[
        ("portfolio", "1/step5,index:on;1/step3"),
        ("work_limit", "40000000"),
    ]);
    let result = refute_prepared_portfolio(&prepared(), &options, None, None);
    assert!(
        matches!(result, Refutation::Stopped("work limit")),
        "{result:?}"
    );
    let reports = take_reports();
    assert!(reports.contains("\"mode\":\"sequential\""), "{reports}");
    assert!(reports.contains("\"stop\":\"exhausted\""), "{reports}");
    assert_eq!(reports.matches("\"end\":\"work\"").count(), 2, "{reports}");
    assert_eq!(
        reports.matches("\"counts\":{\"input_clauses\"").count(),
        2,
        "{reports}"
    );
    // Off by default: no trace.
    assert!(!reports.contains("\"trace\""), "{reports}");
}

#[test]
fn a_parallel_pass_states_how_each_lane_ended() {
    let _ = take_reports();
    let options = options(&[
        ("portfolio", "1/step5,index:on;1/step3;1/step5"),
        ("work_limit", "30000000"),
        ("parallel_workers", "2"),
        ("parallel_cpu_ms", "60000"),
    ]);
    let result = refute_prepared_portfolio(
        &prepared(),
        &options,
        Some(Instant::now() + Duration::from_secs(60)),
        Some(1024),
    );
    assert!(matches!(result, Refutation::Stopped(_)), "{result:?}");
    let reports = take_reports();
    // Three slices on two lanes: lane 0 runs slices 0 and 2, lane 1 slice 1, and both end with their schedules.
    assert!(reports.contains("\"unstarted_slices\":0"), "{reports}");
    assert!(
        reports.contains("{\"lane\":0,\"slices_run\":2,\"slices_planned\":2,"),
        "{reports}"
    );
    assert!(
        reports.contains("{\"lane\":1,\"slices_run\":1,\"slices_planned\":1,"),
        "{reports}"
    );
    assert_eq!(
        reports.matches("\"end\":\"schedule done\"").count(),
        2,
        "{reports}"
    );
    assert_eq!(reports.matches("\"end\":\"work\"").count(), 3, "{reports}");
    assert!(reports.contains("\"rss_peak_kib\":"), "{reports}");
    assert!(!reports.contains("\"memory_stop_kib\""), "{reports}");
}

#[test]
fn a_candidate_ends_its_lane_and_the_pass_stops_the_other() {
    let _ = take_reports();
    let prepared = fang_tptp_signed_roles::prepare_task(
        b"fof(a,axiom,p(a)). fof(c,conjecture,p(a)).",
        fang_tptp_signed_roles::Selection::Goal(0),
        &fang_tptp_signed_roles::Limits::default(),
    )
    .unwrap();
    let options = options(&[
        ("portfolio", "1/step5;1/step5;1/step5;1/step5"),
        ("work_limit", "30000000"),
        ("parallel_workers", "2"),
        ("parallel_cpu_ms", "60000"),
    ]);
    let result = refute_prepared_portfolio(
        &prepared,
        &options,
        Some(Instant::now() + Duration::from_secs(60)),
        Some(1024),
    );
    assert!(matches!(result, Refutation::Candidate { .. }), "{result:?}");
    let reports = take_reports();
    assert!(reports.contains("\"end\":\"candidate\""), "{reports}");
    assert!(reports.contains("\"end\":\"proof\""), "{reports}");
    // Each lane ran at most one of its two slices before the stop.
    assert!(!reports.contains("\"unstarted_slices\":0"), "{reports}");
}

/// The sampled trace and the given-clause count of one search on the endless problem.
fn sampled(sample: &str) -> (Option<String>, u64) {
    let prepared = prepared();
    let options = options(&[("preset", "step5"), ("trace_sample", sample)]);
    let mut search = Search::new(
        &prepared.clauses,
        &prepared.function_arities,
        &prepared.predicate_arities,
        &options,
        Limits {
            work: Some(300_000_000),
            ..Limits::default()
        },
    )
    .unwrap();
    assert_eq!(search.run(), Stop::Work);
    (search.samples_json(), search.stats.given)
}

#[test]
fn the_sampled_trace_is_bounded_evenly_spaced_and_repeatable() {
    let (trace, given) = sampled("1");
    let trace = trace.expect("trace_sample is on");
    assert!(given >= 256, "{given}");
    let interval: u64 = trace["{\"interval\":".len()..]
        .split(',')
        .next()
        .unwrap()
        .parse()
        .unwrap();
    assert!(interval >= 2, "{trace}");
    let rows = trace.split("\"rows\":[").nth(1).unwrap();
    let firsts: Vec<u64> = rows
        .split('[')
        .skip(1)
        .map(|row| row.split(',').next().unwrap().parse().unwrap())
        .collect();
    assert!(!firsts.is_empty() && firsts.len() < 128, "{trace}");
    assert!(firsts.iter().all(|count| count % interval == 0), "{trace}");
    assert!(firsts.windows(2).all(|pair| pair[1] == pair[0] + interval));
    // The same search gives the same trace; off gives none.
    assert_eq!(sampled("1").0.unwrap(), trace);
    assert_eq!(sampled("0").0, None);
}

#[test]
fn a_top_level_sample_reaches_every_slice_that_sets_none() {
    let options = options(&[
        ("portfolio", "1/step5;1/step5,trace_sample:7"),
        ("trace_sample", "3"),
    ]);
    assert_eq!(options.portfolio[0].1.trace_sample, 3);
    assert_eq!(options.portfolio[1].1.trace_sample, 7);
    assert!(Options::from_settings(&[("trace_sample".into(), "x".into())]).is_err());
}

#[test]
fn sampling_leaves_the_certificate_unchanged() {
    use crate::producer::refute_prepared;
    let prepared = fang_tptp_signed_roles::prepare_task(
        b"fof(i,axiom,![X]:f(f(X))=X). fof(m,axiom,![X,Y]:(p(X,Y)=>p(f(X),Y))). fof(b,axiom,p(a,b)). \
          fof(c,conjecture,p(f(f(f(a))),b)).",
        fang_tptp_signed_roles::Selection::Goal(0),
        &fang_tptp_signed_roles::Limits::default(),
    )
    .unwrap();
    let text = |sample: &str| match refute_prepared(
        &prepared,
        &options(&[("preset", "step5"), ("trace_sample", sample)]),
        None,
        None,
    ) {
        Refutation::Candidate { text, .. } => text,
        other => panic!("{other:?}"),
    };
    assert_eq!(text("1"), text("0"));
}
