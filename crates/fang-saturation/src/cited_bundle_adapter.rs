// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Experimental signed-bundle adapter, built against the isolated research
//! bundle APIs. Its output is an unchecked candidate for the role-v6 checker.

use fang_saturation::{cited, options::Options, producer::Refutation};
use fang_tptp_coverage_candidate::Bundle;
use fang_tptp_signed_bundle::{
    Error as BundleError, InputOriginError, cited_inputs, premise_line, prepare_bundle_task_named,
    prepare_cited_task_named,
};
use fang_tptp_signed_roles::{Limits, Selection};
use std::time::Instant;

pub struct Config<'a> {
    /// Discovery can use wider producer limits than the checked kept task.
    pub discovery_limits: &'a Limits,
    /// Must match the record used by the role-v6 checker.
    pub replay_limits: &'a Limits,
    /// The naming threshold of premise discovery only. The kept task is always prepared at the checker record's
    /// threshold (`final_limits::NAMING_THRESHOLD`): the certificate does not carry a threshold, and the checker
    /// numbers the kept clauses at its own, so a kept task named at another threshold cites clauses the checker
    /// does not have.
    pub discovery_naming_threshold: usize,
    pub options: &'a Options,
    /// Absolute deadlines include loading and preparation; callers set them
    /// before reading input. Discovery is clamped to the overall deadline.
    pub discovery_deadline: Option<Instant>,
    pub deadline: Option<Instant>,
    pub memory_mib: Option<u64>,
    /// Includes the premise line, newline, and proof, as read by the checker.
    pub certificate_bytes: usize,
}

#[derive(Debug)]
pub enum AdapterError {
    Preparation(BundleError),
    Mapping(InputOriginError),
    CitationOrder,
}

#[derive(Debug)]
pub enum Error {
    Preparation(BundleError),
    Refutation(cited::Error<AdapterError>),
    CertificateBytes,
    Deadline,
}

/// Prepare the full task, discover premise items, then prepare and refute the
/// kept task with its own numbering. Only the second proof is serialized.
#[cfg(test)]
pub fn produce(
    bundle: &Bundle,
    selection: Selection,
    config: &Config<'_>,
) -> Result<String, Error> {
    produce_with_kind(bundle, selection, config).map(|(text, _)| text)
}

/// `produce`, also saying whether the kept proof is a version-9 splitting certificate.
pub fn produce_with_kind(
    bundle: &Bundle,
    selection: Selection,
    config: &Config<'_>,
) -> Result<(String, bool), Error> {
    let expired = || config.deadline.is_some_and(|end| Instant::now() >= end);
    if expired() {
        return Err(Error::Deadline);
    }
    let (flat, prepared) = prepare_bundle_task_named(
        bundle,
        selection,
        config.discovery_limits,
        config.discovery_naming_threshold,
    )
    .map_err(Error::Preparation)?;
    let candidate = cited::refute(
        prepared,
        config.options,
        config.discovery_deadline,
        config.deadline,
        config.memory_mib,
        |prepared, inputs| cited_inputs(&flat, prepared, inputs).map_err(AdapterError::Mapping),
        |items| {
            let (canonical, _, prepared) = prepare_cited_task_named(
                bundle,
                selection,
                items,
                config.replay_limits,
                fang_saturation::final_limits::NAMING_THRESHOLD,
            )
            .map_err(AdapterError::Preparation)?;
            // The map promises expansion order. Reject a disagreement rather
            // than writing a premise list for a different kept task.
            if canonical != items {
                return Err(AdapterError::CitationOrder);
            }
            Ok(prepared)
        },
        // The premise line and its newline precede the proof.
        |items| {
            config
                .certificate_bytes
                .saturating_sub(premise_line(items).len().saturating_add(1))
        },
    )
    .map_err(Error::Refutation)?;
    let mut output = premise_line(&candidate.premises);
    let size = output
        .len()
        .checked_add(1)
        .and_then(|n| n.checked_add(candidate.text.len()));
    // The replay's cap already leaves room for the premise line, so this only guards that bound.
    if size.is_none_or(|n| n > config.certificate_bytes) {
        return Err(Error::CertificateBytes);
    }
    output.push('\n');
    output.push_str(&candidate.text);
    if expired() {
        return Err(Error::Deadline);
    }
    Ok((output, candidate.split))
}

/// The CLI may translate these outcomes to its established resource/unknown
/// protocol. This adapter never reports a proved SZS status.
pub fn search_outcome(error: &Error) -> Option<&Refutation> {
    match error {
        Error::Refutation(cited::Error::Discovery(outcome) | cited::Error::Replay(outcome)) => {
            Some(outcome)
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fang_tptp_coverage_candidate::Root;
    use fang_tptp_signed_bundle::sealed;
    use std::time::Duration;

    #[test]
    fn complete_envelope_counts_the_premise_line_in_the_byte_limit() {
        let bundle = sealed(vec![(
            Root::Base,
            "main.p".into(),
            b"fof(a,axiom,p). fof(b,axiom,~p).".to_vec(),
        )]);
        let limits = Limits::default();
        let options = Options::preset("step5").unwrap();
        let mut config = Config {
            discovery_limits: &limits,
            replay_limits: &limits,
            discovery_naming_threshold: 8,
            options: &options,
            discovery_deadline: None,
            deadline: None,
            memory_mib: None,
            certificate_bytes: 1 << 20,
        };
        let output = produce(&bundle, Selection::Inputs, &config).unwrap();
        let line = "(premises (item 0 0) (item 0 1))\n";
        assert!(output.starts_with(line));
        config.certificate_bytes = output.len();
        assert_eq!(
            produce(&bundle, Selection::Inputs, &config).unwrap(),
            output
        );
        // One byte less: the proof alone still fits, but the replay's cap leaves room for the premise line, so the
        // replay refuses it as an oversize proof and states the proof's own size.
        config.certificate_bytes -= 1;
        match produce(&bundle, Selection::Inputs, &config) {
            Err(Error::Refutation(cited::Error::Replay(Refutation::CertificateBytes {
                needed,
            }))) => {
                assert_eq!(needed, output.len() - line.len())
            }
            other => panic!("expected the replay's byte refusal, got {other:?}"),
        }
    }

    /// The items of a premise line `(premises (item F S) ...)`.
    fn premise_items(line: &str) -> Vec<(usize, usize)> {
        let body = line
            .strip_prefix("(premises")
            .and_then(|rest| rest.strip_suffix(')'))
            .expect("premise line");
        body.split("(item ")
            .skip(1)
            .map(|item| {
                let (file, statement) = item
                    .trim_end()
                    .trim_end_matches(')')
                    .split_once(' ')
                    .expect("item numbers");
                (file.parse().unwrap(), statement.parse().unwrap())
            })
            .collect()
    }

    /// One small input whose clausification depends on the naming threshold: a disjunction of an `a`-literal and a
    /// `b`-literal conjunction distributes into `a * b` clauses, and is named when that exceeds the threshold. With
    /// `nested`, a second axiom nests such a disjunction one level deeper; an unused axiom of the same shape is
    /// always present. The conjecture, or with `inputs` its negation as axioms, needs the disjunctions.
    fn threshold_input(a: usize, b: usize, nested: bool, inputs: bool) -> Vec<u8> {
        let conjunction = |name: &str, count: usize| {
            (1..=count)
                .map(|index| format!("{name}{index}(X)"))
                .collect::<Vec<_>>()
                .join(" & ")
        };
        let mut text = format!(
            "fof(d,axiom,![X]:(({}) | ({}))).\n",
            conjunction("p", a),
            conjunction("q", b)
        );
        text.push_str(&format!(
            "fof(unused,axiom,![X]:(({}) | ({}))).\n",
            conjunction("u", b + 1),
            conjunction("v", a + 1)
        ));
        if nested {
            text.push_str(&format!(
                "fof(e,axiom,![X]:(~p1(X) | ({}) | (({}) & r1(X)))).\n",
                conjunction("r", b),
                conjunction("s", a + 1)
            ));
        }
        let goal = if nested { "r1" } else { "p1" };
        if inputs {
            text.push_str(&format!(
                "fof(n1,axiom,~{goal}(c)).\nfof(n2,axiom,~q1(c)).\n"
            ));
        } else {
            text.push_str(&format!("fof(g,conjecture,![X]:({goal}(X) | q1(X))).\n"));
        }
        text.into_bytes()
    }

    /// For every discovery threshold, the written certificate is the proof of exactly the task the checker
    /// prepares from its premise line at the record threshold: replaying that task gives the same proof bytes.
    #[test]
    fn certificates_are_over_the_record_threshold_task_for_every_discovery_threshold() {
        use fang_saturation::final_limits::NAMING_THRESHOLD;
        use fang_saturation::producer::refute_prepared_portfolio;
        use fang_tptp_signed_bundle::prepare_cited_task_named;
        let limits = Limits::default();
        let options = Options::preset("step5").unwrap();
        let thresholds = [1, 2, 3, 4, 6, 8, 9, 12, 16, 24, 32, 64, 256, usize::MAX];
        let shapes = [
            (1, 1),
            (2, 2),
            (2, 3),
            (3, 3),
            (2, 5),
            (4, 4),
            (3, 6),
            (5, 5),
            (4, 8),
            (6, 6),
        ];
        let (mut certificates, mut kept_differs) = (0, 0);
        for (a, b) in shapes {
            for nested in [false, true] {
                for inputs in [false, true] {
                    let bundle = sealed(vec![(
                        Root::Base,
                        "main.p".into(),
                        threshold_input(a, b, nested, inputs),
                    )]);
                    let selection = if inputs {
                        Selection::Inputs
                    } else {
                        Selection::Goal(0)
                    };
                    for threshold in thresholds {
                        let config = Config {
                            discovery_limits: &limits,
                            replay_limits: &limits,
                            discovery_naming_threshold: threshold,
                            options: &options,
                            discovery_deadline: None,
                            deadline: None,
                            memory_mib: None,
                            certificate_bytes: 1 << 20,
                        };
                        let case =
                            format!("a={a} b={b} nested={nested} inputs={inputs} t={threshold}");
                        let output = produce(&bundle, selection, &config)
                            .unwrap_or_else(|error| panic!("{case}: {error:?}"));
                        let (line, proof) = output.split_once('\n').expect("premise line");
                        let items = premise_items(line);
                        let prepare = |at| {
                            prepare_cited_task_named(&bundle, selection, &items, &limits, at)
                                .unwrap_or_else(|error| panic!("{case}: {error:?}"))
                                .2
                        };
                        let checked = prepare(NAMING_THRESHOLD);
                        if fang_tptp_signed_roles::render(&prepare(threshold))
                            != fang_tptp_signed_roles::render(&checked)
                        {
                            kept_differs += 1;
                        }
                        match refute_prepared_portfolio(&checked, &options, None, None) {
                            Refutation::Candidate { text, .. } => {
                                assert_eq!(text, proof, "{case}")
                            }
                            other => panic!("{case}: {other:?}"),
                        }
                        certificates += 1;
                    }
                }
            }
        }
        assert_eq!(certificates, shapes.len() * 4 * thresholds.len());
        // The inputs exercise the threshold: many kept tasks clausify differently at their discovery threshold.
        assert!(kept_differs >= 100, "{kept_differs}");
    }

    #[test]
    fn goal_without_premises_has_an_explicit_empty_premise_line() {
        let bundle = sealed(vec![(
            Root::Base,
            "main.p".into(),
            b"fof(g,conjecture,$true).".to_vec(),
        )]);
        let limits = Limits::default();
        let options = Options::preset("step5").unwrap();
        let config = Config {
            discovery_limits: &limits,
            replay_limits: &limits,
            discovery_naming_threshold: 8,
            options: &options,
            discovery_deadline: None,
            deadline: None,
            memory_mib: None,
            certificate_bytes: 1 << 20,
        };
        assert!(
            produce(&bundle, Selection::Goal(0), &config)
                .unwrap()
                .starts_with("(premises)\n")
        );
    }

    #[test]
    fn expired_budget_stops_before_preparation() {
        // Deliberately malformed input distinguishes an early deadline from
        // input preparation and prevents accidental work after expiration.
        let bundle = sealed(vec![(Root::Base, "bad.p".into(), b"malformed".to_vec())]);
        let limits = Limits::default();
        let options = Options::preset("step5").unwrap();
        let config = Config {
            discovery_limits: &limits,
            replay_limits: &limits,
            discovery_naming_threshold: 8,
            options: &options,
            discovery_deadline: None,
            deadline: Some(Instant::now() - Duration::from_secs(1)),
            memory_mib: None,
            certificate_bytes: 1 << 20,
        };
        assert!(matches!(
            produce(&bundle, Selection::Inputs, &config),
            Err(Error::Deadline)
        ));
    }

    #[test]
    fn replay_uses_its_own_limits_after_successful_discovery() {
        let bundle = sealed(vec![(
            Root::Base,
            "main.p".into(),
            b"fof(a,axiom,p). fof(b,axiom,~p).".to_vec(),
        )]);
        let discovery = Limits::default();
        let mut replay = discovery.clone();
        replay.max_predicates = 0;
        let options = Options::preset("step5").unwrap();
        let config = Config {
            discovery_limits: &discovery,
            replay_limits: &replay,
            discovery_naming_threshold: 8,
            options: &options,
            discovery_deadline: None,
            deadline: None,
            memory_mib: None,
            certificate_bytes: 1 << 20,
        };
        assert!(matches!(
            produce(&bundle, Selection::Inputs, &config),
            Err(Error::Refutation(cited::Error::Preparation(
                AdapterError::Preparation(_)
            )))
        ));
    }
}
