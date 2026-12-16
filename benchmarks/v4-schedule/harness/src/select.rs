// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Greedy selection of a schedule with unequal slice lengths from single-strategy proof times.
//!
//! The producer runs portfolio slices in order and restarts each slice from scratch, so a slice of
//! length `L` proves a problem when the strategy's recorded time, times a safety margin, is at most `L`.
//! Each greedy step appends the slice (strategy, length) that proves the most new problems per second.
//! A strategy may appear again later with a longer length: that is a restart, and it costs its full length.

/// Recorded proof times in seconds: `times[problem][strategy]`, `None` when the task was not checked.
#[derive(Clone, Debug)]
pub struct Matrix {
    pub problems: Vec<String>,
    pub strategies: Vec<String>,
    pub times: Vec<Vec<Option<f64>>>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Slice {
    pub strategy: usize,
    pub seconds: f64,
}

/// Whether a slice of `seconds` proves a task whose recorded time is `time`.
pub fn proves(time: Option<f64>, seconds: f64, margin: f64) -> bool {
    time.is_some_and(|t| t * margin <= seconds)
}

/// The greedy schedule within `budget` seconds. Lengths are recorded times times `margin`, at least `min_slice`.
pub fn greedy(matrix: &Matrix, budget: f64, margin: f64, min_slice: f64) -> Vec<Slice> {
    let mut covered = vec![false; matrix.problems.len()];
    let mut schedule = Vec::new();
    let mut used = 0.0;
    loop {
        let left = budget - used;
        let mut best: Option<(f64, usize, Slice)> = None;
        for strategy in 0..matrix.strategies.len() {
            let mut lengths: Vec<f64> = matrix
                .times
                .iter()
                .zip(&covered)
                .filter(|(_, covered)| !**covered)
                .filter_map(|(row, _)| row[strategy])
                .map(|t| (t * margin).max(min_slice))
                .filter(|length| *length <= left)
                .collect();
            lengths.sort_by(f64::total_cmp);
            lengths.dedup();
            for seconds in lengths {
                let gained = matrix
                    .times
                    .iter()
                    .zip(&covered)
                    .filter(|(row, covered)| !**covered && proves(row[strategy], seconds, margin))
                    .count();
                let ratio = gained as f64 / seconds;
                let better = match best {
                    None => true,
                    Some((best_ratio, best_gained, best_slice)) => {
                        ratio > best_ratio
                            || (ratio == best_ratio && gained > best_gained)
                            || (ratio == best_ratio
                                && gained == best_gained
                                && seconds < best_slice.seconds)
                    }
                };
                if gained > 0 && better {
                    best = Some((ratio, gained, Slice { strategy, seconds }));
                }
            }
        }
        let Some((_, _, slice)) = best else {
            return schedule;
        };
        for (row, covered) in matrix.times.iter().zip(covered.iter_mut()) {
            if proves(row[slice.strategy], slice.seconds, margin) {
                *covered = true;
            }
        }
        used += slice.seconds;
        schedule.push(slice);
    }
}

/// Stretch the slices in proportion so that they fill `budget`.
pub fn stretch(schedule: &[Slice], budget: f64) -> Vec<Slice> {
    let total: f64 = schedule.iter().map(|s| s.seconds).sum();
    if total <= 0.0 {
        return schedule.to_vec();
    }
    schedule
        .iter()
        .map(|s| Slice {
            strategy: s.strategy,
            seconds: s.seconds * budget / total,
        })
        .collect()
}

/// Whole-number portfolio shares out of `total`, each at least one, by largest remainder.
pub fn shares(schedule: &[Slice], total: u32) -> Vec<u32> {
    let sum: f64 = schedule.iter().map(|s| s.seconds).sum();
    if schedule.is_empty() || sum <= 0.0 {
        return vec![1; schedule.len()];
    }
    let exact: Vec<f64> = schedule
        .iter()
        .map(|s| s.seconds / sum * total as f64)
        .collect();
    let mut result: Vec<u32> = exact.iter().map(|x| (x.floor() as u32).max(1)).collect();
    let mut assigned: u32 = result.iter().sum();
    let mut order: Vec<usize> = (0..exact.len()).collect();
    order.sort_by(|&a, &b| {
        let ra = exact[a] - exact[a].floor();
        let rb = exact[b] - exact[b].floor();
        rb.total_cmp(&ra).then(a.cmp(&b))
    });
    let mut index = 0;
    while assigned < total && !order.is_empty() {
        result[order[index % order.len()]] += 1;
        assigned += 1;
        index += 1;
    }
    result
}

/// Simulated outcome of a schedule on recorded times: per problem, the time until the proof (the full
/// length of every earlier slice plus the recorded time in the proving slice), or `None`.
pub fn simulate(matrix: &Matrix, schedule: &[Slice], margin: f64) -> Vec<Option<f64>> {
    matrix
        .times
        .iter()
        .map(|row| {
            let mut elapsed = 0.0;
            for slice in schedule {
                if let Some(t) = row[slice.strategy]
                    && proves(Some(t), slice.seconds, margin)
                {
                    return Some(elapsed + t);
                }
                elapsed += slice.seconds;
            }
            None
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn matrix(times: Vec<Vec<Option<f64>>>) -> Matrix {
        Matrix {
            problems: (0..times.len()).map(|i| format!("p{i}")).collect(),
            strategies: (0..times[0].len()).map(|i| format!("s{i}")).collect(),
            times,
        }
    }

    #[test]
    fn the_cheapest_slice_per_new_proof_comes_first() {
        let m = matrix(vec![
            vec![Some(0.1), None],
            vec![Some(0.1), None],
            vec![None, Some(5.0)],
        ]);
        let schedule = greedy(&m, 20.0, 1.0, 0.1);
        assert_eq!(schedule.len(), 2);
        assert_eq!(schedule[0].strategy, 0);
        assert!((schedule[0].seconds - 0.1).abs() < 1e-12);
        assert_eq!(schedule[1].strategy, 1);
        assert!((schedule[1].seconds - 5.0).abs() < 1e-12);
    }

    #[test]
    fn the_budget_is_never_exceeded_and_unreachable_proofs_are_left_out() {
        let m = matrix(vec![vec![Some(1.0)], vec![Some(30.0)]]);
        let schedule = greedy(&m, 10.0, 1.5, 0.5);
        assert_eq!(
            schedule,
            vec![Slice {
                strategy: 0,
                seconds: 1.5
            }]
        );
        let total: f64 = schedule.iter().map(|s| s.seconds).sum();
        assert!(total <= 10.0);
    }

    #[test]
    fn a_strategy_can_restart_with_a_longer_slice() {
        let m = matrix(vec![
            vec![Some(0.2)],
            vec![Some(0.2)],
            vec![Some(0.2)],
            vec![Some(8.0)],
        ]);
        let schedule = greedy(&m, 20.0, 1.0, 0.1);
        assert_eq!(schedule.len(), 2);
        assert!((schedule[0].seconds - 0.2).abs() < 1e-12);
        assert!((schedule[1].seconds - 8.0).abs() < 1e-12);
        let simulated = simulate(&m, &schedule, 1.0);
        assert_eq!(simulated[3], Some(0.2 + 8.0));
    }

    #[test]
    fn shares_sum_to_the_total_and_are_positive() {
        let schedule = [
            Slice {
                strategy: 0,
                seconds: 0.01,
            },
            Slice {
                strategy: 1,
                seconds: 10.0,
            },
            Slice {
                strategy: 2,
                seconds: 3.3,
            },
        ];
        let s = shares(&schedule, 200);
        assert_eq!(s.iter().sum::<u32>(), 200);
        assert!(s.iter().all(|x| *x >= 1));
    }

    #[test]
    fn stretching_keeps_proportions_and_fills_the_budget() {
        let schedule = [
            Slice {
                strategy: 0,
                seconds: 1.0,
            },
            Slice {
                strategy: 1,
                seconds: 3.0,
            },
        ];
        let stretched = stretch(&schedule, 8.0);
        assert!((stretched[0].seconds - 2.0).abs() < 1e-12);
        assert!((stretched[1].seconds - 6.0).abs() < 1e-12);
    }
}
