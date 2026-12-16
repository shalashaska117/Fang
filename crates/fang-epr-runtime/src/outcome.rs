// The wrapper's refusals that report a limit instead of a rejection. Each is one line on standard
// error, `refused: ` followed by one of the forms below, and the launcher maps it by this module:
// a time limit to Timeout, a resource limit to ResourceOut. Every other refusal, including every
// rejection by Lean, leanchecker or the verifier, stays an error. A limit refusal never yields an
// acceptance; acceptance comes only from the verifier's claim.

/// `Lifetime::check` when the command deadline is reached.
pub const WALL: &str = "global wall-time budget exhausted";
/// `Lifetime::check` when an event counter of the command cgroup is nonzero.
pub const BUDGET: &str = "global resource budget exhausted: ";
/// A stage stopped by its own wall-clock limit.
pub const TIME: &str = "time limit: ";
/// A stage or the wrapper stopped by a size, depth or step limit.
pub const RESOURCE: &str = "resource limit: ";
/// The command scope stops its processes this many seconds before the command deadline, with
/// SIGTERM and one second later SIGKILL; `Lifetime::check` refuses from the same moment. Which of
/// the two ends the wrapper is a race, so a caller that sees the wrapper killed by either signal
/// this close to the deadline it gave has seen the wall-time budget end.
pub const STOP_RESERVE_SECONDS: u64 = 3;

/// The wall-time budget ended a wrapper that was killed by SIGTERM or SIGKILL, printed nothing and
/// ran for at least the budget it was given less the stop reserve. `signal` is the signal number.
pub fn deadline_stop(signal: i32, stdout_empty: bool, elapsed: f64, wall_seconds: u64) -> bool {
    (signal == 15 || signal == 9)
        && stdout_empty
        && elapsed.is_finite()
        && elapsed >= wall_seconds.saturating_sub(STOP_RESERVE_SECONDS) as f64
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    Time,
    Resource,
}

/// The limit a wrapper refusal reports, from the text after `refused: `; `None` for every other
/// refusal.
pub fn limit(reason: &str) -> Option<Limit> {
    let rest = |prefix: &str| reason.strip_prefix(prefix).is_some_and(|r| !r.is_empty());
    if reason == WALL || rest(TIME) {
        Some(Limit::Time)
    } else if rest(BUDGET) || rest(RESOURCE) {
        Some(Limit::Resource)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_the_limit_forms_are_limits() {
        assert_eq!(limit(WALL), Some(Limit::Time));
        assert_eq!(
            limit("time limit: lean stage reached its 240.0 s limit"),
            Some(Limit::Time)
        );
        assert_eq!(
            limit("global resource budget exhausted: memory.events/oom=1"),
            Some(Limit::Resource)
        );
        assert_eq!(
            limit("resource limit: lean stopped at the maximum recursion depth"),
            Some(Limit::Resource)
        );
        for other in [
            "",
            "time limit: ",
            "resource limit: ",
            "global resource budget exhausted: ",
            "global wall-time budget exhausted ",
            "lean: stage failed before a successful exit was recorded",
            "Lean rejected the module (exit 1): type mismatch",
            "verifier: refused: the kernel rejected the claim: type mismatch",
            "line 22: .tptp is outside the generated forms",
            " resource limit: x",
        ] {
            assert_eq!(limit(other), None, "{other}");
        }
    }

    #[test]
    fn only_a_late_kill_without_output_is_the_deadline() {
        assert!(deadline_stop(15, true, 597.0, 600));
        assert!(deadline_stop(9, true, 598.5, 600));
        assert!(!deadline_stop(15, true, 596.9, 600));
        assert!(!deadline_stop(15, false, 599.0, 600));
        assert!(!deadline_stop(6, true, 599.0, 600));
        assert!(!deadline_stop(15, true, f64::NAN, 600));
    }
}
