// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Variable-free inputs with function symbols of positive arity, through the lazy Ackermann
//! reduction of `epr::ackermann`. A refutation becomes an EPR certificate over the original
//! clauses; an assignment becomes a finite model of the original signature, which the model
//! checker evaluates on the original files.
use epr::{ackermann, cdcl, proof, rup};
use fang::syntax::Symbol;
use fang_models::{
    problem::{self, Problem, Task},
    search::Model,
};
use fang_tptp_signed_roles::Prepared;
use std::collections::BTreeMap;
use std::time::Instant;

/// Lemmas the search may add, and lemmas taken from one candidate assignment.
const LEMMAS: usize = 20_000;
const PER_ROUND: usize = 64;
/// Cells of all function and predicate tables of a transported model.
const CELLS: usize = 1_000_000;

fn reduce(prepared: &Prepared, deadline: Option<Instant>) -> Result<ackermann::Reduction, String> {
    ackermann::reduce(
        &prepared.clauses,
        &prepared.function_arities,
        &prepared.predicate_arities,
        &ackermann::Limits {
            deadline,
            ..Default::default()
        },
    )
    .map_err(|refusal| match refusal {
        epr::Refusal::Unsupported(reason) => reason.to_string(),
        epr::Refusal::Resource(reason) => format!("ground terms: {reason}"),
        epr::Refusal::Invalid(reason) => format!("ground terms: invalid {reason}"),
    })
}

/// The criterion for these inputs: every clause is variable-free and the reduction stays within
/// its bounds. A clause with a variable keeps the refusal "positive-arity function".
pub fn classify(prepared: &Prepared) -> Result<(), String> {
    reduce(prepared, None).map(|_| ())
}

pub fn produce(
    prepared: &Prepared,
    signature: impl FnOnce() -> Result<(Problem, Vec<Symbol>, Vec<Symbol>), String>,
    task: Task,
    deadline: Instant,
) -> Result<String, String> {
    let reduction = reduce(prepared, Some(deadline))?;
    // Search and proof-construction bounds only; the certificate stays within the checker's
    // byte cap and witness count, which `ackermann::expand` enforces.
    let limits = cdcl::Limits {
        proof: rup::Limits {
            atoms: reduction.atoms.len(),
            nodes: 1_000_000,
            literals: 20_000_000,
            operations: 400_000_000,
            deadline: Some(deadline),
        },
        trace_units: 20_000_000,
        sat_literals: 10_000_000,
        conflicts: 1_000_000,
        deadline,
    };
    match ackermann::solve(&reduction, &limits, LEMMAS, PER_ROUND)
        .map_err(|error| refusal("sat", error, deadline))?
    {
        epr::theory::Candidate::Refutation { proof, lemmas } => ackermann::expand(
            &prepared.clauses,
            &reduction,
            &proof,
            &lemmas,
            proof::Limits {
                nodes: 1_000_000,
                operations: 400_000_000,
                deadline: Some(deadline),
                ..Default::default()
            },
        )
        .map_err(|error| refusal("proof", error, deadline)),
        epr::theory::Candidate::Assignment { values, classes } => {
            let (original, functions, predicates) = signature()?;
            render(
                &original,
                &functions,
                &predicates,
                prepared,
                &reduction,
                &values,
                &classes,
                task,
                deadline,
            )
            .map_err(|error| refusal("model", error, deadline))
        }
    }
}

/// The refusal line of a stage: `deadline` when a resource refusal comes at or after the
/// deadline, so that a run record tells it from a stop at a search or size bound.
fn refusal(stage: &str, error: rup::Refusal, deadline: Instant) -> String {
    if error == rup::Refusal::Resource && fang_models::cli_io::past(deadline) {
        format!("{stage}: deadline")
    } else {
        format!("{stage}: {error:?}")
    }
}

/// The finite model whose elements are the term classes: a function symbol maps the classes of
/// a term's arguments to the term's class, and element 0 elsewhere; a predicate holds on the
/// classes of a true atom's arguments.
#[allow(clippy::too_many_arguments)]
fn render(
    original: &Problem,
    functions: &[Symbol],
    predicates: &[Symbol],
    prepared: &Prepared,
    reduction: &ackermann::Reduction,
    values: &[bool],
    classes: &[u32],
    task: Task,
    deadline: Instant,
) -> Result<String, rup::Refusal> {
    // The preparation parses the flat text with the parser `functions` comes from, keeps that
    // table's order as function IDs, and the Skolemizer numbers its symbols after them. So IDs
    // below `functions.len()` are the flat symbols, which are exactly the original problem's
    // (`model_functions`), and the others are Skolem symbols. Those get no table: the original
    // statements do not mention them, and the classes of the witnesses they name are elements.
    if values.len() != reduction.atoms.len()
        || classes.len() != reduction.terms.len()
        || functions.len() > prepared.function_arities.len()
        || original.functions.len() != functions.len()
        || functions
            .iter()
            .zip(&prepared.function_arities)
            .any(|(symbol, &arity)| symbol.arity != arity)
    {
        return Err(rup::Refusal::Invalid);
    }
    let size = classes.iter().max().copied().ok_or(rup::Refusal::Invalid)? as usize + 1;
    let cells = ackermann::function_cells(reduction, classes)?;
    let function_ids: BTreeMap<_, _> = functions
        .iter()
        .enumerate()
        .map(|(index, symbol)| ((symbol.name.as_str(), symbol.arity), index as u32))
        .collect();
    let predicate_ids: BTreeMap<_, _> = predicates
        .iter()
        .enumerate()
        .map(|(index, symbol)| ((symbol.name.as_str(), symbol.arity), index as u32))
        .collect();
    let mut model = Model {
        size: size as u32,
        functions: vec![],
        predicates: vec![],
        function_bounds: vec![],
        predicate_bounds: vec![],
    };
    let table = |arity: usize, total: &mut usize| -> Result<usize, rup::Refusal> {
        let mut count = 1usize;
        for _ in 0..arity {
            count = count
                .checked_mul(size)
                .filter(|&n| n <= CELLS)
                .ok_or(rup::Refusal::Resource)?;
        }
        *total = total
            .checked_add(count)
            .filter(|&n| n <= CELLS)
            .ok_or(rup::Refusal::Resource)?;
        Ok(count)
    };
    let cell = |arguments: &[u32]| -> usize {
        arguments
            .iter()
            .fold(0usize, |index, &class| index * size + class as usize)
    };
    let mut total = 0usize;
    for symbol in &original.functions {
        let id = *function_ids
            .get(&(symbol.name.as_str(), symbol.arity))
            .ok_or(rup::Refusal::Invalid)?;
        let mut values = vec![0u32; table(symbol.arity, &mut total)?];
        for (arguments, &value) in cells.get(&id).into_iter().flatten() {
            if arguments.len() != symbol.arity {
                return Err(rup::Refusal::Invalid);
            }
            values[cell(arguments)] = value;
        }
        model.functions.push(values);
        if fang_models::cli_io::past(deadline) {
            return Err(rup::Refusal::Resource);
        }
    }
    let mut map = BTreeMap::new();
    for (index, symbol) in original.predicates.iter().enumerate() {
        let id = *predicate_ids
            .get(&(symbol.name.as_str(), symbol.arity))
            .ok_or(rup::Refusal::Invalid)?;
        map.insert(id, index);
        model
            .predicates
            .push(vec![false; table(symbol.arity, &mut total)?]);
    }
    let mut seen = BTreeMap::new();
    for (atom, &value) in reduction.atoms.iter().zip(values) {
        let Some(&predicate) = map.get(&atom.predicate) else {
            continue;
        };
        let mut arguments = vec![];
        for &argument in &atom.arguments {
            arguments.push(
                *classes
                    .get(argument as usize)
                    .ok_or(rup::Refusal::Invalid)?,
            );
        }
        if arguments.len() != original.predicates[predicate].arity {
            return Err(rup::Refusal::Invalid);
        }
        let at = cell(&arguments);
        if *seen.entry((predicate, at)).or_insert(value) != value {
            return Err(rup::Refusal::Invalid);
        }
        model.predicates[predicate][at] = value;
    }
    if fang_models::cli_io::past(deadline) {
        return Err(rup::Refusal::Resource);
    }
    let (formulas, _) =
        problem::task_formulas(original, task).map_err(|_| rup::Refusal::Invalid)?;
    match fang_models::evaluate::check(&model, &formulas, &original.objects) {
        Ok(true) => {}
        Ok(false) => return Err(rup::Refusal::Resource),
        Err(_) => return Err(rup::Refusal::Invalid),
    }
    if fang_models::cli_io::past(deadline) {
        return Err(rup::Refusal::Resource);
    }
    let (used_functions, used_predicates) = problem::used_symbols(original);
    let text =
        fang_models::certificate::render(original, &model, &used_functions, &used_predicates)
            .map_err(|_| rup::Refusal::Resource)?;
    if text.len() > 5_081_233 || fang_models::cli_io::past(deadline) {
        return Err(rup::Refusal::Resource);
    }
    Ok(text)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    #[test]
    fn deadline_stops_and_bound_stops_print_different_lines() {
        let past = Instant::now();
        let future = Instant::now() + Duration::from_secs(60);
        assert_eq!(
            refusal("sat", rup::Refusal::Resource, past),
            "sat: deadline"
        );
        assert_eq!(
            refusal("sat", rup::Refusal::Resource, future),
            "sat: Resource"
        );
        assert_eq!(
            refusal("proof", rup::Refusal::Invalid, past),
            "proof: Invalid"
        );
    }
}
