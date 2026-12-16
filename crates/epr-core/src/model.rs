// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Transport a Herbrand assignment to the existing finite-model certificate.
use crate::{Grounded, rup};
use fang_models::{
    problem::{self, Problem, Task},
    search::Model,
};
use fang_tptp_expanded_integration::Prepared;
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

pub fn render(
    original: &Problem,
    prepared: &Prepared,
    ground: &Grounded,
    assignment: &[bool],
    deadline: Instant,
) -> Result<String, rup::Refusal> {
    let constants = ground.constants.len();
    if constants == 0
        || constants > 64
        || constants != prepared.functions.len().max(1)
        || assignment.len() != ground.atoms.len()
        || ground
            .constants
            .iter()
            .enumerate()
            .any(|(index, &id)| index != id as usize)
    {
        return Err(rup::Refusal::Invalid);
    }
    if fang_models::cli_io::past(deadline) {
        return Err(rup::Refusal::Resource);
    }
    let crate::theory::Check::Coherent { classes } = crate::theory::inspect(
        &ground.atoms,
        assignment,
        constants,
        &mut crate::theory::Work {
            remaining: 10_000_000,
            deadline,
        },
    )?
    else {
        return Err(rup::Refusal::Invalid);
    };
    let size = classes.iter().max().copied().ok_or(rup::Refusal::Invalid)? as usize + 1;
    let functions: BTreeMap<_, _> = prepared
        .functions
        .iter()
        .enumerate()
        .map(|(index, symbol)| ((symbol.name.as_str(), symbol.arity), index))
        .collect();
    let predicates: BTreeMap<_, _> = prepared
        .predicates
        .iter()
        .enumerate()
        .map(|(index, symbol)| ((symbol.name.as_str(), symbol.arity), index))
        .collect();
    let mut model = Model {
        size: size as u32,
        functions: vec![],
        predicates: vec![],
        function_bounds: vec![],
        predicate_bounds: vec![],
    };
    for symbol in &original.functions {
        if symbol.arity != 0 {
            return Err(rup::Refusal::Invalid);
        }
        let id = *functions
            .get(&(symbol.name.as_str(), 0))
            .ok_or(rup::Refusal::Invalid)?;
        model.functions.push(vec![classes[id]]);
    }
    let mut map = BTreeMap::new();
    let mut total = 0usize;
    for (index, symbol) in original.predicates.iter().enumerate() {
        if symbol.arity > 256 {
            return Err(rup::Refusal::Resource);
        }
        let id = *predicates
            .get(&(symbol.name.as_str(), symbol.arity))
            .ok_or(rup::Refusal::Invalid)?;
        map.insert(id as u32, index);
        let mut cells = 1usize;
        for _ in 0..symbol.arity {
            cells = cells
                .checked_mul(size)
                .filter(|&n| n <= 1_000_000)
                .ok_or(rup::Refusal::Resource)?;
        }
        total = total
            .checked_add(cells)
            .filter(|&n| n <= 1_000_000)
            .ok_or(rup::Refusal::Resource)?;
        model.predicates.push(vec![false; cells]);
        if fang_models::cli_io::past(deadline) {
            return Err(rup::Refusal::Resource);
        }
    }
    let mut seen = BTreeSet::new();
    for (atom, &value) in ground.atoms.iter().zip(assignment) {
        let Some(&predicate) = map.get(&atom.predicate) else {
            continue;
        };
        if atom.arguments.len() != original.predicates[predicate].arity {
            return Err(rup::Refusal::Invalid);
        }
        let mut cell = 0usize;
        for &argument in &atom.arguments {
            if argument as usize >= constants {
                return Err(rup::Refusal::Invalid);
            }
            cell = cell
                .checked_mul(size)
                .and_then(|n| n.checked_add(classes[argument as usize] as usize))
                .ok_or(rup::Refusal::Resource)?;
        }
        if !seen.insert((predicate, cell)) && model.predicates[predicate][cell] != value {
            return Err(rup::Refusal::Invalid);
        }
        *model.predicates[predicate]
            .get_mut(cell)
            .ok_or(rup::Refusal::Invalid)? = value;
        if fang_models::cli_io::past(deadline) {
            return Err(rup::Refusal::Resource);
        }
    }
    let (formulas, _) =
        problem::task_formulas(original, Task::Inputs).map_err(|_| rup::Refusal::Invalid)?;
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
    use fang_tptp_coverage_candidate::Root;
    use std::time::Duration;
    #[test]
    fn original_formulas_reject_wrong_assignments_and_signature_ids() {
        let input = b"cnf(p,axiom,p(a)).\ncnf(n,axiom,~p(b)).\n";
        let limits = fang_tptp_expanded_integration::final_limits::final_limits();
        let prepared = fang_tptp_expanded_integration::prepare_named(input, &limits, 32).unwrap();
        let original = problem::load(vec![(Root::Base, "input.p".into(), input.to_vec())]).unwrap();
        let ground =
            crate::ground(&prepared.clauses, &[0, 0], &[1], &crate::Limits::default()).unwrap();
        let end = Instant::now() + Duration::from_secs(10);
        let text = render(&original, &prepared, &ground, &[true, false], end).unwrap();
        assert!(text.starts_with("fang-model 1\ndomain 2\n"));
        assert_eq!(
            render(&original, &prepared, &ground, &[false, false], end),
            Err(rup::Refusal::Invalid)
        );
        assert_eq!(
            render(&original, &prepared, &ground, &[true, true], end),
            Err(rup::Refusal::Invalid)
        );
        assert_eq!(
            render(
                &original,
                &prepared,
                &ground,
                &[true, false],
                Instant::now()
            ),
            Err(rup::Refusal::Resource)
        );
        let mut malformed = ground.clone();
        malformed.atoms[0].arguments[0] = 2;
        assert_eq!(
            render(&original, &prepared, &malformed, &[true, false], end),
            Err(rup::Refusal::Invalid)
        );
    }
}

#[cfg(test)]
mod integration_limits {
    use super::*;
    use fang_tptp_coverage_candidate::Root;
    use std::time::Duration;

    #[test]
    fn serializer_limit_becomes_a_resource_refusal() {
        let input = b"cnf(p,axiom,p(a)).";
        let limits = fang_tptp_expanded_integration::final_limits::final_limits();
        let mut prepared =
            fang_tptp_expanded_integration::prepare_named(input, &limits, 32).unwrap();
        let mut original =
            problem::load(vec![(Root::Base, "input.p".into(), input.to_vec())]).unwrap();
        let ground =
            crate::ground(&prepared.clauses, &[0], &[1], &crate::Limits::default()).unwrap();
        let end = Instant::now() + Duration::from_secs(10);
        assert!(render(&original, &prepared, &ground, &[true], end).is_ok());
        let oversized_name = "p".repeat(fang_models::certificate::MAXIMUM_BYTES / 2);
        original.predicates[0].name.clone_from(&oversized_name);
        prepared.predicates[0].name = oversized_name;
        assert_eq!(
            render(&original, &prepared, &ground, &[true], end),
            Err(rup::Refusal::Resource)
        );
    }
}
