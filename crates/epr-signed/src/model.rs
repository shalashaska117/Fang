// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Transport a Herbrand assignment to the existing finite-model certificate.
use epr::{Grounded, rup};
use fang_models::{
    problem::{self, Problem, Task},
    search::Model,
};
pub struct Tables<'a> {
    pub functions: &'a [fang::syntax::Symbol],
    pub predicates: &'a [fang::syntax::Symbol],
    pub function_count: usize,
}
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

pub fn render(
    original: &Problem,
    prepared: &Tables<'_>,
    ground: &Grounded,
    assignment: &[bool],
    task: Task,
    deadline: Instant,
) -> Result<String, rup::Refusal> {
    let constants = ground.constants.len();
    if constants == 0
        || constants > 64
        || constants != prepared.function_count.max(1)
        || assignment.len() != ground.atoms.len()
        || ground
            .constants
            .iter()
            .enumerate()
            .any(|(index, &id)| index != id as usize)
    {
        return Err(rup::Refusal::Invalid);
    }
    if Instant::now() >= deadline {
        return Err(rup::Refusal::Resource);
    }
    let epr::theory::Check::Coherent { classes } = epr::theory::inspect(
        &ground.atoms,
        assignment,
        constants,
        &mut epr::theory::Work {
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
        if Instant::now() >= deadline {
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
        if Instant::now() >= deadline {
            return Err(rup::Refusal::Resource);
        }
    }
    let (formulas, _) =
        problem::task_formulas(original, task).map_err(|_| rup::Refusal::Invalid)?;
    match fang_models::evaluate::check(&model, &formulas, &original.objects) {
        Ok(true) => {}
        Ok(false) => return Err(rup::Refusal::Resource),
        Err(_) => return Err(rup::Refusal::Invalid),
    }
    if Instant::now() >= deadline {
        return Err(rup::Refusal::Resource);
    }
    let (used_functions, used_predicates) = problem::used_symbols(original);
    let text =
        fang_models::certificate::render(original, &model, &used_functions, &used_predicates)
            .map_err(|_| rup::Refusal::Resource)?;
    if text.len() > 5_081_233 || Instant::now() >= deadline {
        return Err(rup::Refusal::Resource);
    }
    Ok(text)
}

#[cfg(test)]
mod integration_limits {
    use super::*;
    use fang_tptp_coverage_candidate::Root;
    use std::time::Duration;

    #[test]
    fn serializer_limit_becomes_a_resource_refusal() {
        let input = b"cnf(p,axiom,p(a)).";
        let mut original =
            problem::load(vec![(Root::Base, "input.p".into(), input.to_vec())]).unwrap();
        let functions = vec![fang::syntax::Symbol {
            name: "a".into(),
            arity: 0,
        }];
        let mut predicates = vec![fang::syntax::Symbol {
            name: "p".into(),
            arity: 1,
        }];
        let ground = Grounded {
            constants: vec![0],
            atoms: vec![epr::GroundAtom {
                predicate: 0,
                arguments: vec![0],
            }],
            clauses: vec![],
            instances: 0,
            tautologies: 0,
        };
        let end = Instant::now() + Duration::from_secs(10);
        let tables = Tables {
            functions: &functions,
            predicates: &predicates,
            function_count: 1,
        };
        assert!(render(&original, &tables, &ground, &[true], Task::Inputs, end).is_ok());
        let oversized_name = "p".repeat(fang_models::certificate::MAXIMUM_BYTES / 2);
        original.predicates[0].name.clone_from(&oversized_name);
        predicates[0].name = oversized_name;
        let tables = Tables {
            functions: &functions,
            predicates: &predicates,
            function_count: 1,
        };
        assert_eq!(
            render(&original, &tables, &ground, &[true], Task::Inputs, end),
            Err(rup::Refusal::Resource)
        );
    }
}
