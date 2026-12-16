// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.

/// Reconstruct equality factoring under a simultaneous substitution. Remove
/// the first positive equality, retain the second, and prepend the disequality
/// of their right sides. Residual order and multiplicity are unchanged.
pub fn equality_factoring(
    premise: &[Literal],
    first: usize,
    second: usize,
    substitution: &[(u32, Term)],
    functions: &[usize],
    predicates: &[usize],
    limits: &Limits,
) -> Result<Reconstructed, Error> {
    if premise.len() > limits.max_literals {
        return Err(Error::Literals);
    }
    if substitution.len() > limits.max_bindings {
        return Err(Error::Bindings);
    }
    let mut work = Statistics::default();
    validate_clause(premise, functions, predicates, limits, &mut work)?;
    validate_substitution(substitution, functions, limits, &mut work)?;
    if first >= premise.len() || second >= premise.len() {
        return Err(Error::PivotIndex);
    }
    if first == second {
        return Err(Error::SameOccurrence);
    }
    if !premise[first].positive || !premise[second].positive {
        return Err(Error::ExpectedPositiveEquality);
    }
    let (Atom::Equal(first_left, first_right), Atom::Equal(second_left, second_right)) =
        (&premise[first].atom, &premise[second].atom)
    else {
        return Err(Error::ExpectedPositiveEquality);
    };
    let first_left = apply_term(first_left, substitution, 1, limits, &mut work)?;
    let second_left = apply_term(second_left, substitution, 1, limits, &mut work)?;
    if !same_term(&first_left, &second_left, limits, &mut work)? {
        return Err(Error::NotEqualized);
    }
    let first_right = apply_term(first_right, substitution, 1, limits, &mut work)?;
    let second_right = apply_term(second_right, substitution, 1, limits, &mut work)?;
    let mut clause = vec![Literal {
        positive: false,
        atom: Atom::Equal(first_right, second_right),
    }];
    clause.extend(apply_residual(premise, first, substitution, limits, &mut work)?);
    Ok(Reconstructed { clause, statistics: work })
}
