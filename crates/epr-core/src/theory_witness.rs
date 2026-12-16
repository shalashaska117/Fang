// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Translate forest explanations into the chain witnesses checked by EprTheory.lean.
use crate::{
    GroundClause, Grounded, proof, rup,
    theory::{Conclusion, Lemma, Work},
};
use fang::syntax::Term;
use fang_equality_inference_core::{Atom, Clause, Literal};
use std::collections::VecDeque;
use std::fmt::Write;
use std::time::{Duration, Instant};

#[derive(Clone, Debug)]
struct Link {
    reverse: bool,
    next: u32,
}
#[derive(Clone, Debug)]
struct Chain {
    start: u32,
    links: Vec<Link>,
}
#[derive(Clone, Debug)]
enum Witness {
    Equality(Chain),
    Predicate(u32, Vec<Chain>),
}
type Graph = Vec<Vec<(u32, bool)>>;

fn chain(graph: &Graph, start: u32, end: u32, work: &mut Work) -> Result<Chain, rup::Refusal> {
    if start as usize >= graph.len() || end as usize >= graph.len() {
        return Err(rup::Refusal::Invalid);
    }
    let mut previous = vec![None; graph.len()];
    let mut queue = VecDeque::from([start]);
    previous[start as usize] = Some((start, false));
    while let Some(at) = queue.pop_front() {
        work.tick()?;
        if at == end {
            break;
        }
        for &(next, reverse) in &graph[at as usize] {
            work.tick()?;
            if previous[next as usize].is_none() {
                previous[next as usize] = Some((at, reverse));
                queue.push_back(next);
            }
        }
    }
    let mut at = end;
    let mut links = vec![];
    while at != start {
        work.tick()?;
        let (prior, reverse) = previous[at as usize].ok_or(rup::Refusal::Invalid)?;
        links.push(Link { reverse, next: at });
        at = prior;
    }
    links.reverse();
    Ok(Chain { start, links })
}
fn witness(ground: &Grounded, lemma: &Lemma, work: &mut Work) -> Result<Witness, rup::Refusal> {
    if ground.constants.is_empty() || ground.constants.len() > 64 {
        return Err(rup::Refusal::Resource);
    }
    let mut graph = vec![vec![]; ground.constants.len()];
    for &id in &lemma.edges {
        work.tick()?;
        let atom = ground.atoms.get(id as usize).ok_or(rup::Refusal::Invalid)?;
        let &[a, b] = atom.arguments.as_slice() else {
            return Err(rup::Refusal::Invalid);
        };
        if atom.predicate != u32::MAX || a as usize >= graph.len() || b as usize >= graph.len() {
            return Err(rup::Refusal::Invalid);
        }
        graph[a as usize].push((b, false));
        graph[b as usize].push((a, true));
    }
    match lemma.conclusion {
        Conclusion::Equality(id) => {
            let atom = ground.atoms.get(id as usize).ok_or(rup::Refusal::Invalid)?;
            let &[a, b] = atom.arguments.as_slice() else {
                return Err(rup::Refusal::Invalid);
            };
            if atom.predicate != u32::MAX {
                return Err(rup::Refusal::Invalid);
            }
            Ok(Witness::Equality(chain(&graph, a, b, work)?))
        }
        Conclusion::Predicate {
            antecedent,
            consequent,
        } => {
            let a = ground
                .atoms
                .get(antecedent as usize)
                .ok_or(rup::Refusal::Invalid)?;
            let b = ground
                .atoms
                .get(consequent as usize)
                .ok_or(rup::Refusal::Invalid)?;
            if a.predicate == u32::MAX
                || a.predicate != b.predicate
                || a.arguments.len() != b.arguments.len()
            {
                return Err(rup::Refusal::Invalid);
            }
            if a.arguments.len() > 256 {
                return Err(rup::Refusal::Resource);
            }
            let mut chains = vec![];
            for (&start, &end) in a.arguments.iter().zip(&b.arguments) {
                chains.push(chain(&graph, start, end, work)?);
            }
            Ok(Witness::Predicate(a.predicate, chains))
        }
    }
}
fn term(id: u32, abstract_element: bool) -> Term {
    if abstract_element {
        Term::Var(0)
    } else {
        Term::Fun(id, vec![])
    }
}
fn premises(chain: &Chain, abstract_element: bool, out: &mut Clause) {
    let mut at = chain.start;
    for link in &chain.links {
        let (a, b) = if link.reverse {
            (link.next, at)
        } else {
            (at, link.next)
        };
        out.push(Literal {
            positive: false,
            atom: Atom::Equal(term(a, abstract_element), term(b, abstract_element)),
        });
        at = link.next;
    }
}
fn endpoint(chain: &Chain) -> u32 {
    chain.links.last().map_or(chain.start, |link| link.next)
}
fn clause(witness: &Witness, abstract_element: bool) -> Clause {
    let mut result = vec![];
    match witness {
        Witness::Equality(chain) => {
            premises(chain, abstract_element, &mut result);
            result.push(Literal {
                positive: true,
                atom: Atom::Equal(
                    term(chain.start, abstract_element),
                    term(endpoint(chain), abstract_element),
                ),
            });
        }
        Witness::Predicate(symbol, chains) => {
            for chain in chains {
                premises(chain, abstract_element, &mut result);
            }
            result.push(Literal {
                positive: false,
                atom: Atom::Predicate(
                    *symbol,
                    chains
                        .iter()
                        .map(|chain| term(chain.start, abstract_element))
                        .collect(),
                ),
            });
            result.push(Literal {
                positive: true,
                atom: Atom::Predicate(
                    *symbol,
                    chains
                        .iter()
                        .map(|chain| term(endpoint(chain), abstract_element))
                        .collect(),
                ),
            });
        }
    }
    result
}
fn term_text(id: u32, abstract_element: bool, text: &mut String) {
    if abstract_element {
        text.push_str("(v 0)");
    } else {
        let _ = write!(text, "(f {id})");
    }
}
fn chain_text(chain: &Chain, abstract_element: bool, text: &mut String) {
    text.push_str("(chain ");
    term_text(chain.start, abstract_element, text);
    for link in &chain.links {
        let _ = write!(
            text,
            " ({} ",
            if link.reverse { "reverse" } else { "forward" }
        );
        term_text(link.next, abstract_element, text);
        text.push(')');
    }
    text.push(')');
}
fn witness_text(witness: &Witness, abstract_element: bool, text: &mut String) {
    match witness {
        Witness::Equality(chain) => {
            text.push_str(" (equality ");
            chain_text(chain, abstract_element, text);
            text.push(')');
        }
        Witness::Predicate(symbol, chains) => {
            let _ = write!(text, " (predicate {symbol}");
            for chain in chains {
                text.push(' ');
                chain_text(chain, abstract_element, text);
            }
            text.push(')');
        }
    }
}

pub fn expand(
    original: &[Clause],
    functions: &[usize],
    predicates: &[usize],
    ground: &Grounded,
    refutation: &rup::Refutation,
    lemmas: &[Lemma],
    limits: proof::Limits,
) -> Result<String, rup::Refusal> {
    if lemmas.is_empty() {
        return proof::expand(original, functions, predicates, ground, refutation, limits);
    }
    if lemmas.len() > 1024 || original.len().saturating_add(lemmas.len()) > limits.nodes {
        return Err(rup::Refusal::Resource);
    }
    let mut work = Work {
        remaining: limits.operations,
        deadline: limits
            .deadline
            .unwrap_or_else(|| Instant::now() + Duration::from_secs(30)),
    };
    work.tick()?;
    let mut augmented = original.to_vec();
    let mut instances = ground.clone();
    let mut header = String::from("(fang-epr-proof 1\n  (theory");
    for lemma in lemmas {
        let witness = witness(ground, lemma, &mut work)?;
        let clause = clause(&witness, functions.is_empty());
        if clause.len() > 256 {
            return Err(rup::Refusal::Resource);
        }
        witness_text(&witness, functions.is_empty(), &mut header);
        if header.len() > limits.bytes {
            return Err(rup::Refusal::Resource);
        }
        instances.clauses.push(GroundClause {
            input: augmented.len(),
            assignment: vec![],
            literals: lemma.literals(),
        });
        augmented.push(clause);
    }
    header.push_str(")\n");
    let regular = proof::expand(
        &augmented,
        functions,
        predicates,
        &instances,
        refutation,
        proof::Limits {
            operations: work.remaining,
            ..limits
        },
    )?;
    let body = regular
        .strip_prefix(
            "(fang-proof 8\n  (preprocessing expanded-fof-equality-skolem-distributive-v1)\n",
        )
        .ok_or(rup::Refusal::Invalid)?;
    if body.len() > limits.bytes.saturating_sub(header.len()) {
        return Err(rup::Refusal::Resource);
    }
    header.push_str(body);
    work.tick()?;
    Ok(header)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{cdcl, theory};
    fn eq(positive: bool, a: u32, b: u32) -> Literal {
        Literal {
            positive,
            atom: Atom::Equal(Term::Fun(a, vec![]), Term::Fun(b, vec![])),
        }
    }
    #[test]
    fn equality_theory_transport_keeps_original_inputs_and_chain_directions() {
        let original = vec![
            vec![eq(true, 1, 0)],
            vec![eq(true, 1, 2)],
            vec![eq(false, 0, 2)],
        ];
        let ground = crate::ground(&original, &[0, 0, 0], &[], &crate::Limits::default()).unwrap();
        let input: Vec<_> = ground
            .clauses
            .iter()
            .map(|clause| clause.literals.clone())
            .collect();
        let caps = cdcl::Limits {
            proof: rup::Limits {
                atoms: ground.atoms.len(),
                nodes: 1000,
                literals: 10000,
                operations: 100000,
                deadline: None,
            },
            trace_units: 1000,
            sat_literals: 10000,
            conflicts: 1000,
            deadline: Instant::now() + Duration::from_secs(10),
        };
        let theory::Candidate::Refutation { proof, lemmas } =
            theory::solve(&input, &ground.atoms, 3, &caps, 16).unwrap()
        else {
            panic!("expected refutation")
        };
        let text = expand(
            &original,
            &[0, 0, 0],
            &[],
            &ground,
            &proof,
            &lemmas,
            proof::Limits::default(),
        )
        .unwrap();
        assert!(text.starts_with("(fang-epr-proof 1"));
        assert!(text.contains("(reverse (f 1))"));
        assert!(text.contains("(forward (f 2))"));
        assert_eq!(text.matches("(input ").count(), 4);
        let mut corrupt = lemmas.clone();
        corrupt[0].edges.clear();
        assert_eq!(
            expand(
                &original,
                &[0, 0, 0],
                &[],
                &ground,
                &proof,
                &corrupt,
                proof::Limits::default()
            ),
            Err(rup::Refusal::Invalid)
        );
    }
}
