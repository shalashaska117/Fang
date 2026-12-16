// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Expand ground propositional proofs using only original inputs, factoring and resolution.
use crate::{GroundAtom, Grounded, rup};
use fang::syntax::Term;
use fang_equality_inference_core::{self as core, Atom, Clause, Substitution, checked};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::time::Instant;

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub nodes: usize,
    pub bytes: usize,
    pub operations: usize,
    pub deadline: Option<Instant>,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            nodes: 100_000,
            bytes: 5_081_233,
            operations: 10_000_000,
            deadline: None,
        }
    }
}
#[derive(Clone, Debug)]
struct Reference {
    node: usize,
    // Raw original clause until the first inference applies its assignment.
    clause: Clause,
    assignment: Substitution,
    literals: Vec<u32>,
}
struct Writer<'a> {
    functions: &'a [usize],
    predicates: &'a [usize],
    atoms: BTreeMap<GroundAtom, u32>,
    text: String,
    nodes: usize,
    work: usize,
    limits: Limits,
}
impl Writer<'_> {
    fn charge(&mut self, count: usize) -> Result<(), rup::Refusal> {
        if count > self.limits.operations.saturating_sub(self.work)
            || self.limits.deadline.is_some_and(fang_models::cli_io::past)
        {
            return Err(rup::Refusal::Resource);
        }
        self.work += count;
        Ok(())
    }
    fn emit(&mut self, text: &str) -> Result<usize, rup::Refusal> {
        self.charge(text.len())?;
        if self.nodes >= self.limits.nodes
            || text.len() > self.limits.bytes.saturating_sub(self.text.len())
        {
            return Err(rup::Refusal::Resource);
        }
        let node = self.nodes;
        self.nodes += 1;
        self.text.push_str(text);
        Ok(node)
    }
    fn instance(&mut self, clause: &Clause, sigma: &Substitution) -> Result<Clause, rup::Refusal> {
        let result = checked::instantiate(
            clause,
            sigma,
            self.functions,
            self.predicates,
            &core::Limits::default(),
        )
        .map_err(|error| match error {
            core::Error::Depth
            | core::Error::Literals
            | core::Error::Bindings
            | core::Error::OutputNodes
            | core::Error::Operations => rup::Refusal::Resource,
            _ => rup::Refusal::Invalid,
        })?;
        self.charge(result.statistics.operations + result.statistics.output_nodes)?;
        Ok(result.clause)
    }
    fn encode(&mut self, clause: &Clause) -> Result<Vec<u32>, rup::Refusal> {
        let mut result = vec![];
        for literal in clause {
            self.charge(1)?;
            let (predicate, args): (u32, Vec<&Term>) = match &literal.atom {
                Atom::Predicate(predicate, args) => (*predicate, args.iter().collect()),
                Atom::Equal(left, right) => (u32::MAX, vec![left, right]),
            };
            let mut arguments = vec![];
            for term in args {
                self.charge(1)?;
                match term {
                    Term::Var(0) if self.functions.is_empty() => arguments.push(0),
                    Term::Fun(id, children) if children.is_empty() => arguments.push(*id),
                    _ => return Err(rup::Refusal::Invalid),
                }
            }
            let id = self
                .atoms
                .get(&GroundAtom {
                    predicate,
                    arguments,
                })
                .ok_or(rup::Refusal::Invalid)?;
            result.push(2 * id + u32::from(!literal.positive));
        }
        Ok(result)
    }
    fn factor(&mut self, mut reference: Reference) -> Result<Reference, rup::Refusal> {
        loop {
            let mut seen = BTreeMap::new();
            let mut duplicate = None;
            for (second, &literal) in reference.literals.iter().enumerate() {
                self.charge(1)?;
                if let Some(first) = seen.insert(literal, second) {
                    duplicate = Some((first, second));
                    break;
                }
            }
            let Some((first, second)) = duplicate else {
                return Ok(reference);
            };
            let mut clause = self.instance(&reference.clause, &reference.assignment)?;
            if clause[first] != clause[second] {
                return Err(rup::Refusal::Invalid);
            }
            clause.remove(second);
            let mut text = format!(
                "  (factor {} {} {first} {second} ",
                self.nodes, reference.node
            );
            substitution_text(&reference.assignment, &mut text);
            text.push(' ');
            clause_text(&clause, &mut text);
            text.push_str(")\n");
            let node = self.emit(&text)?;
            reference.literals.remove(second);
            reference = Reference {
                node,
                clause,
                assignment: vec![],
                literals: reference.literals,
            };
        }
    }
    fn resolve(
        &mut self,
        left: &Reference,
        right: &Reference,
        variable: u32,
    ) -> Result<Reference, rup::Refusal> {
        self.charge(left.clause.len() + right.clause.len())?;
        let i = left
            .literals
            .iter()
            .position(|literal| literal >> 1 == variable)
            .ok_or(rup::Refusal::Invalid)?;
        let j = right
            .literals
            .iter()
            .position(|literal| literal >> 1 == variable)
            .ok_or(rup::Refusal::Invalid)?;
        if left.literals[i] ^ 1 != right.literals[j] {
            return Err(rup::Refusal::Invalid);
        }
        let mut sigma = vec![];
        for (side, parent) in [(0, left), (1, right)] {
            if self.functions.is_empty() {
                // Every occurrence of the abstract element is the same arbitrary
                // variable. Rename both premises, then map their variables back.
                for literal in &parent.clause {
                    let args: Vec<&Term> = match &literal.atom {
                        Atom::Predicate(_, args) => args.iter().collect(),
                        Atom::Equal(left, right) => vec![left, right],
                    };
                    for term in args {
                        let Term::Var(variable) = term else {
                            return Err(rup::Refusal::Invalid);
                        };
                        sigma.push((renumber(*variable, side)?, Term::Var(0)));
                    }
                }
            } else {
                for (variable, image) in &parent.assignment {
                    sigma.push((renumber(*variable, side)?, image.clone()));
                }
            }
        }
        sigma.sort_by_key(|(key, _)| *key);
        sigma.dedup();
        let mut a = self.instance(&rename(&left.clause, 0)?, &sigma)?;
        let mut b = self.instance(&rename(&right.clause, 1)?, &sigma)?;
        if a[i].positive == b[j].positive || a[i].atom != b[j].atom {
            return Err(rup::Refusal::Invalid);
        }
        a.remove(i);
        b.remove(j);
        a.extend(b);
        if a.len() > 256 {
            return Err(rup::Refusal::Resource);
        }
        let literals = self.encode(&a)?;
        let mut text = format!(
            "  (resolve {} {} {i} {} {j} ",
            self.nodes, left.node, right.node
        );
        substitution_text(&sigma, &mut text);
        text.push(' ');
        clause_text(&a, &mut text);
        text.push_str(")\n");
        let node = self.emit(&text)?;
        self.factor(Reference {
            node,
            clause: a,
            assignment: vec![],
            literals,
        })
    }
}
fn renumber(variable: u32, side: u32) -> Result<u32, rup::Refusal> {
    variable
        .checked_mul(2)
        .and_then(|n| n.checked_add(side))
        .ok_or(rup::Refusal::Resource)
}
fn rename(clause: &Clause, side: u32) -> Result<Clause, rup::Refusal> {
    let term = |term: &Term| match term {
        Term::Var(variable) => Ok(Term::Var(renumber(*variable, side)?)),
        Term::Fun(id, children) if children.is_empty() => Ok(Term::Fun(*id, vec![])),
        _ => Err(rup::Refusal::Invalid),
    };
    clause
        .iter()
        .map(|literal| {
            Ok(core::Literal {
                positive: literal.positive,
                atom: match &literal.atom {
                    Atom::Predicate(predicate, args) => Atom::Predicate(
                        *predicate,
                        args.iter().map(term).collect::<Result<_, _>>()?,
                    ),
                    Atom::Equal(left, right) => Atom::Equal(term(left)?, term(right)?),
                },
            })
        })
        .collect()
}
fn term_text(term: &Term, text: &mut String) {
    match term {
        Term::Var(id) => {
            let _ = write!(text, "(v {id})");
        }
        Term::Fun(id, args) => {
            let _ = write!(text, "(f {id}");
            for arg in args {
                text.push(' ');
                term_text(arg, text);
            }
            text.push(')');
        }
    }
}
fn substitution_text(sigma: &Substitution, text: &mut String) {
    text.push_str("(subst");
    for (variable, image) in sigma {
        let _ = write!(text, " ({variable} ");
        term_text(image, text);
        text.push(')');
    }
    text.push(')');
}
fn clause_text(clause: &Clause, text: &mut String) {
    text.push_str("(clause");
    for literal in clause {
        let _ = write!(text, " ({} ", if literal.positive { "pos" } else { "neg" });
        match &literal.atom {
            Atom::Predicate(id, args) => {
                let _ = write!(text, "(pred {id}");
                for arg in args {
                    text.push(' ');
                    term_text(arg, text);
                }
            }
            Atom::Equal(left, right) => {
                text.push_str("(eq ");
                term_text(left, text);
                text.push(' ');
                term_text(right, text);
            }
        }
        text.push_str("))");
    }
    text.push(')');
}

pub fn expand(
    original: &[Clause],
    functions: &[usize],
    predicates: &[usize],
    ground: &Grounded,
    proof: &rup::Refutation,
    limits: Limits,
) -> Result<String, rup::Refusal> {
    if proof.nodes.len() > limits.nodes
        || ground.atoms.len() > 100_000
        || functions.len() > 64
        || predicates.iter().any(|&arity| arity > 256)
    {
        return Err(rup::Refusal::Resource);
    }
    if functions.iter().any(|&arity| arity != 0) {
        return Err(rup::Refusal::Invalid);
    }
    let mut writer = Writer {
        functions,
        predicates,
        atoms: BTreeMap::new(),
        text: String::from(
            "(fang-proof 8\n  (preprocessing expanded-fof-equality-skolem-distributive-v1)\n",
        ),
        nodes: 0,
        work: 0,
        limits,
    };
    writer.charge(1)?;
    for (id, atom) in ground.atoms.iter().enumerate() {
        writer.charge(atom.arguments.len() + 1)?;
        if writer.atoms.insert(atom.clone(), id as u32).is_some() {
            return Err(rup::Refusal::Invalid);
        }
    }
    let mut keep = vec![false; proof.nodes.len()];
    let mut pending = vec![proof.root];
    while let Some(id) = pending.pop() {
        writer.charge(1)?;
        let node = proof.nodes.get(id).ok_or(rup::Refusal::Invalid)?;
        if keep[id] {
            continue;
        }
        keep[id] = true;
        if let rup::Rule::Resolve { left, right, .. } = node.rule {
            if left >= id || right >= id {
                return Err(rup::Refusal::Invalid);
            }
            pending.extend([left, right]);
        }
    }
    let mut references: Vec<Option<Reference>> = vec![None; proof.nodes.len()];
    let mut inputs = BTreeMap::new();
    for (id, node) in proof.nodes.iter().enumerate() {
        if !keep[id] {
            continue;
        }
        writer.charge(node.clause.len() + 1)?;
        let reference = match node.rule {
            rup::Rule::Input(index) => {
                let source = ground.clauses.get(index).ok_or(rup::Refusal::Invalid)?;
                let clause = original.get(source.input).ok_or(rup::Refusal::Invalid)?;
                // Validate before cloning or rendering; no unchecked ground axiom is emitted.
                if functions.is_empty()
                    && source.assignment.iter().any(|&(_, constant)| constant != 0)
                {
                    return Err(rup::Refusal::Invalid);
                }
                let sigma = source
                    .assignment
                    .iter()
                    .map(|&(variable, constant)| {
                        (
                            variable,
                            if functions.is_empty() {
                                Term::Var(0)
                            } else {
                                Term::Fun(constant, vec![])
                            },
                        )
                    })
                    .collect();
                let instance = writer.instance(clause, &sigma)?;
                let literals = writer.encode(&instance)?;
                let input = if let Some(&input) = inputs.get(&source.input) {
                    input
                } else {
                    let input =
                        writer.emit(&format!("  (input {} {})\n", writer.nodes, source.input))?;
                    inputs.insert(source.input, input);
                    input
                };
                writer.factor(Reference {
                    node: input,
                    clause: clause.clone(),
                    assignment: sigma,
                    literals,
                })?
            }
            rup::Rule::Resolve {
                left,
                right,
                variable,
            } => writer.resolve(
                references[left].as_ref().ok_or(rup::Refusal::Invalid)?,
                references[right].as_ref().ok_or(rup::Refusal::Invalid)?,
                variable,
            )?,
        };
        let mut sorted = reference.literals.clone();
        sorted.sort_unstable();
        sorted.dedup();
        if sorted != node.clause {
            return Err(rup::Refusal::Invalid);
        }
        references[id] = Some(reference);
    }
    let root = references[proof.root]
        .as_ref()
        .ok_or(rup::Refusal::Invalid)?;
    if !root.literals.is_empty() || !root.clause.is_empty() {
        return Err(rup::Refusal::Invalid);
    }
    let final_text = format!("  (final {}))\n", root.node);
    writer.charge(final_text.len())?;
    if final_text.len() > limits.bytes.saturating_sub(writer.text.len()) {
        return Err(rup::Refusal::Resource);
    }
    writer.text.push_str(&final_text);
    Ok(writer.text)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn lit(positive: bool, predicate: u32, args: Vec<Term>) -> core::Literal {
        core::Literal {
            positive,
            atom: Atom::Predicate(predicate, args),
        }
    }
    fn proof() -> rup::Refutation {
        rup::Refutation {
            nodes: vec![
                rup::Node {
                    clause: vec![0, 2],
                    rule: rup::Rule::Input(0),
                },
                rup::Node {
                    clause: vec![1, 2],
                    rule: rup::Rule::Input(1),
                },
                rup::Node {
                    clause: vec![2],
                    rule: rup::Rule::Resolve {
                        left: 0,
                        right: 1,
                        variable: 0,
                    },
                },
                rup::Node {
                    clause: vec![3],
                    rule: rup::Rule::Input(2),
                },
                rup::Node {
                    clause: vec![],
                    rule: rup::Rule::Resolve {
                        left: 2,
                        right: 3,
                        variable: 1,
                    },
                },
            ],
            root: 4,
        }
    }
    #[test]
    fn resolution_duplicates_require_explicit_factoring() {
        let a = Term::Fun(0, vec![]);
        let original = vec![
            vec![lit(true, 0, vec![a.clone()]), lit(true, 1, vec![a.clone()])],
            vec![
                lit(false, 0, vec![a.clone()]),
                lit(true, 1, vec![a.clone()]),
            ],
            vec![lit(false, 1, vec![a])],
        ];
        let ground = crate::ground(&original, &[0], &[1, 1], &crate::Limits::default()).unwrap();
        let text = expand(
            &original,
            &[0],
            &[1, 1],
            &ground,
            &proof(),
            Limits::default(),
        )
        .unwrap();
        assert_eq!(text.matches("(factor ").count(), 1);
        assert_eq!(text.matches("(resolve ").count(), 2);
        assert_eq!(text.matches("(input ").count(), 3);
        let mut malformed = proof();
        malformed.nodes[2].rule = rup::Rule::Resolve {
            left: 2,
            right: 1,
            variable: 0,
        };
        assert_eq!(
            expand(
                &original,
                &[0],
                &[1, 1],
                &ground,
                &malformed,
                Limits::default()
            ),
            Err(rup::Refusal::Invalid)
        );
        assert_eq!(
            expand(
                &original,
                &[0],
                &[1, 1],
                &ground,
                &proof(),
                Limits {
                    bytes: text.len() - 1,
                    ..Limits::default()
                }
            ),
            Err(rup::Refusal::Resource)
        );
    }
    #[test]
    fn input_duplicates_are_instantiated_by_factoring_without_ground_axioms() {
        let a = Term::Fun(0, vec![]);
        let original = vec![
            vec![
                lit(true, 0, vec![Term::Var(37)]),
                lit(true, 0, vec![Term::Var(91)]),
            ],
            vec![lit(false, 0, vec![a])],
        ];
        let ground = crate::ground(&original, &[0], &[1], &crate::Limits::default()).unwrap();
        let proof = rup::Refutation {
            nodes: vec![
                rup::Node {
                    clause: vec![0],
                    rule: rup::Rule::Input(0),
                },
                rup::Node {
                    clause: vec![1],
                    rule: rup::Rule::Input(1),
                },
                rup::Node {
                    clause: vec![],
                    rule: rup::Rule::Resolve {
                        left: 0,
                        right: 1,
                        variable: 0,
                    },
                },
            ],
            root: 2,
        };
        let text = expand(&original, &[0], &[1], &ground, &proof, Limits::default()).unwrap();
        assert!(text.contains("(subst (37 (f 0)) (91 (f 0)))"));
        assert_eq!(text.matches("(factor ").count(), 1);
        let mut malformed = ground.clone();
        malformed.clauses[0].assignment.clear();
        assert_eq!(
            expand(&original, &[0], &[1], &malformed, &proof, Limits::default()),
            Err(rup::Refusal::Invalid)
        );
    }
}
