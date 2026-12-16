// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The version-9 certificate of a refutation found with splitting: the version-8 envelope with a definitions
//! section and `component` and `split` steps (checked by `SplitCertificateInput` and `SplitTrace` in lean-v8;
//! the version-8 checkers refuse it). Each defined name is a fresh nullary predicate; the names are numbered
//! base, base + 1, ... after the problem's predicates, and a negative name stands only for one ground literal.
//! A clause derived under the name literals L is stated with the complement of each literal of L added, so every
//! ordinary step keeps its form; the propositional refutation becomes `resolve` and `factor` steps over the
//! nullary literals. Every ordinary step is replayed through the reviewed Rust reconstruction over the extended
//! predicate table, and the new steps are checked here against their definitions.

use super::*;
use crate::avatar::{Avatar, Source};
use crate::avatar_sat::{self, Antecedent, Lit as SatLit};
use std::collections::{HashMap, HashSet};

pub const SPLIT_HEADER: &str =
    "(fang-proof 9\n  (preprocessing expanded-fof-equality-skolem-distributive-v1)\n";

/// One literal of a stated clause: a literal of the search clause, by position, or a nullary name literal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Item {
    Lit(u16),
    Name(SatLit),
}

/// An unchecked version-9 certificate and its measurements.
pub struct SplitCertificate {
    pub text: String,
    pub nodes: usize,
    /// Steps and bytes by step kind.
    pub by_kind: Vec<(String, u64, u64)>,
    pub definitions: usize,
    pub splits_used: usize,
    pub conflicts_used: usize,
    pub first_order_nodes: usize,
    /// Ordinary steps whose replay hit a reconstruction resource bound.
    pub unchecked: u64,
    pub inputs: Vec<usize>,
}

struct Writer {
    text: String,
    nodes: u32,
    by_kind: Vec<(String, u64, u64)>,
    unchecked: u64,
}

impl Writer {
    fn record(&mut self, kind: &str, line: &str) -> u32 {
        let node = self.nodes;
        self.nodes += 1;
        self.text.push_str(line);
        match self.by_kind.iter_mut().find(|entry| entry.0 == kind) {
            Some(entry) => {
                entry.1 += 1;
                entry.2 += line.len() as u64;
            }
            None => self.by_kind.push((kind.to_owned(), 1, line.len() as u64)),
        }
        node
    }

    fn replayed(&mut self, outcome: Replay) -> Result<(), ProofError> {
        match outcome {
            Replay::Same => Ok(()),
            Replay::Resource => {
                self.unchecked += 1;
                Ok(())
            }
            Replay::Different => Err(ProofError::Internal(
                "split certificate step differs from its reconstruction",
            )),
        }
    }
}

/// Variables renumbered 0, 1, 2, ... by first occurrence, in the order the search's renamer visits them.
fn renumbered(lits: &[Literal]) -> Clause {
    fn term(value: &Term, map: &mut Vec<u32>) -> Term {
        match value {
            Term::Var(variable) => {
                let index = match map.iter().position(|seen| seen == variable) {
                    Some(index) => index,
                    None => {
                        map.push(*variable);
                        map.len() - 1
                    }
                };
                Term::Var(index as u32)
            }
            Term::Fun(symbol, arguments) => Term::Fun(
                *symbol,
                arguments.iter().map(|child| term(child, map)).collect(),
            ),
        }
    }
    let mut map = Vec::new();
    lits.iter()
        .map(|literal| Literal {
            positive: literal.positive,
            atom: match &literal.atom {
                inference::Atom::Predicate(symbol, arguments) => inference::Atom::Predicate(
                    *symbol,
                    arguments.iter().map(|a| term(a, &mut map)).collect(),
                ),
                inference::Atom::Equal(left, right) => {
                    let left = term(left, &mut map);
                    inference::Atom::Equal(left, term(right, &mut map))
                }
            },
        })
        .collect()
}

fn variables_of(lits: &[Literal]) -> HashSet<u32> {
    fn term(value: &Term, out: &mut HashSet<u32>) {
        match value {
            Term::Var(variable) => {
                out.insert(*variable);
            }
            Term::Fun(_, arguments) => arguments.iter().for_each(|child| term(child, out)),
        }
    }
    let mut out = HashSet::new();
    for literal in lits {
        match &literal.atom {
            inference::Atom::Predicate(_, arguments) => {
                arguments.iter().for_each(|a| term(a, &mut out));
            }
            inference::Atom::Equal(left, right) => {
                term(left, &mut out);
                term(right, &mut out);
            }
        }
    }
    out
}

/// One positive literal without variables: the only body a negative name may stand for.
fn ground_unit(body: &[Literal]) -> bool {
    body.len() == 1 && body[0].positive && variables_of(body).is_empty()
}

fn position(items: &[Item], wanted: Item) -> Result<u16, ProofError> {
    items
        .iter()
        .position(|&item| item == wanted)
        .map(|index| index as u16)
        .ok_or(ProofError::Internal("split certificate literal not found"))
}

/// The items of a parent without the search literal `removed`, its literal positions shifted by `offset`.
fn carried(items: &[Item], removed: Option<u16>, offset: u16) -> Vec<Item> {
    items
        .iter()
        .filter(|&&item| Some(item) != removed.map(Item::Lit))
        .map(|&item| match item {
            Item::Lit(index) => {
                let shifted = match removed {
                    Some(removed) if index > removed => index - 1,
                    _ => index,
                };
                Item::Lit(shifted + offset)
            }
            name => name,
        })
        .collect()
}

impl Search<'_> {
    /// The version-9 certificate of the propositional refutation of the split and conflict clauses.
    pub fn split_certificate(&mut self) -> Result<SplitCertificate, ProofError> {
        let avatar = self
            .avatar
            .take()
            .ok_or(ProofError::Internal("no splitting state"))?;
        let result = self.write_split_certificate(&avatar);
        self.avatar = Some(avatar);
        result
    }

    /// The nullary literal of a name: predicate `base + rank`, where `dense` maps each splitting variable to its
    /// rank among the defined names.
    fn name_literal(&self, dense: &[u32], literal: SatLit) -> Result<Literal, ProofError> {
        let rank = dense
            .get(avatar_sat::variable(literal) as usize)
            .copied()
            .filter(|&rank| rank != u32::MAX)
            .ok_or(ProofError::Internal("name without a definition"))?;
        Ok(Literal {
            positive: literal & 1 == 0,
            atom: inference::Atom::Predicate(
                self.predicate_arities.len() as u32 + rank,
                Vec::new(),
            ),
        })
    }

    fn stated(&self, dense: &[u32], plain: &Clause, items: &[Item]) -> Result<Clause, ProofError> {
        items
            .iter()
            .map(|&item| match item {
                Item::Lit(index) => Ok(plain[index as usize].clone()),
                Item::Name(literal) => self.name_literal(dense, literal),
            })
            .collect()
    }

    /// Bank literals with their own variable numbers, as certificate literals.
    fn exported(&self, lits: &[crate::clause::Lit]) -> Clause {
        lits.iter()
            .map(|literal| Literal {
                positive: literal.positive,
                atom: match literal.atom {
                    Atom::Pred(term) => {
                        let crate::term::Head::Sym(symbol) = self.bank.head(term) else {
                            unreachable!("predicate atom")
                        };
                        inference::Atom::Predicate(
                            symbol - self.functions as u32,
                            self.bank
                                .args(term)
                                .iter()
                                .map(|&a| self.bank.export(a, &|variable| variable))
                                .collect(),
                        )
                    }
                    Atom::Eq(left, right) => inference::Atom::Equal(
                        self.bank.export(left, &|variable| variable),
                        self.bank.export(right, &|variable| variable),
                    ),
                },
            })
            .collect()
    }

    /// Remove repeated name literals with `factor` steps, the later copy each time.
    #[allow(clippy::too_many_arguments)]
    fn merge_names(
        &self,
        writer: &mut Writer,
        mut node: u32,
        plain: &Clause,
        mut items: Vec<Item>,
        predicates: &[usize],
        dense: &[u32],
    ) -> Result<(u32, Vec<Item>), ProofError> {
        loop {
            let mut pair = None;
            'search: for first in 0..items.len() {
                if !matches!(items[first], Item::Name(_)) {
                    continue;
                }
                for second in first + 1..items.len() {
                    if items[second] == items[first] {
                        pair = Some((first, second));
                        break 'search;
                    }
                }
            }
            let Some((first, second)) = pair else {
                return Ok((node, items));
            };
            let parent = self.stated(dense, plain, &items)?;
            items.remove(second);
            let claimed = self.stated(dense, plain, &items)?;
            let rule = Rule::Factor {
                parent: 0,
                first: first as u16,
                second: second as u16,
            };
            writer.replayed(self.replay_over(
                &rule,
                &[parent],
                &Substitution::new(),
                &claimed,
                predicates,
            ))?;
            let mut line = format!("  (factor {} {node} {first} {second} ", writer.nodes);
            substitution_text(&Substitution::new(), &mut line);
            line.push(' ');
            clause_text(&claimed, &mut line);
            line.push_str(")\n");
            node = writer.record("factor-names", &line);
        }
    }

    /// The search literal positions of `rule` translated to positions in the stated parents, and the items of
    /// the conclusion before repeated names are merged.
    fn translated(
        &self,
        rule: &Rule,
        items: &HashMap<Id, (u32, Vec<Item>)>,
    ) -> Result<(Rule, Vec<Item>), ProofError> {
        let of = |id: &Id| {
            items
                .get(id)
                .map(|(_, list)| list)
                .ok_or(ProofError::Internal("split certificate parent missing"))
        };
        Ok(match rule {
            Rule::Factor {
                parent,
                first,
                second,
            } => {
                let list = of(parent)?;
                (
                    Rule::Factor {
                        parent: *parent,
                        first: position(list, Item::Lit(*first))?,
                        second: position(list, Item::Lit(*second))?,
                    },
                    carried(list, Some(*second), 0),
                )
            }
            Rule::EqRes { parent, pivot } => {
                let list = of(parent)?;
                (
                    Rule::EqRes {
                        parent: *parent,
                        pivot: position(list, Item::Lit(*pivot))?,
                    },
                    carried(list, Some(*pivot), 0),
                )
            }
            Rule::Resolve {
                left,
                left_lit,
                right,
                right_lit,
            } => {
                let (left_list, right_list) = (of(left)?, of(right)?);
                let offset = self.clauses[*left as usize].lits.len() as u16 - 1;
                let mut out = carried(left_list, Some(*left_lit), 0);
                out.extend(carried(right_list, Some(*right_lit), offset));
                (
                    Rule::Resolve {
                        left: *left,
                        left_lit: position(left_list, Item::Lit(*left_lit))?,
                        right: *right,
                        right_lit: position(right_list, Item::Lit(*right_lit))?,
                    },
                    out,
                )
            }
            Rule::Para {
                source,
                pivot,
                reverse,
                target,
                pos,
            }
            | Rule::Demod {
                source,
                pivot,
                reverse,
                target,
                pos,
            } => {
                let (source_list, target_list) = (of(source)?, of(target)?);
                let offset = self.clauses[*source as usize].lits.len() as u16 - 1;
                let mut out = carried(source_list, Some(*pivot), 0);
                out.extend(carried(target_list, None, offset));
                let mut moved = pos.clone();
                moved.literal = position(target_list, Item::Lit(pos.literal))?;
                (
                    Rule::Para {
                        source: *source,
                        pivot: position(source_list, Item::Lit(*pivot))?,
                        reverse: *reverse,
                        target: *target,
                        pos: moved,
                    },
                    out,
                )
            }
            // The conclusion is the disequality of the right sides, then the premise without the first equation.
            Rule::EqFactor {
                parent,
                first,
                second,
            } => {
                let list = of(parent)?;
                let mut out = vec![Item::Lit(0)];
                out.extend(carried(list, Some(*first), 1));
                (
                    Rule::EqFactor {
                        parent: *parent,
                        first: position(list, Item::Lit(*first))?,
                        second: position(list, Item::Lit(*second))?,
                    },
                    out,
                )
            }
            Rule::Input { .. } | Rule::Component { .. } => {
                return Err(ProofError::Internal("not an inference step"));
            }
        })
    }

    fn write_split_certificate(&mut self, avatar: &Avatar) -> Result<SplitCertificate, ProofError> {
        let sat = &avatar.sat;
        let closing = sat
            .refutation()
            .ok_or(ProofError::Internal("no propositional refutation"))?;
        // Propositional antecedents in an order where each follows those it is resolved from.
        let mut order: Vec<Antecedent> = Vec::new();
        let mut done: HashSet<Antecedent> = HashSet::new();
        let mut stack: Vec<(Antecedent, bool)> =
            closing.iter().rev().map(|&step| (step, false)).collect();
        while let Some((step, expanded)) = stack.pop() {
            if crate::portfolio::cancelled() {
                return Err(ProofError::Cancelled);
            }
            if done.contains(&step) {
                continue;
            }
            let chain = sat.derivation(step);
            if expanded || chain == [step] {
                done.insert(step);
                order.push(step);
                continue;
            }
            stack.push((step, true));
            for &next in chain.iter().rev() {
                if !done.contains(&next) {
                    stack.push((next, false));
                }
            }
        }
        let mut splits_used = Vec::new();
        let mut conflicts_used = Vec::new();
        for step in &order {
            if let Antecedent::Clause(clause) = step
                && let avatar_sat::Origin::Input(tag) = sat.origin(*clause)
            {
                match avatar.sources[*tag as usize] {
                    Source::Split(index) => splits_used.push(index),
                    Source::Conflict(id) => conflicts_used.push(id),
                }
            }
        }
        splits_used.sort_unstable();
        splits_used.dedup();
        conflicts_used.sort_unstable();
        conflicts_used.dedup();
        // First-order ancestors of the split clauses and the conflicts.
        let mut keep = vec![false; self.clauses.len()];
        let mut pending: Vec<Id> = splits_used
            .iter()
            .map(|&index| avatar.splits[index as usize].clause)
            .chain(conflicts_used.iter().copied())
            .collect();
        while let Some(id) = pending.pop() {
            if crate::portfolio::cancelled() {
                return Err(ProofError::Cancelled);
            }
            if keep[id as usize] {
                continue;
            }
            keep[id as usize] = true;
            for parent in self.clauses[id as usize].rule.parents() {
                if parent >= id {
                    return Err(ProofError::Internal("parent does not precede its clause"));
                }
                pending.push(parent);
            }
        }
        let first_order: Vec<Id> = (0..self.clauses.len() as Id)
            .filter(|&id| keep[id as usize])
            .collect();
        let mut used_names: Vec<u32> = first_order
            .iter()
            .filter_map(|&id| match self.clauses[id as usize].rule {
                Rule::Component { name } => Some(avatar_sat::variable(name)),
                _ => None,
            })
            .chain(splits_used.iter().flat_map(|&index| {
                avatar.splits[index as usize]
                    .names
                    .iter()
                    .map(|&name| avatar_sat::variable(name))
            }))
            .collect();
        used_names.sort_unstable();
        used_names.dedup();
        // Defined names are numbered base, base + 1, ... in the order of their splitting variables.
        let mut dense = vec![u32::MAX; avatar.names.len()];
        for (rank, &index) in used_names.iter().enumerate() {
            dense[index as usize] = rank as u32;
        }
        let dense = dense;
        let base = self.predicate_arities.len() as u32;
        let mut predicates = self.predicate_arities.clone();
        predicates.extend(std::iter::repeat_n(0, used_names.len()));
        let mut writer = Writer {
            text: String::from(SPLIT_HEADER),
            nodes: 0,
            by_kind: Vec::new(),
            unchecked: 0,
        };
        let header_bytes = writer.text.len() as u64;
        writer.by_kind.push(("header".into(), 1, header_bytes));
        let mut definitions_text = String::from("  (definitions\n");
        let mut bodies: HashMap<u32, Clause> = HashMap::new();
        for &index in &used_names {
            let body = self.exported(&avatar.names[index as usize].lits);
            let _ = write!(
                definitions_text,
                "    (define {} ",
                base + dense[index as usize]
            );
            clause_text(&body, &mut definitions_text);
            definitions_text.push_str(")\n");
            bodies.insert(index, body);
        }
        definitions_text.push_str("  )\n");
        writer.text.push_str(&definitions_text);
        writer.by_kind.push((
            "define".into(),
            used_names.len() as u64,
            definitions_text.len() as u64,
        ));
        let mut items: HashMap<Id, (u32, Vec<Item>)> = HashMap::new();
        let mut plains: HashMap<Id, Clause> = HashMap::new();
        let mut inputs = Vec::new();
        for &id in &first_order {
            if crate::portfolio::cancelled() {
                return Err(ProofError::Cancelled);
            }
            let rule = self.materialized_rule(id);
            let plain = self.certificate_clause(id);
            let size = plain.len() as u16;
            match &rule {
                Rule::Input { index, .. } => {
                    inputs.push(*index);
                    let line = format!("  (input {} {index})\n", writer.nodes);
                    let node = writer.record("input", &line);
                    items.insert(id, (node, (0..size).map(Item::Lit).collect()));
                }
                Rule::Component { name } => {
                    let index = avatar_sat::variable(*name);
                    let body = &bodies[&index];
                    let expected: Clause = if name & 1 == 0 {
                        body.clone()
                    } else {
                        if !ground_unit(body) {
                            return Err(ProofError::Internal(
                                "negative name of a body that is not one ground positive literal",
                            ));
                        }
                        vec![Literal {
                            positive: false,
                            atom: body[0].atom.clone(),
                        }]
                    };
                    if renumbered(&plain) != expected {
                        return Err(ProofError::Internal(
                            "component differs from its definition",
                        ));
                    }
                    let list: Vec<Item> = (0..size)
                        .map(Item::Lit)
                        .chain([Item::Name(avatar_sat::negate(*name))])
                        .collect();
                    let claimed = self.stated(&dense, &plain, &list)?;
                    let mut line = format!(
                        "  (component {} {} {} ",
                        writer.nodes,
                        base + dense[index as usize],
                        if name & 1 == 0 { "pos" } else { "neg" }
                    );
                    clause_text(&claimed, &mut line);
                    line.push_str(")\n");
                    let node = writer.record("component", &line);
                    items.insert(id, (node, list));
                }
                _ => {
                    if !self.bind_rule(&rule) {
                        return Err(ProofError::Internal("recomputed unification failed"));
                    }
                    let (lits, sigma) = self.conclude(&rule, true);
                    self.binds.clear();
                    if lits.as_slice() != self.store[self.clauses[id as usize].lits].as_ref() {
                        return Err(ProofError::Internal(
                            "recomputed conclusion differs from the search",
                        ));
                    }
                    let sigma: Substitution = sigma
                        .expect("substitution requested")
                        .into_iter()
                        .map(|(key, image)| (key, self.bank.export(image, &|variable| variable)))
                        .collect();
                    let (moved, list) = self.translated(&rule, &items)?;
                    let parent_ids = rule.parents();
                    let parents: Vec<Clause> = parent_ids
                        .iter()
                        .map(|parent| self.stated(&dense, &plains[parent], &items[parent].1))
                        .collect::<Result<_, _>>()?;
                    let numbers: Vec<u32> =
                        parent_ids.iter().map(|parent| items[parent].0).collect();
                    let claimed = self.stated(&dense, &plain, &list)?;
                    let outcome = self.replay_over(&moved, &parents, &sigma, &claimed, &predicates);
                    writer.replayed(outcome)?;
                    let node = writer.nodes;
                    let mut line = String::new();
                    match &moved {
                        Rule::Factor { first, second, .. } => {
                            let _ =
                                write!(line, "  (factor {node} {} {first} {second} ", numbers[0]);
                        }
                        Rule::EqRes { pivot, .. } => {
                            let premise = &parents[0];
                            let inference::Atom::Equal(left, right) =
                                &premise[*pivot as usize].atom
                            else {
                                return Err(ProofError::Internal(
                                    "equality resolution pivot is not an equation",
                                ));
                            };
                            let _ = write!(line, "  (eq-resolve {node} {} ", numbers[0]);
                            clause_text(&premise[..*pivot as usize], &mut line);
                            line.push(' ');
                            clause_text(&premise[*pivot as usize + 1..], &mut line);
                            line.push(' ');
                            term_text(left, &mut line);
                            line.push(' ');
                            term_text(right, &mut line);
                            line.push(' ');
                        }
                        Rule::EqFactor { first, second, .. } => {
                            let premise = &parents[0];
                            let first = *first as usize;
                            let second = *second as usize;
                            let (Some(first_literal), Some(second_literal)) =
                                (premise.get(first), premise.get(second))
                            else {
                                return Err(ProofError::Internal(
                                    "equality factoring occurrence out of range",
                                ));
                            };
                            let (
                                inference::Atom::Equal(left, right),
                                inference::Atom::Equal(other_left, other_right),
                            ) = (&first_literal.atom, &second_literal.atom)
                            else {
                                return Err(ProofError::Internal(
                                    "equality factoring pivot is not an equation",
                                ));
                            };
                            let _ = write!(line, "  (eq-factor {node} {} ", numbers[0]);
                            clause_text(&premise[..first], &mut line);
                            line.push(' ');
                            clause_text(&premise[first + 1..], &mut line);
                            for term in [left, right, other_left, other_right] {
                                line.push(' ');
                                term_text(term, &mut line);
                            }
                            line.push(' ');
                        }
                        Rule::Resolve {
                            left_lit,
                            right_lit,
                            ..
                        } => {
                            let _ = write!(
                                line,
                                "  (resolve {node} {} {left_lit} {} {right_lit} ",
                                numbers[0], numbers[1]
                            );
                        }
                        Rule::Para {
                            pivot,
                            reverse,
                            pos,
                            ..
                        } => {
                            let _ = write!(
                                line,
                                "  (paramodulate {node} {} {} {pivot} {} ",
                                numbers[0], numbers[1], pos.literal
                            );
                            match pos.root {
                                Root::Argument(index) => {
                                    let _ = write!(line, "(argument {index})");
                                }
                                Root::Left => line.push_str("(equality-left)"),
                                Root::Right => line.push_str("(equality-right)"),
                            }
                            line.push_str(" (path");
                            for index in &pos.path {
                                let _ = write!(line, " {index}");
                            }
                            let _ =
                                write!(line, ") {} ", if *reverse { "reverse" } else { "forward" });
                        }
                        _ => return Err(ProofError::Internal("not an inference step")),
                    }
                    substitution_text(&sigma, &mut line);
                    line.push(' ');
                    clause_text(&claimed, &mut line);
                    line.push_str(")\n");
                    let kind = match &rule {
                        Rule::Demod { .. } => "demodulation",
                        _ => rule.name(),
                    };
                    let node = writer.record(kind, &line);
                    let merged =
                        self.merge_names(&mut writer, node, &plain, list, &predicates, &dense)?;
                    items.insert(id, merged);
                }
            }
            // The stated names are exactly the complements of the clause's dependencies.
            let mut stated: Vec<SatLit> = items[&id]
                .1
                .iter()
                .filter_map(|item| match item {
                    Item::Name(literal) => Some(avatar_sat::negate(*literal)),
                    Item::Lit(_) => None,
                })
                .collect();
            stated.sort_unstable();
            if stated.as_slice() != avatar.sets[avatar.deps[id as usize] as usize].as_ref() {
                return Err(ProofError::Internal(
                    "stated names differ from the dependencies",
                ));
            }
            plains.insert(id, plain);
        }
        let first_order_nodes = writer.nodes as usize;
        // Split steps, then the propositional refutation over nullary literals.
        let mut propositional: HashMap<Antecedent, (u32, Vec<SatLit>)> = HashMap::new();
        let mut split_nodes: HashMap<u32, (u32, Vec<SatLit>)> = HashMap::new();
        for &index in &splits_used {
            if crate::portfolio::cancelled() {
                return Err(ProofError::Cancelled);
            }
            let split = &avatar.splits[index as usize];
            let (parent_node, parent_items) = items[&split.clause].clone();
            let plain = &plains[&split.clause];
            let parent = self.stated(&dense, plain, &parent_items)?;
            let mut groups = Vec::new();
            let mut covered = 0;
            let mut seen_variables: HashSet<u32> = HashSet::new();
            for (part, &name) in split.parts.iter().zip(&split.names) {
                let positions: Vec<u16> = part
                    .iter()
                    .map(|&literal| position(&parent_items, Item::Lit(literal)))
                    .collect::<Result<_, _>>()?;
                covered += positions.len();
                let component: Clause = positions
                    .iter()
                    .map(|&at| parent[at as usize].clone())
                    .collect();
                let variables = variables_of(&component);
                if !seen_variables.is_disjoint(&variables) {
                    return Err(ProofError::Internal("split components share a variable"));
                }
                seen_variables.extend(variables);
                let body = &bodies[&avatar_sat::variable(name)];
                let canonical = renumbered(&component);
                let matches = if name & 1 == 0 {
                    canonical == *body
                } else {
                    canonical.len() == 1
                        && !canonical[0].positive
                        && ground_unit(body)
                        && canonical[0].atom == body[0].atom
                };
                if !matches {
                    return Err(ProofError::Internal(
                        "split component differs from its definition",
                    ));
                }
                groups.push((name, positions));
            }
            let rest: Vec<Item> = parent_items
                .iter()
                .copied()
                .filter(|item| matches!(item, Item::Name(_)))
                .collect();
            if covered + rest.len() != parent_items.len() {
                return Err(ProofError::Internal(
                    "split components do not cover the clause",
                ));
            }
            let list: Vec<Item> = split
                .names
                .iter()
                .map(|&name| Item::Name(name))
                .chain(rest)
                .collect();
            let claimed = self.stated(&dense, plain, &list)?;
            let mut line = format!("  (split {} {parent_node} (", writer.nodes);
            for (position_in_list, (name, positions)) in groups.iter().enumerate() {
                if position_in_list > 0 {
                    line.push(' ');
                }
                let _ = write!(
                    line,
                    "({} {} (lits",
                    base + dense[avatar_sat::variable(*name) as usize],
                    if name & 1 == 0 { "pos" } else { "neg" }
                );
                for at in positions {
                    let _ = write!(line, " {at}");
                }
                line.push_str("))");
            }
            line.push_str(") ");
            clause_text(&claimed, &mut line);
            line.push_str(")\n");
            let node = writer.record("split", &line);
            let (node, list) =
                self.merge_names(&mut writer, node, plain, list, &predicates, &dense)?;
            let literals = list
                .iter()
                .map(|item| match item {
                    Item::Name(literal) => Ok(*literal),
                    Item::Lit(_) => Err(ProofError::Internal(
                        "split clause keeps a first-order literal",
                    )),
                })
                .collect::<Result<Vec<_>, _>>()?;
            split_nodes.insert(index, (node, literals));
        }
        let empty: Clause = Vec::new();
        let resolve = |this: &Self,
                       writer: &mut Writer,
                       left: &(u32, Vec<SatLit>),
                       right: &(u32, Vec<SatLit>)|
         -> Result<(u32, Vec<SatLit>), ProofError> {
            let clashes: Vec<usize> = (0..left.1.len())
                .filter(|&i| right.1.contains(&avatar_sat::negate(left.1[i])))
                .collect();
            let [i] = clashes[..] else {
                return Err(ProofError::Internal(
                    "propositional step without a unique clash",
                ));
            };
            let j = right
                .1
                .iter()
                .position(|&literal| literal == avatar_sat::negate(left.1[i]))
                .expect("clashing literal");
            let mut out: Vec<SatLit> = left.1.clone();
            out.remove(i);
            out.extend(
                right
                    .1
                    .iter()
                    .enumerate()
                    .filter(|&(k, _)| k != j)
                    .map(|(_, &literal)| literal),
            );
            let state = |list: &[SatLit]| -> Result<Clause, ProofError> {
                list.iter()
                    .map(|&literal| this.name_literal(&dense, literal))
                    .collect()
            };
            let claimed = state(&out)?;
            let rule = Rule::Resolve {
                left: 0,
                left_lit: i as u16,
                right: 0,
                right_lit: j as u16,
            };
            writer.replayed(this.replay_over(
                &rule,
                &[state(&left.1)?, state(&right.1)?],
                &Substitution::new(),
                &claimed,
                &predicates,
            ))?;
            let mut line = format!(
                "  (resolve {} {} {i} {} {j} ",
                writer.nodes, left.0, right.0
            );
            substitution_text(&Substitution::new(), &mut line);
            line.push(' ');
            clause_text(&claimed, &mut line);
            line.push_str(")\n");
            let node = writer.record("resolve-names", &line);
            let items: Vec<Item> = out.into_iter().map(Item::Name).collect();
            let (node, items) =
                this.merge_names(writer, node, &empty, items, &predicates, &dense)?;
            Ok((
                node,
                items
                    .into_iter()
                    .map(|item| match item {
                        Item::Name(literal) => literal,
                        Item::Lit(_) => unreachable!("only names"),
                    })
                    .collect(),
            ))
        };
        let lookup = |table: &HashMap<Antecedent, (u32, Vec<SatLit>)>, step: Antecedent| {
            table
                .get(&step)
                .cloned()
                .ok_or(ProofError::Internal("propositional antecedent missing"))
        };
        for &step in &order {
            if crate::portfolio::cancelled() {
                return Err(ProofError::Cancelled);
            }
            let chain = sat.derivation(step);
            let derived = if chain == [step] {
                let Antecedent::Clause(clause) = step else {
                    return Err(ProofError::Internal("unit without derivation"));
                };
                let avatar_sat::Origin::Input(tag) = sat.origin(clause) else {
                    return Err(ProofError::Internal("learned clause without derivation"));
                };
                match avatar.sources[*tag as usize] {
                    Source::Split(index) => split_nodes[&index].clone(),
                    Source::Conflict(id) => {
                        let (node, list) = &items[&id];
                        let literals = list
                            .iter()
                            .map(|item| match item {
                                Item::Name(literal) => Ok(*literal),
                                Item::Lit(_) => Err(ProofError::Internal(
                                    "conflict keeps a first-order literal",
                                )),
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        (*node, literals)
                    }
                }
            } else {
                let mut current = lookup(&propositional, chain[0])?;
                for &next in &chain[1..] {
                    let other = lookup(&propositional, next)?;
                    current = resolve(self, &mut writer, &current, &other)?;
                }
                current
            };
            propositional.insert(step, derived);
        }
        let mut current = lookup(&propositional, closing[0])?;
        for &next in &closing[1..] {
            let other = lookup(&propositional, next)?;
            current = resolve(self, &mut writer, &current, &other)?;
        }
        if !current.1.is_empty() || current.0 + 1 != writer.nodes {
            return Err(ProofError::Internal(
                "propositional refutation does not end empty",
            ));
        }
        let _ = writeln!(writer.text, "  (final {}))", current.0);
        inputs.sort_unstable();
        inputs.dedup();
        Ok(SplitCertificate {
            text: writer.text,
            nodes: writer.nodes as usize,
            by_kind: writer.by_kind,
            definitions: used_names.len(),
            splits_used: splits_used.len(),
            conflicts_used: conflicts_used.len(),
            first_order_nodes,
            unchecked: writer.unchecked,
            inputs,
        })
    }
}
