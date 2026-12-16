// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Candidates on Nat. The independent Lean checker decides whether the original input holds.
#![forbid(unsafe_code)]

use fang_models::problem::{Formula, Problem, Role, Term};
use std::collections::BTreeSet;
use std::time::Instant;

pub mod cli;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Function {
    Constant(u64),
    Projection(usize, u64),
}

#[derive(Clone, Debug)]
pub struct Model {
    pub functions: Vec<Function>,
    pub predicates: Vec<bool>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Task {
    Single,
    Bundle,
    Inputs,
    Goal(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Affine {
    base: Option<u32>,
    offset: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Expr {
    Constant(bool),
    Equal(Affine, Affine),
    Not(Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    Deadline,
    Work,
    Unsupported,
    Arithmetic,
    Task,
    Symbols,
}

pub struct Budget {
    pub deadline: Instant,
    pub remaining: u64,
}

impl Budget {
    fn tick(&mut self) -> Result<(), Refusal> {
        if fang_models::cli_io::past(self.deadline) {
            return Err(Refusal::Deadline);
        }
        self.remaining = self.remaining.checked_sub(1).ok_or(Refusal::Work)?;
        Ok(())
    }
}

fn normalize(
    model: &Model,
    term: &Term,
    budget: &mut Budget,
    depth: u32,
) -> Result<Affine, Refusal> {
    budget.tick()?;
    if depth > 64 {
        return Err(Refusal::Unsupported);
    }
    match term {
        Term::Var(name) => Ok(Affine {
            base: Some(*name),
            offset: 0,
        }),
        Term::App(symbol, args) => match model
            .functions
            .get(*symbol as usize)
            .ok_or(Refusal::Symbols)?
        {
            Function::Constant(offset) => Ok(Affine {
                base: None,
                offset: *offset,
            }),
            Function::Projection(index, offset) => {
                let selected = args.get(*index).ok_or(Refusal::Symbols)?;
                let mut value = normalize(model, selected, budget, depth + 1)?;
                value.offset = value
                    .offset
                    .checked_add(*offset)
                    .ok_or(Refusal::Arithmetic)?;
                Ok(value)
            }
        },
    }
}

fn equal(mut left: Affine, mut right: Affine) -> Expr {
    if left.base == right.base {
        Expr::Constant(left.offset == right.offset)
    } else if (left.base.is_none() && left.offset < right.offset)
        || (right.base.is_none() && right.offset < left.offset)
    {
        Expr::Constant(false)
    } else {
        let common = left.offset.min(right.offset);
        left.offset -= common;
        right.offset -= common;
        Expr::Equal(left, right)
    }
}

fn negate(expr: Expr) -> Expr {
    match expr {
        Expr::Constant(value) => Expr::Constant(!value),
        Expr::Not(body) => *body,
        expr => Expr::Not(Box::new(expr)),
    }
}

fn complements(left: &Expr, right: &Expr) -> bool {
    matches!(left, Expr::Not(body) if body.as_ref() == right)
        || matches!(right, Expr::Not(body) if body.as_ref() == left)
}

fn conjunction(left: Expr, right: Expr) -> Expr {
    if left == Expr::Constant(false) || right == Expr::Constant(false) {
        Expr::Constant(false)
    } else if left == Expr::Constant(true) {
        right
    } else if right == Expr::Constant(true) || left == right {
        left
    } else if complements(&left, &right) {
        Expr::Constant(false)
    } else {
        Expr::And(Box::new(left), Box::new(right))
    }
}

fn disjunction(left: Expr, right: Expr) -> Expr {
    if left == Expr::Constant(true) || right == Expr::Constant(true) {
        Expr::Constant(true)
    } else if left == Expr::Constant(false) {
        right
    } else if right == Expr::Constant(false) || left == right {
        left
    } else if complements(&left, &right) {
        Expr::Constant(true)
    } else {
        Expr::Or(Box::new(left), Box::new(right))
    }
}

fn compile(
    model: &Model,
    formula: &Formula,
    budget: &mut Budget,
    depth: u32,
) -> Result<Expr, Refusal> {
    budget.tick()?;
    if depth > 64 {
        return Err(Refusal::Unsupported);
    }
    Ok(match formula {
        Formula::Constant(value) => Expr::Constant(*value),
        Formula::Atom(symbol, _) => Expr::Constant(
            *model
                .predicates
                .get(*symbol as usize)
                .ok_or(Refusal::Symbols)?,
        ),
        Formula::Equal(left, right) => equal(
            normalize(model, left, budget, 0)?,
            normalize(model, right, budget, 0)?,
        ),
        Formula::Not(body) => negate(compile(model, body, budget, depth + 1)?),
        Formula::And(left, right) => conjunction(
            compile(model, left, budget, depth + 1)?,
            compile(model, right, budget, depth + 1)?,
        ),
        Formula::Or(left, right) => disjunction(
            compile(model, left, budget, depth + 1)?,
            compile(model, right, budget, depth + 1)?,
        ),
        Formula::Implies(left, right) => disjunction(
            negate(compile(model, left, budget, depth + 1)?),
            compile(model, right, budget, depth + 1)?,
        ),
        Formula::Forall(_, _) | Formula::Exists(_, _) => return Err(Refusal::Unsupported),
    })
}

fn matrix(mut formula: &Formula) -> Result<&Formula, Refusal> {
    let mut binders = 0;
    while let Formula::Forall(_, body) = formula {
        binders += 1;
        if binders > 64 {
            return Err(Refusal::Unsupported);
        }
        formula = body;
    }
    Ok(formula)
}

fn value_at_zero(expr: &Expr) -> bool {
    match expr {
        Expr::Constant(value) => *value,
        Expr::Equal(left, right) => left.offset == right.offset,
        Expr::Not(body) => !value_at_zero(body),
        Expr::And(left, right) => value_at_zero(left) && value_at_zero(right),
        Expr::Or(left, right) => value_at_zero(left) || value_at_zero(right),
    }
}

pub fn checks(
    problem: &Problem,
    task: Task,
    model: &Model,
    budget: &mut Budget,
) -> Result<bool, Refusal> {
    let goals: Vec<_> = problem
        .statements
        .iter()
        .filter(|s| s.role == Role::Goal)
        .collect();
    let goal = match task {
        Task::Goal(index) => Some(*goals.get(index).ok_or(Refusal::Task)?),
        _ if !goals.is_empty() => return Err(Refusal::Task),
        _ => None,
    };
    let mut objects = BTreeSet::new();
    for id in &problem.objects {
        let Some(Function::Constant(value)) = model.functions.get(*id as usize) else {
            return Ok(false);
        };
        if !objects.insert(*value) {
            return Ok(false);
        }
    }
    for statement in &problem.statements {
        if goal.is_some() && statement.role != Role::Premise {
            continue;
        }
        if compile(model, matrix(&statement.formula)?, budget, 0)? != Expr::Constant(true) {
            return Ok(false);
        }
    }
    if let Some(goal) = goal {
        let expr = compile(model, matrix(&goal.formula)?, budget, 0)?;
        if value_at_zero(&expr) {
            return Ok(false);
        }
    }
    Ok(true)
}

fn hex(name: &str) -> String {
    name.as_bytes()
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

pub fn certificate(problem: &Problem, task: Task, model: &Model) -> Result<String, Refusal> {
    let tag = match task {
        Task::Single => "single".to_string(),
        Task::Bundle => "bundle".to_string(),
        Task::Inputs => "inputs".to_string(),
        Task::Goal(index) => {
            let goal = problem
                .statements
                .iter()
                .filter(|s| s.role == Role::Goal)
                .nth(index)
                .ok_or(Refusal::Task)?;
            format!("goal {} {}", goal.item.0, goal.item.1)
        }
    };
    let mut text = format!("fang-infinite-model 1\ndomain nat\ntask {tag}\n");
    let (functions, predicates) = fang_models::problem::used_symbols(problem);
    for id in functions {
        let symbol = problem.functions.get(id as usize).ok_or(Refusal::Symbols)?;
        let value = model.functions.get(id as usize).ok_or(Refusal::Symbols)?;
        let spec = match value {
            Function::Constant(offset) => format!("constant {offset}"),
            Function::Projection(index, offset) => format!("projection {index} {offset}"),
        };
        text.push_str(&format!(
            "function {} {} {spec}\n",
            hex(&symbol.name),
            symbol.arity
        ));
    }
    for id in predicates {
        let symbol = problem
            .predicates
            .get(id as usize)
            .ok_or(Refusal::Symbols)?;
        let value = model.predicates.get(id as usize).ok_or(Refusal::Symbols)?;
        text.push_str(&format!(
            "predicate {} {} constant {}\n",
            hex(&symbol.name),
            symbol.arity,
            u8::from(*value)
        ));
    }
    text.push_str("end\n");
    if text.len() > 65536 {
        return Err(Refusal::Symbols);
    }
    Ok(text)
}

#[derive(Debug)]
pub enum Found {
    Candidate { text: String, tried: u64 },
    Exhausted { tried: u64 },
}

/// At most 4096 interpretations, under one deadline and operation budget. Exhaustion is unknown.
pub fn find(problem: &Problem, task: Task, budget: &mut Budget) -> Result<Found, Refusal> {
    let (functions, predicates) = fang_models::problem::used_symbols(problem);
    if functions.len() + predicates.len() > 128
        || problem.statements.len() > 128
        || problem
            .functions
            .iter()
            .chain(&problem.predicates)
            .any(|s| s.arity > 64 || !s.name.is_ascii())
    {
        return Err(Refusal::Symbols);
    }
    let mut model = Model {
        functions: vec![Function::Constant(0); problem.functions.len()],
        predicates: vec![false; problem.predicates.len()],
    };
    for (position, id) in problem.objects.iter().enumerate() {
        model.functions[*id as usize] = Function::Constant(position as u64);
    }
    let mut choices = Vec::new();
    for id in functions {
        if problem.objects.contains(&id) {
            continue;
        }
        let mut choices_for_symbol = vec![Function::Constant(0), Function::Constant(1)];
        for index in 0..problem.functions[id as usize].arity {
            choices_for_symbol.push(Function::Projection(index, 0));
            choices_for_symbol.push(Function::Projection(index, 1));
        }
        choices.push((id as usize, choices_for_symbol));
    }
    let predicates: Vec<_> = predicates.into_iter().map(|id| id as usize).collect();
    let mut digits = vec![0usize; choices.len() + predicates.len()];
    for tried in 1..=4096 {
        budget.tick()?;
        for ((id, values), digit) in choices.iter().zip(&digits) {
            model.functions[*id] = values[*digit].clone();
        }
        for (position, id) in predicates.iter().enumerate() {
            model.predicates[*id] = digits[choices.len() + position] == 1;
        }
        if checks(problem, task, &model, budget)? {
            return Ok(Found::Candidate {
                text: certificate(problem, task, &model)?,
                tried,
            });
        }
        let mut carried = true;
        for (index, digit) in digits.iter_mut().enumerate() {
            let radix = choices.get(index).map_or(2, |(_, options)| options.len());
            *digit += 1;
            if *digit < radix {
                carried = false;
                break;
            }
            *digit = 0;
        }
        if carried {
            return Ok(Found::Exhausted { tried });
        }
    }
    Ok(Found::Exhausted { tried: 4096 })
}

#[cfg(test)]
mod tests {
    use super::*;
    use fang_models::problem;
    use fang_tptp_coverage_candidate::Root;
    use std::time::Duration;

    fn budget() -> Budget {
        Budget {
            deadline: Instant::now() + Duration::from_secs(5),
            remaining: 1_000_000,
        }
    }
    fn load(text: &str) -> Problem {
        problem::load(vec![(
            Root::Base,
            "test.p".into(),
            text.as_bytes().to_vec(),
        )])
        .unwrap()
    }

    #[test]
    fn infinite_only_cnf_and_fof_have_candidates() {
        for source in [
            "cnf(i,axiom,(s(X)!=s(Y)|X=Y)). cnf(z,axiom,s(X)!=z).",
            "fof(i,axiom,![X,Y]:(s(X)=s(Y)=>X=Y)). fof(z,axiom,![X]:s(X)!=z).",
        ] {
            let Found::Candidate { text, tried } =
                find(&load(source), Task::Single, &mut budget()).unwrap()
            else {
                panic!("missing infinite model")
            };
            assert!(text.contains("projection 0 1"));
            assert!(tried <= 16);
        }
    }
    #[test]
    fn contradictory_source_has_no_candidate() {
        assert!(matches!(
            find(
                &load("fof(a,axiom,p).fof(b,axiom,~p)."),
                Task::Inputs,
                &mut budget()
            ),
            Ok(Found::Exhausted { .. })
        ));
    }
    #[test]
    fn offset_cancellation_and_natural_zero_bound() {
        let x = Affine {
            base: Some(0),
            offset: 7,
        };
        let y = Affine {
            base: Some(1),
            offset: 7,
        };
        assert_eq!(
            equal(x, y),
            Expr::Equal(
                Affine {
                    base: Some(0),
                    offset: 0
                },
                Affine {
                    base: Some(1),
                    offset: 0
                }
            )
        );
        assert_eq!(
            equal(
                Affine {
                    base: Some(0),
                    offset: 1
                },
                Affine {
                    base: None,
                    offset: 0
                }
            ),
            Expr::Constant(false)
        );
        assert_eq!(
            equal(
                Affine {
                    base: Some(0),
                    offset: 0
                },
                Affine {
                    base: None,
                    offset: 0
                }
            ),
            Expr::Equal(
                Affine {
                    base: Some(0),
                    offset: 0
                },
                Affine {
                    base: None,
                    offset: 0
                }
            )
        );
    }
    #[test]
    fn unsupported_quantifiers_are_not_satisfiable_results() {
        assert_eq!(
            find(
                &load("fof(a,axiom,?[X]:p(X))."),
                Task::Single,
                &mut budget()
            )
            .unwrap_err(),
            Refusal::Unsupported
        );
    }
    #[test]
    fn goal_identity_and_quantifier_shadowing() {
        let problem = load(
            "fof(a,axiom,![X]:s(X)!=z).fof(g,conjecture,![X]:s(X)=z).fof(h,conjecture,![X]:s(X)=z).",
        );
        let Found::Candidate { text, .. } = find(&problem, Task::Goal(1), &mut budget()).unwrap()
        else {
            panic!("missing countermodel")
        };
        assert!(text.contains("task goal 0 2\n"));
        assert!(matches!(
            find(
                &load("fof(a,axiom,![X]:![X]:X=X)."),
                Task::Single,
                &mut budget()
            ),
            Ok(Found::Candidate { .. })
        ));
    }
    #[test]
    fn limits_stop_search_without_a_positive_claim() {
        let p = load("fof(a,axiom,p).");
        let mut zero = budget();
        zero.remaining = 0;
        assert_eq!(
            find(&p, Task::Single, &mut zero).unwrap_err(),
            Refusal::Work
        );
        let mut expired = budget();
        expired.deadline = Instant::now();
        assert_eq!(
            find(&p, Task::Single, &mut expired).unwrap_err(),
            Refusal::Deadline
        );
    }
    #[test]
    fn exact_offsets_do_not_wrap() {
        let model = Model {
            functions: vec![Function::Projection(0, u64::MAX), Function::Constant(1)],
            predicates: vec![],
        };
        let term = Term::App(0, vec![Term::App(1, vec![])]);
        assert_eq!(
            normalize(&model, &term, &mut budget(), 0),
            Err(Refusal::Arithmetic)
        );
    }
}
