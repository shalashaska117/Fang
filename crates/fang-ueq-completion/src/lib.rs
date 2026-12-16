// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Unit-equality completion certificates. Knuth-Bendix completion under a KBO with positive weights builds a
//! terminating rewrite system whose critical pairs are joinable; its normal forms are then a model of the input.
//! Nothing here is trusted: the independent Lean checker repeats the orientation, critical-pair and input checks.
#![forbid(unsafe_code)]

use fang_models::problem::{Formula, Problem, Role, Term};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};
use std::time::Instant;

pub mod cli;

pub const MAX_RULES: usize = 4096;
pub const MAX_TERM_NODES: usize = 4096;
pub const MAX_PENDING: usize = 4_000_000;
/// Term nodes held by pending equations at once, which bounds the producer's memory.
pub const MAX_PENDING_NODES: usize = 20_000_000;
pub const MAX_CERTIFICATE_BYTES: usize = 4 << 20;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Task {
    Single,
    Bundle,
    Inputs,
    Goal(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    Deadline,
    Work,
    /// A statement other than a closed equation or a ground disequation, or a goal other than an equation.
    Shape,
    Objects,
    Task,
    Unorientable,
    Rules,
    Size,
    /// The sides of a disequation or of the goal have the same normal form.
    Joined,
    /// The final critical-pair check failed (a completion defect).
    Unjoinable,
}

pub struct Budget {
    pub deadline: Instant,
    pub remaining: u64,
    ticks: u64,
}

impl Budget {
    pub fn new(deadline: Instant, remaining: u64) -> Self {
        Self {
            deadline,
            remaining,
            ticks: 0,
        }
    }

    fn tick(&mut self, amount: u64) -> Result<(), Refusal> {
        self.remaining = self.remaining.checked_sub(amount).ok_or(Refusal::Work)?;
        self.ticks += amount;
        if self.ticks >= 4096 {
            self.ticks = 0;
            if fang_models::cli_io::past(self.deadline) {
                return Err(Refusal::Deadline);
            }
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Default)]
pub struct Stats {
    pub rules: usize,
    pub symbols: usize,
    pub completion_ms: u128,
    pub check_ms: u128,
    /// Critical pairs (unifiable overlaps) of the final rule list.
    pub pairs: u64,
    /// The work the Lean checker spends on the certificate, counted by the mirror.
    pub checker_work: u64,
    pub bytes: usize,
}

fn size(term: &Term) -> usize {
    match term {
        Term::Var(_) => 1,
        Term::App(_, args) => 1 + args.iter().map(size).sum::<usize>(),
    }
}

fn rename(term: &Term, map: &dyn Fn(u32) -> u32) -> Term {
    match term {
        Term::Var(x) => Term::Var(map(*x)),
        Term::App(f, args) => Term::App(*f, args.iter().map(|a| rename(a, map)).collect()),
    }
}

fn count_vars(term: &Term, sign: i64, counts: &mut HashMap<u32, i64>) {
    match term {
        Term::Var(x) => *counts.entry(*x).or_insert(0) += sign,
        Term::App(_, args) => args.iter().for_each(|a| count_vars(a, sign, counts)),
    }
}

fn ground(term: &Term) -> bool {
    match term {
        Term::Var(_) => false,
        Term::App(_, args) => args.iter().all(ground),
    }
}

/// KBO with a weight and a rank per symbol (unlisted symbols weigh 1 and rank 0) and variables of weight 1. This is
/// the checker's open-term test, case for case.
pub struct Kbo {
    pub weight: Vec<u64>,
    pub rank: Vec<u64>,
}

impl Kbo {
    fn symbol_weight(&self, symbol: u32) -> u64 {
        self.weight.get(symbol as usize).copied().unwrap_or(1)
    }

    fn symbol_rank(&self, symbol: u32) -> u64 {
        self.rank.get(symbol as usize).copied().unwrap_or(0)
    }

    pub fn term_weight(&self, term: &Term) -> u64 {
        match term {
            Term::Var(_) => 1,
            Term::App(f, args) => {
                self.symbol_weight(*f) + args.iter().map(|a| self.term_weight(a)).sum::<u64>()
            }
        }
    }

    pub fn greater(&self, s: &Term, t: &Term) -> bool {
        let mut counts = HashMap::new();
        count_vars(s, 1, &mut counts);
        count_vars(t, -1, &mut counts);
        if counts.values().any(|&count| count < 0) {
            return false;
        }
        let (ws, wt) = (self.term_weight(s), self.term_weight(t));
        if ws != wt {
            return ws > wt;
        }
        match (s, t) {
            (Term::App(f, ss), Term::App(g, ts)) => {
                if f != g {
                    return self.symbol_rank(*f) > self.symbol_rank(*g);
                }
                match ss.iter().zip(ts).find(|(a, b)| a != b) {
                    Some((a, b)) => self.greater(a, b),
                    None => false,
                }
            }
            _ => false,
        }
    }
}

/// A unifier in triangular form.
type Bindings = HashMap<u32, Term>;

fn walk<'a>(mut term: &'a Term, sigma: &'a Bindings) -> &'a Term {
    while let Term::Var(x) = term {
        match sigma.get(x) {
            Some(bound) => term = bound,
            None => break,
        }
    }
    term
}

fn occurs(x: u32, term: &Term, sigma: &Bindings) -> bool {
    match walk(term, sigma) {
        Term::Var(y) => *y == x,
        Term::App(_, args) => args.iter().any(|a| occurs(x, a, sigma)),
    }
}

fn apply(term: &Term, sigma: &Bindings) -> Term {
    match walk(term, sigma) {
        Term::Var(x) => Term::Var(*x),
        Term::App(f, args) => Term::App(*f, args.iter().map(|a| apply(a, sigma)).collect()),
    }
}

fn unify(a: &Term, b: &Term, budget: &mut Budget) -> Result<Option<Bindings>, Refusal> {
    let mut sigma = Bindings::new();
    let mut stack = vec![(a.clone(), b.clone())];
    while let Some((s, t)) = stack.pop() {
        budget.tick(1)?;
        let s = walk(&s, &sigma).clone();
        let t = walk(&t, &sigma).clone();
        match (s, t) {
            (Term::Var(x), Term::Var(y)) if x == y => {}
            (Term::Var(x), other) | (other, Term::Var(x)) => {
                if occurs(x, &other, &sigma) {
                    return Ok(None);
                }
                sigma.insert(x, other);
            }
            (Term::App(f, ss), Term::App(g, ts)) => {
                if f != g || ss.len() != ts.len() {
                    return Ok(None);
                }
                stack.extend(ss.into_iter().zip(ts));
            }
        }
    }
    Ok(Some(sigma))
}

/// Matching of a rule side whose variables are 0..n against an arbitrary term.
fn matches<'a>(pattern: &Term, term: &'a Term, binds: &mut [Option<&'a Term>]) -> bool {
    match pattern {
        Term::Var(x) => match binds[*x as usize] {
            Some(bound) => bound == term,
            None => {
                binds[*x as usize] = Some(term);
                true
            }
        },
        Term::App(f, ps) => match term {
            Term::App(g, ts) if f == g && ps.len() == ts.len() => {
                ps.iter().zip(ts).all(|(p, t)| matches(p, t, binds))
            }
            _ => false,
        },
    }
}

fn instantiate(term: &Term, binds: &[Option<&Term>]) -> Term {
    match term {
        Term::Var(x) => binds[*x as usize].cloned().unwrap_or(Term::Var(*x)),
        Term::App(f, args) => Term::App(*f, args.iter().map(|a| instantiate(a, binds)).collect()),
    }
}

/// Variables renumbered 0..n in order of first occurrence in the left side.
fn canonical(lhs: &Term, rhs: &Term) -> (Term, Term, usize) {
    fn collect(term: &Term, order: &mut Vec<u32>) {
        match term {
            Term::Var(x) => {
                if !order.contains(x) {
                    order.push(*x);
                }
            }
            Term::App(_, args) => args.iter().for_each(|a| collect(a, order)),
        }
    }
    let mut order = Vec::new();
    collect(lhs, &mut order);
    collect(rhs, &mut order);
    let map = |x: u32| order.iter().position(|y| *y == x).unwrap_or(0) as u32;
    (rename(lhs, &map), rename(rhs, &map), order.len())
}

pub struct Rule {
    pub lhs: Term,
    pub rhs: Term,
    vars: usize,
}

#[derive(Default)]
pub struct System {
    pub rules: Vec<Rule>,
    alive: Vec<bool>,
    by_head: HashMap<u32, Vec<usize>>,
}

fn head(term: &Term) -> Option<u32> {
    match term {
        Term::App(f, _) => Some(*f),
        Term::Var(_) => None,
    }
}

impl System {
    fn add(&mut self, lhs: Term, rhs: Term) -> usize {
        let (lhs, rhs, vars) = canonical(&lhs, &rhs);
        let index = self.rules.len();
        if let Some(f) = head(&lhs) {
            self.by_head.entry(f).or_default().push(index);
        }
        self.rules.push(Rule { lhs, rhs, vars });
        self.alive.push(true);
        index
    }

    pub fn live(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.rules.len()).filter(|&i| self.alive[i])
    }

    fn rewrite_root(
        &self,
        term: &Term,
        only: Option<usize>,
        budget: &mut Budget,
    ) -> Result<Option<Term>, Refusal> {
        let Some(f) = head(term) else { return Ok(None) };
        let Some(candidates) = self.by_head.get(&f) else {
            return Ok(None);
        };
        for &index in candidates {
            if !self.alive[index] || only.is_some_and(|o| o != index) {
                continue;
            }
            budget.tick(1)?;
            let rule = &self.rules[index];
            let mut binds = vec![None; rule.vars];
            if matches(&rule.lhs, term, &mut binds) {
                return Ok(Some(instantiate(&rule.rhs, &binds)));
            }
        }
        Ok(None)
    }

    /// Innermost normalization; `steps` counts rewrite steps.
    pub fn normalize(
        &self,
        term: &Term,
        steps: &mut u64,
        budget: &mut Budget,
    ) -> Result<Term, Refusal> {
        match term {
            Term::Var(_) => Ok(term.clone()),
            Term::App(f, args) => {
                let args = args
                    .iter()
                    .map(|a| self.normalize(a, steps, budget))
                    .collect::<Result<Vec<_>, _>>()?;
                let term = Term::App(*f, args);
                match self.rewrite_root(&term, None, budget)? {
                    Some(next) => {
                        *steps += 1;
                        if size(&next) > MAX_TERM_NODES {
                            return Err(Refusal::Size);
                        }
                        self.normalize(&next, steps, budget)
                    }
                    None => Ok(term),
                }
            }
        }
    }

    fn reducible_by(&self, rule: usize, term: &Term, budget: &mut Budget) -> Result<bool, Refusal> {
        if self.rewrite_root(term, Some(rule), budget)?.is_some() {
            return Ok(true);
        }
        if let Term::App(_, args) = term {
            for arg in args {
                if self.reducible_by(rule, arg, budget)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
}

fn positions(term: &Term, path: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
    if let Term::App(_, args) = term {
        out.push(path.clone());
        for (index, arg) in args.iter().enumerate() {
            path.push(index);
            positions(arg, path, out);
            path.pop();
        }
    }
}

fn at<'a>(term: &'a Term, path: &[usize]) -> &'a Term {
    match (term, path.split_first()) {
        (Term::App(_, args), Some((first, rest))) => at(&args[*first], rest),
        _ => term,
    }
}

fn replace(term: &Term, path: &[usize], new: &Term) -> Term {
    match (term, path.split_first()) {
        (Term::App(f, args), Some((first, rest))) => {
            let mut args = args.clone();
            args[*first] = replace(&args[*first], rest, new);
            Term::App(*f, args)
        }
        _ => new.clone(),
    }
}

/// Critical pairs, overlap positions tried and unifications run.
type Overlaps = (Vec<(Term, Term)>, u64, u64);

/// Critical pairs from overlapping the left side of `inner` into the non-variable positions of the left side of
/// `outer`; the root overlap of a rule with itself is skipped when `skip_trivial`. Returns (pairs, attempts,
/// unifications).
fn critical_pairs(
    system: &System,
    outer: usize,
    inner: usize,
    skip_trivial: bool,
    budget: &mut Budget,
) -> Result<Overlaps, Refusal> {
    let a = &system.rules[outer];
    let b = &system.rules[inner];
    let l1 = rename(&a.lhs, &|x| 2 * x);
    let r1 = rename(&a.rhs, &|x| 2 * x);
    let l2 = rename(&b.lhs, &|x| 2 * x + 1);
    let r2 = rename(&b.rhs, &|x| 2 * x + 1);
    let mut paths = Vec::new();
    positions(&l1, &mut Vec::new(), &mut paths);
    let mut pairs = Vec::new();
    let mut unifications = 0;
    for path in &paths {
        if skip_trivial && outer == inner && path.is_empty() {
            continue;
        }
        let sub = at(&l1, path);
        if head(sub) != head(&l2) {
            continue;
        }
        unifications += 1;
        if let Some(sigma) = unify(sub, &l2, budget)? {
            pairs.push((apply(&replace(&l1, path, &r2), &sigma), apply(&r1, &sigma)));
        }
    }
    Ok((pairs, paths.len() as u64, unifications))
}

struct Pending {
    queue: BinaryHeap<Reverse<(usize, usize)>>,
    store: Vec<Option<(Term, Term)>>,
    nodes: usize,
}

impl Pending {
    fn push(&mut self, pair: (Term, Term)) -> Result<(), Refusal> {
        if self.store.len() >= MAX_PENDING {
            return Err(Refusal::Rules);
        }
        let weight = size(&pair.0) + size(&pair.1);
        self.nodes += weight;
        if self.nodes > MAX_PENDING_NODES {
            return Err(Refusal::Rules);
        }
        self.queue.push(Reverse((weight, self.store.len())));
        self.store.push(Some(pair));
        Ok(())
    }

    fn pop(&mut self) -> Option<(Term, Term)> {
        let Reverse((weight, index)) = self.queue.pop()?;
        self.nodes -= weight;
        self.store[index].take()
    }
}

/// Huet-style completion: smallest pending equation first, orientation by `kbo`, collapse and compose against the
/// new rule, critical pairs of the new rule with every live rule. It stops with `Joined` as soon as the sides of a
/// disequation share a normal form, since no certificate can exist then.
pub fn complete(
    equations: &[(Term, Term)],
    disequations: &[(Term, Term)],
    kbo: &Kbo,
    budget: &mut Budget,
) -> Result<System, Refusal> {
    let mut system = System::default();
    let mut pending = Pending {
        queue: BinaryHeap::new(),
        store: Vec::new(),
        nodes: 0,
    };
    for pair in equations {
        pending.push(pair.clone())?;
    }
    let mut steps = 0;
    while let Some((s, t)) = pending.pop() {
        let s = system.normalize(&s, &mut steps, budget)?;
        let t = system.normalize(&t, &mut steps, budget)?;
        if s == t {
            continue;
        }
        let (lhs, rhs) = if kbo.greater(&s, &t) {
            (s, t)
        } else if kbo.greater(&t, &s) {
            (t, s)
        } else {
            return Err(Refusal::Unorientable);
        };
        if system.live().count() >= MAX_RULES {
            return Err(Refusal::Rules);
        }
        let new = system.add(lhs, rhs);
        for (l, r) in disequations {
            if system.normalize(l, &mut steps, budget)?
                == system.normalize(r, &mut steps, budget)?
            {
                return Err(Refusal::Joined);
            }
        }
        let others: Vec<usize> = system.live().filter(|&i| i != new).collect();
        for index in others {
            let lhs = system.rules[index].lhs.clone();
            if system.reducible_by(new, &lhs, budget)? {
                system.alive[index] = false;
                pending.push((lhs, system.rules[index].rhs.clone()))?;
            } else {
                let rhs = system.normalize(&system.rules[index].rhs, &mut steps, budget)?;
                system.rules[index].rhs = rhs;
            }
        }
        let live: Vec<usize> = system.live().collect();
        for index in live {
            for (outer, inner) in [(new, index), (index, new)] {
                if outer == inner && index != new {
                    continue;
                }
                let (pairs, _, _) = critical_pairs(&system, outer, inner, true, budget)?;
                for pair in pairs {
                    pending.push(pair)?;
                }
                if index == new {
                    break;
                }
            }
        }
    }
    Ok(system)
}

/// Strip the universal closure.
fn matrix(mut formula: &Formula) -> &Formula {
    while let Formula::Forall(_, body) = formula {
        formula = body;
    }
    formula
}

enum Shape<'a> {
    Equation(&'a Term, &'a Term),
    Disequation(&'a Term, &'a Term),
}

fn shape(formula: &Formula) -> Result<Shape<'_>, Refusal> {
    match matrix(formula) {
        Formula::Equal(l, r) => Ok(Shape::Equation(l, r)),
        Formula::Not(body) => match body.as_ref() {
            Formula::Equal(l, r) if ground(l) && ground(r) => Ok(Shape::Disequation(l, r)),
            _ => Err(Refusal::Shape),
        },
        _ => Err(Refusal::Shape),
    }
}

/// The goal's variables replaced by fresh constants (one per variable), as the checker does.
fn witness(term: &Term, first_fresh: u32) -> Term {
    rename_vars_to_constants(term, first_fresh)
}

fn rename_vars_to_constants(term: &Term, first_fresh: u32) -> Term {
    match term {
        Term::Var(x) => Term::App(first_fresh + x, Vec::new()),
        Term::App(f, args) => Term::App(
            *f,
            args.iter()
                .map(|a| rename_vars_to_constants(a, first_fresh))
                .collect(),
        ),
    }
}

/// The statements that must hold, the goal that must fail and the certificate's task line.
type Parts<'a> = (Vec<&'a Formula>, Option<&'a Formula>, String);

/// Which statements must hold and which goal must fail.
fn task_parts(problem: &Problem, task: Task) -> Result<Parts<'_>, Refusal> {
    let goals: Vec<_> = problem
        .statements
        .iter()
        .filter(|s| s.role == Role::Goal)
        .collect();
    match task {
        Task::Goal(index) => {
            let goal = goals.get(index).ok_or(Refusal::Task)?;
            let premises = problem
                .statements
                .iter()
                .filter(|s| s.role == Role::Premise)
                .map(|s| &s.formula)
                .collect();
            Ok((
                premises,
                Some(&goal.formula),
                format!("goal {} {}", goal.item.0, goal.item.1),
            ))
        }
        _ if !goals.is_empty() => Err(Refusal::Task),
        _ => {
            let tag = match task {
                Task::Single => "single",
                Task::Bundle => "bundle",
                _ => "inputs",
            };
            Ok((
                problem.statements.iter().map(|s| &s.formula).collect(),
                None,
                tag.to_string(),
            ))
        }
    }
}

fn hex(name: &str) -> String {
    name.bytes().map(|byte| format!("{byte:02x}")).collect()
}

fn write_term(term: &Term, table: &HashMap<u32, usize>, out: &mut String) {
    match term {
        Term::Var(x) => out.push_str(&format!(" x{x}")),
        Term::App(f, args) => {
            out.push_str(&format!(" s{}", table[f]));
            args.iter().for_each(|a| write_term(a, table, out));
        }
    }
}

fn symbols(term: &Term, out: &mut Vec<u32>) {
    if let Term::App(f, args) = term {
        if !out.contains(f) {
            out.push(*f);
        }
        args.iter().for_each(|a| symbols(a, out));
    }
}

/// Fang's arity precedence: greater arity is greater, then more frequent, then the larger number.
pub fn arity_precedence(problem: &Problem) -> Kbo {
    let mut counts = vec![0u64; problem.functions.len()];
    fn count(term: &Term, counts: &mut [u64]) {
        if let Term::App(f, args) = term {
            if let Some(slot) = counts.get_mut(*f as usize) {
                *slot += 1;
            }
            args.iter().for_each(|a| count(a, counts));
        }
    }
    fn walk_formula(formula: &Formula, counts: &mut [u64]) {
        match formula {
            Formula::Atom(_, args) => args.iter().for_each(|a| count(a, counts)),
            Formula::Equal(l, r) => {
                count(l, counts);
                count(r, counts);
            }
            Formula::Constant(_) => {}
            Formula::Not(b) | Formula::Forall(_, b) | Formula::Exists(_, b) => {
                walk_formula(b, counts)
            }
            Formula::And(l, r) | Formula::Or(l, r) | Formula::Implies(l, r) => {
                walk_formula(l, counts);
                walk_formula(r, counts);
            }
        }
    }
    for statement in &problem.statements {
        walk_formula(&statement.formula, &mut counts);
    }
    let mut order: Vec<usize> = (0..problem.functions.len()).collect();
    order.sort_by_key(|&f| (problem.functions[f].arity, counts[f], f));
    let mut rank = vec![0; problem.functions.len()];
    for (position, f) in order.into_iter().enumerate() {
        rank[f] = position as u64 + 1;
    }
    Kbo {
        weight: vec![1; problem.functions.len()],
        rank,
    }
}

/// The checker's work cap (`maximumWork` in `UeqCheck.lean`) and its fuel for one unification (`unifyFuel`).
pub const CHECKER_WORK: u64 = 10_354_878;
pub const UNIFY_FUEL: u64 = 100_000;

/// The Lean checker's algorithm on the final rule list, unit for unit: the same normalization strategy and rule
/// order, the same unification steps, the same enumeration of overlaps and the same irreducibility test, each
/// charged as `UeqCheck.lean` charges it. A certificate whose count stays within the cap fits the checker's budget.
struct Mirror<'a> {
    rules: &'a [(Term, Term, usize)],
    by_head: HashMap<(u32, usize), Vec<usize>>,
    used: u64,
    cap: u64,
    pairs: u64,
}

fn quick_clash(a: &Term, b: &Term) -> bool {
    match (a, b) {
        (Term::App(f, xs), Term::App(g, ys)) => !(f == g && xs.len() == ys.len()),
        _ => false,
    }
}

fn substitute(term: &Term, x: u32, value: &Term) -> Term {
    match term {
        Term::Var(y) if *y == x => value.clone(),
        Term::Var(_) => term.clone(),
        Term::App(f, args) => Term::App(*f, args.iter().map(|a| substitute(a, x, value)).collect()),
    }
}

fn plain_occurs(x: u32, term: &Term) -> bool {
    match term {
        Term::Var(y) => *y == x,
        Term::App(_, args) => args.iter().any(|a| plain_occurs(x, a)),
    }
}

impl<'a> Mirror<'a> {
    fn new(rules: &'a [(Term, Term, usize)], cap: u64) -> Self {
        let mut by_head: HashMap<(u32, usize), Vec<usize>> = HashMap::new();
        for (index, (lhs, _, _)) in rules.iter().enumerate() {
            if let Term::App(f, args) = lhs {
                by_head.entry((*f, args.len())).or_default().push(index);
            }
        }
        Self {
            rules,
            by_head,
            used: 0,
            cap,
            pairs: 0,
        }
    }

    fn charge(&mut self, amount: u64) -> Result<(), Refusal> {
        self.used += amount;
        if self.used > self.cap {
            Err(Refusal::Work)
        } else {
            Ok(())
        }
    }

    /// `norm`: one unit per call and per argument-list cell, one per rule tried at the root.
    fn norm(&mut self, term: &Term) -> Result<Term, Refusal> {
        self.charge(1)?;
        let Term::App(f, args) = term else {
            return Ok(term.clone());
        };
        let mut normal = Vec::with_capacity(args.len());
        for arg in args {
            self.charge(1)?;
            normal.push(self.norm(arg)?);
        }
        self.charge(1)?;
        let term = Term::App(*f, normal);
        let mut tries = 0;
        let mut next = None;
        if let Some(candidates) = self.by_head.get(&(*f, args.len())) {
            for &index in candidates {
                tries += 1;
                let (lhs, rhs, vars) = &self.rules[index];
                let mut binds = vec![None; *vars];
                if matches(lhs, &term, &mut binds) {
                    next = Some(instantiate(rhs, &binds));
                    break;
                }
            }
        }
        self.charge(tries)?;
        match next {
            Some(next) => self.norm(&next),
            None => Ok(term),
        }
    }

    /// `solve` with eager substitution, front of the list first; the count is its number of calls.
    fn unify(&mut self, s: &Term, t: &Term) -> Result<Option<HashMap<u32, Term>>, Refusal> {
        let mut pending = std::collections::VecDeque::from([(s.clone(), t.clone())]);
        let mut mu: HashMap<u32, Term> = HashMap::new();
        let mut calls = 0;
        let result = loop {
            calls += 1;
            if calls > UNIFY_FUEL {
                return Err(Refusal::Work);
            }
            let Some((s, t)) = pending.pop_front() else {
                break Some(mu);
            };
            if s == t {
                continue;
            }
            let (x, u) = match (s, t) {
                (Term::Var(x), u) | (u, Term::Var(x)) => (x, u),
                (Term::App(f, ss), Term::App(g, ts)) => {
                    if f == g && ss.len() == ts.len() {
                        for pair in ss.into_iter().zip(ts).rev() {
                            pending.push_front(pair);
                        }
                        continue;
                    }
                    break None;
                }
            };
            if plain_occurs(x, &u) {
                break None;
            }
            for pair in pending.iter_mut() {
                *pair = (substitute(&pair.0, x, &u), substitute(&pair.1, x, &u));
            }
            for value in mu.values_mut() {
                *value = substitute(value, x, &u);
            }
            mu.insert(x, u);
        };
        self.charge(calls)?;
        Ok(result)
    }

    fn joins(&mut self, a: &Term, b: &Term) -> Result<bool, Refusal> {
        let a = self.norm(a)?;
        let b = self.norm(b)?;
        Ok(a == b)
    }

    /// `pairsCheck`: every rule, every non-variable position of its renamed left side, every rule.
    fn pairs(&mut self) -> Result<(), Refusal> {
        let renamed: Vec<(Term, Term)> = self
            .rules
            .iter()
            .map(|(l, r, _)| (rename(l, &|x| 2 * x + 1), rename(r, &|x| 2 * x + 1)))
            .collect();
        for (lhs, rhs, _) in self.rules {
            let l1 = rename(lhs, &|x| 2 * x);
            let r1 = rename(rhs, &|x| 2 * x);
            let mut paths = Vec::new();
            positions(&l1, &mut Vec::new(), &mut paths);
            for path in &paths {
                let sub = at(&l1, path);
                for (l2, r2) in &renamed {
                    if quick_clash(sub, l2) {
                        self.charge(1)?;
                        continue;
                    }
                    if let Some(mu) = self.unify(sub, l2)? {
                        self.pairs += 1;
                        let apply_mu = |term: &Term| {
                            let mut term = term.clone();
                            for (x, value) in &mu {
                                term = substitute(&term, *x, value);
                            }
                            term
                        };
                        let left = apply_mu(&replace(&l1, path, r2));
                        let right = apply_mu(&r1);
                        if !self.joins(&left, &right)? {
                            return Err(Refusal::Unjoinable);
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// `irreducibleCheck`: every position of the ground term against every rule, in certificate order.
    fn irreducible(&mut self, term: &Term) -> Result<bool, Refusal> {
        let mut paths = Vec::new();
        positions(term, &mut Vec::new(), &mut paths);
        for path in &paths {
            let sub = at(term, path);
            for index in 0..self.rules.len() {
                let lhs = &self.rules[index].0;
                if quick_clash(sub, lhs) {
                    self.charge(1)?;
                } else if self.unify(sub, lhs)?.is_some() {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// `apartCheck`: both normal forms, different and irreducible.
    fn apart(&mut self, l: &Term, r: &Term) -> Result<bool, Refusal> {
        let u = self.norm(l)?;
        let v = self.norm(r)?;
        Ok(u != v && self.irreducible(&u)? && self.irreducible(&v)?)
    }
}
/// Complete, check as the checker would, and write the certificate.
pub fn certificate(
    problem: &Problem,
    task: Task,
    budget: &mut Budget,
    checker_cap: u64,
) -> Result<(String, Stats), Refusal> {
    if !problem.objects.is_empty() {
        return Err(Refusal::Objects);
    }
    let (holds, goal, tag) = task_parts(problem, task)?;
    let mut equations = Vec::new();
    let mut disequations = Vec::new();
    for formula in holds {
        match shape(formula)? {
            Shape::Equation(l, r) => equations.push((l.clone(), r.clone())),
            Shape::Disequation(l, r) => disequations.push((l.clone(), r.clone())),
        }
    }
    if let Some(goal) = goal {
        match matrix(goal) {
            Formula::Equal(l, r) => {
                let fresh = problem.functions.len() as u32;
                disequations.push((witness(l, fresh), witness(r, fresh)));
            }
            _ => return Err(Refusal::Shape),
        }
    }
    let kbo = arity_precedence(problem);
    let mut stats = Stats::default();
    let started = Instant::now();
    let system = complete(&equations, &disequations, &kbo, budget)?;
    stats.completion_ms = started.elapsed().as_millis();
    let checking = Instant::now();
    let live: Vec<usize> = system.live().collect();
    let mut final_rules = Vec::with_capacity(live.len());
    for &index in &live {
        let rule = &system.rules[index];
        if !kbo.greater(&rule.lhs, &rule.rhs) {
            return Err(Refusal::Unorientable);
        }
        final_rules.push((rule.lhs.clone(), rule.rhs.clone(), rule.vars));
    }
    let mut mirror = Mirror::new(&final_rules, checker_cap);
    mirror.pairs()?;
    for (l, r) in &equations {
        if !mirror.joins(l, r)? {
            return Err(Refusal::Unjoinable);
        }
    }
    for (l, r) in &disequations {
        if !mirror.apart(l, r)? {
            return Err(Refusal::Joined);
        }
    }
    stats.pairs = mirror.pairs;
    stats.checker_work = mirror.used;
    stats.check_ms = checking.elapsed().as_millis();
    let mut used = Vec::new();
    for &index in &live {
        symbols(&system.rules[index].lhs, &mut used);
        symbols(&system.rules[index].rhs, &mut used);
    }
    let mut text = format!("fang-ueq-completion 1\ntask {tag}\n");
    let mut table = HashMap::new();
    for (position, &f) in used.iter().enumerate() {
        let symbol = problem.functions.get(f as usize).ok_or(Refusal::Shape)?;
        table.insert(f, position);
        text.push_str(&format!(
            "symbol {} {} {} {}\n",
            hex(&symbol.name),
            symbol.arity,
            kbo.symbol_weight(f),
            kbo.symbol_rank(f)
        ));
    }
    for &index in &live {
        text.push_str("rule");
        write_term(&system.rules[index].lhs, &table, &mut text);
        write_term(&system.rules[index].rhs, &table, &mut text);
        text.push('\n');
    }
    text.push_str("end\n");
    if text.len() > MAX_CERTIFICATE_BYTES {
        return Err(Refusal::Size);
    }
    stats.rules = live.len();
    stats.symbols = used.len();
    stats.bytes = text.len();
    Ok((text, stats))
}

#[cfg(test)]
mod tests {
    use super::*;
    use fang_tptp_coverage_candidate::Root;
    use std::time::Duration;

    fn run(text: &str, task: Task) -> Result<(String, Stats), Refusal> {
        let problem =
            fang_models::problem::load(vec![(Root::Base, "t.p".into(), text.as_bytes().to_vec())])
                .expect("input");
        let mut budget = Budget::new(Instant::now() + Duration::from_secs(10), 10_000_000);
        certificate(&problem, task, &mut budget, CHECKER_WORK)
    }

    #[test]
    fn completion_adds_the_missing_critical_pair() {
        let text = "cnf(a,axiom,f(g(X)) = a).\ncnf(b,axiom,g(b) = c).\ncnf(d,axiom,a != b).\n";
        let (certificate, stats) = run(text, Task::Single).expect("certificate");
        assert_eq!(stats.rules, 3, "{certificate}");
        assert!(certificate.starts_with("fang-ueq-completion 1\ntask single\n"));
        assert!(stats.pairs >= 1);
    }

    #[test]
    fn checker_work_above_the_cap_is_refused() {
        let text = "cnf(a,axiom,f(g(X)) = a).
cnf(b,axiom,g(b) = c).
cnf(d,axiom,a != b).
";
        let (_, stats) = run(text, Task::Single).expect("certificate");
        let problem =
            fang_models::problem::load(vec![(Root::Base, "t.p".into(), text.as_bytes().to_vec())])
                .expect("input");
        let mut budget = Budget::new(Instant::now() + Duration::from_secs(10), 10_000_000);
        let capped = certificate(&problem, Task::Single, &mut budget, stats.checker_work - 1);
        assert_eq!(capped.err(), Some(Refusal::Work));
        let mut budget = Budget::new(Instant::now() + Duration::from_secs(10), 10_000_000);
        assert!(certificate(&problem, Task::Single, &mut budget, stats.checker_work).is_ok());
    }

    #[test]
    fn commutativity_is_refused() {
        let text = "cnf(a,axiom,f(X,Y) = f(Y,X)).\ncnf(d,axiom,a != b).\n";
        assert_eq!(run(text, Task::Single).err(), Some(Refusal::Unorientable));
    }

    #[test]
    fn joined_disequation_is_refused() {
        let text = "cnf(a,axiom,f(X) = X).\ncnf(d,axiom,f(a) != a).\n";
        assert_eq!(run(text, Task::Single).err(), Some(Refusal::Joined));
    }

    #[test]
    fn non_ground_disequation_and_predicates_are_refused() {
        assert_eq!(
            run("cnf(d,axiom,f(X) != X).\n", Task::Single).err(),
            Some(Refusal::Shape)
        );
        assert_eq!(
            run("cnf(d,axiom,p(a)).\n", Task::Single).err(),
            Some(Refusal::Shape)
        );
    }

    #[test]
    fn goal_countermodel_uses_witness_constants() {
        let text = "fof(a,axiom,![X]: f(f(X)) = X).\nfof(g,conjecture,![X]: f(X) = X).\n";
        let (certificate, _) = run(text, Task::Goal(0)).expect("certificate");
        assert!(certificate.contains("task goal 0 1\n"), "{certificate}");
        let text = "fof(a,axiom,![X]: f(X) = X).\nfof(g,conjecture,![X]: f(f(X)) = X).\n";
        assert_eq!(run(text, Task::Goal(0)).err(), Some(Refusal::Joined));
    }
}
