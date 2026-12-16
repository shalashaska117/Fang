// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Ground inputs with function symbols of positive arity: a lazy Ackermann reduction.
//!
//! Every distinct ground term becomes an abstract element. The SAT side sees equality and
//! predicate atoms over term IDs. Functional consistency enters as lemmas, each valid in every
//! interpretation with equality: some are added before the search (congruence through the
//! constants, and functionality), the others when a candidate assignment violates congruence.
//! Nothing here is trusted. A refutation is expanded into the existing EPR certificate over the
//! original clauses: every lemma used is derived from reflexivity, hypothesis and predicate
//! witnesses by paramodulation and factoring, which the existing checker replays. An assignment
//! gives a finite interpretation of the original signature (`classes`), which the model checker
//! evaluates on the original input.
use crate::{GroundAtom, GroundClause, Refusal, proof, rup, theory};
use fang::syntax::Term;
use fang_equality_inference_core::{Atom, Clause};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::time::{Duration, Instant};

/// Bounds of the reduction.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Distinct ground terms, constants included.
    pub terms: usize,
    /// Nesting depth of an input term. Rewriting inside a term of this depth with another of
    /// this depth stays within the certificate parser's term depth of 64.
    pub depth: usize,
    /// Atoms of the input and of the lemmas added before the search.
    pub atoms: usize,
    pub literals: usize,
    /// Lemmas added before the search.
    pub eager: usize,
    pub operations: usize,
    pub deadline: Option<Instant>,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            terms: 4096,
            depth: 24,
            atoms: 100_000,
            literals: 1_000_000,
            eager: 50_000,
            operations: 10_000_000,
            deadline: None,
        }
    }
}

/// The certificate parser reads at most 1024 witnesses; a certificate needing more is refused.
const WITNESSES: usize = 1024;
const CLAUSE_LITERALS: usize = 256;
const RECURSION: usize = 256;
/// Up to this many nested congruences the search explains by shortest paths.
const SHORT_DEPTH: usize = 4;
/// Operations of the congruence checks over a whole search; the deadline normally ends it first.
const THEORY_OPERATIONS: usize = 400_000_000;

/// A hash-consed ground term: a function symbol of the prepared problem and argument term IDs,
/// each smaller than the term's own ID.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroundTerm {
    pub symbol: u32,
    pub arguments: Vec<u32>,
}

/// The reduced problem. Atom arguments are term IDs; equality is predicate `u32::MAX`. The
/// first `input_atoms` atoms occur in the input; the others only in `lemmas`. Every clause is
/// one input clause, its literals encoded as in `GroundClause`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reduction {
    pub terms: Vec<GroundTerm>,
    pub atoms: Vec<GroundAtom>,
    pub input_atoms: usize,
    pub clauses: Vec<GroundClause>,
    /// Lemmas added before the search: congruence through the constants, then functionality.
    pub lemmas: Vec<theory::Lemma>,
    pub tautologies: usize,
}

struct Builder<'a> {
    functions: &'a [usize],
    limits: &'a Limits,
    terms: Vec<GroundTerm>,
    term_ids: BTreeMap<(u32, Vec<u32>), u32>,
    atoms: Vec<GroundAtom>,
    atom_ids: BTreeMap<GroundAtom, u32>,
    operations: usize,
}
impl Builder<'_> {
    fn tick(&mut self) -> Result<(), Refusal> {
        if self.operations >= self.limits.operations {
            return Err(Refusal::Resource("reduction operations"));
        }
        self.operations += 1;
        if self.operations.is_multiple_of(256)
            && self.limits.deadline.is_some_and(fang_models::cli_io::past)
        {
            return Err(Refusal::Resource("deadline"));
        }
        Ok(())
    }
    fn intern(&mut self, term: &Term, depth: usize) -> Result<u32, Refusal> {
        self.tick()?;
        let Term::Fun(symbol, arguments) = term else {
            return Err(Refusal::Unsupported("positive-arity function"));
        };
        if self.functions.get(*symbol as usize) != Some(&arguments.len()) {
            return Err(Refusal::Invalid("function signature"));
        }
        if depth >= self.limits.depth {
            return Err(Refusal::Resource("term depth"));
        }
        let mut ids = Vec::with_capacity(arguments.len());
        for argument in arguments {
            ids.push(self.intern(argument, depth + 1)?);
        }
        let key = (*symbol, ids);
        if let Some(&id) = self.term_ids.get(&key) {
            return Ok(id);
        }
        if self.terms.len() >= self.limits.terms {
            return Err(Refusal::Resource("terms"));
        }
        let id = self.terms.len() as u32;
        self.terms.push(GroundTerm {
            symbol: key.0,
            arguments: key.1.clone(),
        });
        self.term_ids.insert(key, id);
        Ok(id)
    }
    fn atom(&mut self, atom: GroundAtom) -> Result<u32, Refusal> {
        if let Some(&id) = self.atom_ids.get(&atom) {
            return Ok(id);
        }
        if self.atoms.len() >= self.limits.atoms || self.atoms.len() > (u32::MAX / 2) as usize {
            return Err(Refusal::Resource("atoms"));
        }
        let id = self.atoms.len() as u32;
        self.atoms.push(atom.clone());
        self.atom_ids.insert(atom, id);
        Ok(id)
    }
    /// An equality atom between `a` and `b` in either orientation, created as `a = b`.
    fn equality(&mut self, a: u32, b: u32) -> Result<u32, Refusal> {
        self.tick()?;
        if let Some(&id) = self.atom_ids.get(&equal(b, a)) {
            return Ok(id);
        }
        self.atom(equal(a, b))
    }
}

/// Reduces variable-free clauses to atoms over term IDs. A variable anywhere refuses: with a
/// function of positive arity the Herbrand universe is infinite, so such inputs are not EPR.
pub fn reduce(
    clauses: &[Clause],
    functions: &[usize],
    predicates: &[usize],
    limits: &Limits,
) -> Result<Reduction, Refusal> {
    if limits.deadline.is_some_and(fang_models::cli_io::past) {
        return Err(Refusal::Resource("deadline"));
    }
    if functions.len() >= u32::MAX as usize {
        return Err(Refusal::Resource("functions"));
    }
    let mut builder = Builder {
        functions,
        limits,
        terms: vec![],
        term_ids: BTreeMap::new(),
        atoms: vec![],
        atom_ids: BTreeMap::new(),
        operations: 0,
    };
    let mut output = vec![];
    let mut tautologies = 0;
    let mut stored = 0usize;
    for (input, clause) in clauses.iter().enumerate() {
        let mut literals = Vec::with_capacity(clause.len());
        for literal in clause {
            builder.tick()?;
            let atom = match &literal.atom {
                Atom::Predicate(predicate, args) => {
                    if *predicate == u32::MAX
                        || predicates.get(*predicate as usize) != Some(&args.len())
                    {
                        return Err(Refusal::Invalid("predicate signature"));
                    }
                    let mut arguments = Vec::with_capacity(args.len());
                    for argument in args {
                        arguments.push(builder.intern(argument, 0)?);
                    }
                    GroundAtom {
                        predicate: *predicate,
                        arguments,
                    }
                }
                Atom::Equal(left, right) => {
                    equal(builder.intern(left, 0)?, builder.intern(right, 0)?)
                }
            };
            let id = builder.atom(atom)?;
            literals.push(2 * id + u32::from(!literal.positive));
        }
        literals.sort_unstable();
        literals.dedup();
        if literals.windows(2).any(|pair| pair[0] ^ 1 == pair[1]) {
            tautologies += 1;
            continue;
        }
        stored = stored
            .checked_add(literals.len())
            .filter(|&count| count <= limits.literals)
            .ok_or(Refusal::Resource("literals"))?;
        output.push(GroundClause {
            input,
            assignment: vec![],
            literals,
        });
    }
    let input_atoms = builder.atoms.len();
    let lemmas = domain(&mut builder, stored)?;
    if limits.deadline.is_some_and(fang_models::cli_io::past) {
        return Err(Refusal::Resource("deadline"));
    }
    Ok(Reduction {
        terms: builder.terms,
        atoms: builder.atoms,
        input_atoms,
        clauses: output,
        lemmas,
        tautologies,
    })
}

/// Lemmas over the constants, valid with any input. The possible values of a term are the
/// constants an input equality relates it to, those of each `f(c..)` with `c..` possible values
/// of its arguments when it is `f(s..)`, and those of the other side of an input equation
/// between two applications. Three families, in this order: for each application `t` and its
/// possible values `c`, `d`, `t = c and t = d imply c = d` (functionality); for each such
/// equation `a = b` and possible value `c`, `a = b and a = c imply b = c`, and the same with `a`
/// and `b` exchanged (transitivity through the constants); for `t = f(s..)` with some argument
/// an application, `s = c.. and f(c..) = c imply t = c` for each term `f(c..)` with `c..`
/// possible values and each possible value `c` of it (congruence through the constants). When
/// the input bounds every table entry to the constants, as finite algebra tables do, these
/// lemmas make the search a finite-domain one. Stops quietly at `Limits::eager` lemmas, the
/// literal bound or the atom bound, keeping the lemmas so far.
fn domain(builder: &mut Builder<'_>, stored: usize) -> Result<Vec<theory::Lemma>, Refusal> {
    let count = builder.terms.len();
    let constant = |builder: &Builder<'_>, id: u32| builder.terms[id as usize].arguments.is_empty();
    let mut values: Vec<BTreeSet<u32>> = (0..count as u32)
        .map(|id| {
            if constant(builder, id) {
                BTreeSet::from([id])
            } else {
                BTreeSet::new()
            }
        })
        .collect();
    for atom in &builder.atoms {
        if let (u32::MAX, &[a, b]) = (atom.predicate, atom.arguments.as_slice()) {
            if constant(builder, b) && !constant(builder, a) {
                values[a as usize].insert(b);
            }
            if constant(builder, a) && !constant(builder, b) {
                values[b as usize].insert(a);
            }
        }
    }
    // Input equations between two applications.
    let equations: Vec<(u32, u32)> = builder
        .atoms
        .iter()
        .filter_map(|atom| match (atom.predicate, atom.arguments.as_slice()) {
            (u32::MAX, &[a, b]) if a != b && !constant(builder, a) && !constant(builder, b) => {
                Some((a, b))
            }
            _ => None,
        })
        .collect();
    // The values through applications of constants and through those equations, to a fixed
    // point.
    for _ in 0..count {
        let mut changed = false;
        for &(a, b) in &equations {
            builder.tick()?;
            let union: BTreeSet<u32> = values[a as usize]
                .union(&values[b as usize])
                .copied()
                .collect();
            changed |=
                union.len() != values[a as usize].len() || union.len() != values[b as usize].len();
            values[a as usize].clone_from(&union);
            values[b as usize] = union;
        }
        for t in 0..count as u32 {
            let term = builder.terms[t as usize].clone();
            if term.arguments.is_empty() {
                continue;
            }
            let mut found = BTreeSet::new();
            for tuple in tuples(builder, &term.arguments, &values)? {
                if let Some(&u) = builder.term_ids.get(&(term.symbol, tuple))
                    && u != t
                {
                    found.extend(values[u as usize].iter().copied());
                }
            }
            let before = values[t as usize].len();
            values[t as usize].extend(found);
            changed |= values[t as usize].len() != before;
        }
        if !changed {
            break;
        }
    }
    let mut lemmas = vec![];
    let mut literals = stored;
    let (eager, limit) = (builder.limits.eager, builder.limits.literals);
    macro_rules! atom {
        ($a:expr, $b:expr) => {
            match builder.equality($a, $b) {
                Ok(id) => id,
                Err(Refusal::Resource("atoms")) => return Ok(lemmas),
                Err(error) => return Err(error),
            }
        };
    }
    macro_rules! add {
        ($edges:expr, $conclusion:expr) => {{
            let mut edges: Vec<u32> = $edges;
            edges.sort_unstable();
            edges.dedup();
            let conclusion: u32 = $conclusion;
            if !edges.contains(&conclusion) {
                if lemmas.len() >= eager || literals.saturating_add(edges.len() + 1) > limit {
                    return Ok(lemmas);
                }
                literals += edges.len() + 1;
                lemmas.push(theory::Lemma {
                    edges,
                    conclusion: theory::Conclusion::Equality(conclusion),
                });
            }
        }};
    }
    for t in 0..count as u32 {
        if constant(builder, t) {
            continue;
        }
        let possible: Vec<u32> = values[t as usize].iter().copied().collect();
        for (index, &c) in possible.iter().enumerate() {
            for &d in &possible[index + 1..] {
                builder.tick()?;
                let edges = vec![atom!(t, c), atom!(t, d)];
                add!(edges, atom!(c, d));
            }
        }
    }
    for &(a, b) in &equations {
        let equation = builder.equality(a, b)?;
        let possible: Vec<u32> = values[a as usize].iter().copied().collect();
        for c in possible {
            builder.tick()?;
            add!(vec![equation, atom!(a, c)], atom!(b, c));
            add!(vec![equation, atom!(b, c)], atom!(a, c));
        }
    }
    for t in 0..count as u32 {
        let term = builder.terms[t as usize].clone();
        if term
            .arguments
            .iter()
            .all(|&argument| constant(builder, argument))
        {
            continue;
        }
        for tuple in tuples(builder, &term.arguments, &values)? {
            let Some(&u) = builder.term_ids.get(&(term.symbol, tuple.clone())) else {
                continue;
            };
            if u == t {
                continue;
            }
            let mut premises = vec![];
            for (&argument, &value) in term.arguments.iter().zip(&tuple) {
                if argument != value {
                    premises.push(atom!(argument, value));
                }
            }
            let targets: Vec<u32> = values[u as usize].iter().copied().collect();
            for c in targets {
                let mut edges = premises.clone();
                edges.push(atom!(u, c));
                add!(edges, atom!(t, c));
            }
        }
    }
    Ok(lemmas)
}

/// Every tuple of possible values of `arguments`.
fn tuples(
    builder: &mut Builder<'_>,
    arguments: &[u32],
    values: &[BTreeSet<u32>],
) -> Result<Vec<Vec<u32>>, Refusal> {
    let mut result = vec![vec![]];
    for &argument in arguments {
        let mut next = vec![];
        for prefix in &result {
            for &value in &values[argument as usize] {
                builder.tick()?;
                let mut tuple = prefix.clone();
                tuple.push(value);
                next.push(tuple);
            }
        }
        result = next;
    }
    Ok(result)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reason {
    /// A true equality atom.
    Premise(u32),
    /// Two applications of one symbol whose arguments were already equal.
    Congruence(u32, u32),
}

/// Congruence closure with a proof forest (union by class size, re-rooting on each union).
struct Closure<'a> {
    terms: &'a [GroundTerm],
    representative: Vec<u32>,
    members: Vec<Vec<u32>>,
    uses: Vec<Vec<u32>>,
    forest: Vec<Option<(u32, Reason)>>,
    signatures: BTreeMap<(u32, Vec<u32>), u32>,
}
impl<'a> Closure<'a> {
    fn new(terms: &'a [GroundTerm], work: &mut theory::Work) -> Result<Self, rup::Refusal> {
        let count = terms.len();
        let mut uses = vec![vec![]; count];
        let mut signatures = BTreeMap::new();
        for (id, term) in terms.iter().enumerate() {
            work.tick()?;
            for &argument in &term.arguments {
                if argument as usize >= id {
                    return Err(rup::Refusal::Invalid);
                }
                let list: &mut Vec<u32> = &mut uses[argument as usize];
                if list.last() != Some(&(id as u32)) {
                    list.push(id as u32);
                }
            }
            if !term.arguments.is_empty() {
                signatures.insert((term.symbol, term.arguments.clone()), id as u32);
            }
        }
        Ok(Self {
            terms,
            representative: (0..count as u32).collect(),
            members: (0..count as u32).map(|id| vec![id]).collect(),
            uses,
            forest: vec![None; count],
            signatures,
        })
    }
    fn same(&self, a: u32, b: u32) -> bool {
        self.representative[a as usize] == self.representative[b as usize]
    }
    fn reroot(&mut self, start: u32, work: &mut theory::Work) -> Result<(), rup::Refusal> {
        let mut at = start;
        let mut previous: Option<(u32, Reason)> = None;
        loop {
            work.tick()?;
            let next = self.forest[at as usize];
            self.forest[at as usize] = previous;
            match next {
                None => return Ok(()),
                Some((up, reason)) => {
                    previous = Some((at, reason));
                    at = up;
                }
            }
        }
    }
    fn merge(
        &mut self,
        a: u32,
        b: u32,
        reason: Reason,
        work: &mut theory::Work,
    ) -> Result<(), rup::Refusal> {
        if a as usize >= self.terms.len() || b as usize >= self.terms.len() {
            return Err(rup::Refusal::Invalid);
        }
        let mut pending = vec![(a, b, reason)];
        while let Some((a, b, reason)) = pending.pop() {
            work.tick()?;
            let (x, y) = (
                self.representative[a as usize],
                self.representative[b as usize],
            );
            if x == y {
                continue;
            }
            self.reroot(a, work)?;
            self.forest[a as usize] = Some((b, reason));
            let (small, large) = if self.members[x as usize].len() <= self.members[y as usize].len()
            {
                (x, y)
            } else {
                (y, x)
            };
            let moved = std::mem::take(&mut self.members[small as usize]);
            let mut parents = vec![];
            for &term in &moved {
                work.tick()?;
                self.representative[term as usize] = large;
                parents.extend(self.uses[term as usize].iter().copied());
            }
            self.members[large as usize].extend(moved);
            for parent in parents {
                work.tick()?;
                let term = &self.terms[parent as usize];
                let key = (
                    term.symbol,
                    term.arguments
                        .iter()
                        .map(|&argument| self.representative[argument as usize])
                        .collect::<Vec<_>>(),
                );
                // A key holding a former representative is stale and never matches again.
                match self.signatures.get(&key) {
                    Some(&other) if !self.same(other, parent) => {
                        pending.push((parent, other, Reason::Congruence(parent, other)));
                    }
                    Some(_) => {}
                    None => {
                        self.signatures.insert(key, parent);
                    }
                }
            }
        }
        Ok(())
    }
    /// The forest path from `a` to `b` as (from, to, reason) steps.
    fn path(
        &self,
        a: u32,
        b: u32,
        work: &mut theory::Work,
    ) -> Result<Vec<(u32, u32, Reason)>, rup::Refusal> {
        if a as usize >= self.terms.len() || b as usize >= self.terms.len() || !self.same(a, b) {
            return Err(rup::Refusal::Invalid);
        }
        let mut upward = vec![a];
        let mut at = a;
        while let Some((next, _)) = self.forest[at as usize] {
            work.tick()?;
            upward.push(next);
            at = next;
        }
        let position: BTreeMap<u32, usize> = upward
            .iter()
            .enumerate()
            .map(|(index, &node)| (node, index))
            .collect();
        let mut downward = vec![];
        let mut at = b;
        let meet = loop {
            work.tick()?;
            if let Some(&index) = position.get(&at) {
                break index;
            }
            let (next, reason) = self.forest[at as usize].ok_or(rup::Refusal::Invalid)?;
            downward.push((at, next, reason));
            at = next;
        };
        let mut steps = vec![];
        for &node in &upward[..meet] {
            let (next, reason) = self.forest[node as usize].ok_or(rup::Refusal::Invalid)?;
            steps.push((node, next, reason));
        }
        for &(from, to, reason) in downward.iter().rev() {
            steps.push((to, from, reason));
        }
        Ok(steps)
    }
    /// The equality atoms the forest explanation of every pair cites.
    fn leaves(
        &self,
        goal: &[(u32, u32)],
        work: &mut theory::Work,
    ) -> Result<BTreeSet<u32>, rup::Refusal> {
        let mut premises = BTreeSet::new();
        let mut explained = BTreeSet::new();
        let mut pending: Vec<(u32, u32)> = goal.iter().rev().copied().collect();
        while let Some((a, b)) = pending.pop() {
            work.tick()?;
            if a == b || !explained.insert((a, b)) {
                continue;
            }
            for (_, _, reason) in self.path(a, b, work)? {
                match reason {
                    Reason::Premise(atom) => {
                        premises.insert(atom);
                    }
                    Reason::Congruence(u, v) => {
                        let (s, t) = (&self.terms[u as usize], &self.terms[v as usize]);
                        if s.symbol != t.symbol || s.arguments.len() != t.arguments.len() {
                            return Err(rup::Refusal::Invalid);
                        }
                        for (&x, &y) in s.arguments.iter().zip(&t.arguments) {
                            if x != y {
                                pending.push((x, y));
                            }
                        }
                    }
                }
            }
        }
        Ok(premises)
    }
}

/// Short explanations for the search: breadth-first paths over true equality atoms and
/// congruent applications, so that lemmas cite few premises. From `SHORT_DEPTH` nested
/// congruences on, and wherever no path is found, the forest explanation is used instead.
struct Graph {
    edges: Vec<Vec<(u32, u32)>>,
    /// The group of applications with one symbol and congruent arguments; `u32::MAX` for
    /// constants.
    group: Vec<u32>,
    members: Vec<Vec<u32>>,
}
impl Graph {
    fn new(
        reduced: &Reduction,
        closure: &Closure<'_>,
        values: &[bool],
        work: &mut theory::Work,
    ) -> Result<Self, rup::Refusal> {
        let mut edges = vec![vec![]; reduced.terms.len()];
        for (id, atom) in reduced.atoms.iter().enumerate() {
            work.tick()?;
            if atom.predicate == u32::MAX && values[id] {
                let (a, b) = equality(&reduced.atoms, id as u32)?;
                if a != b {
                    edges[a as usize].push((b, id as u32));
                    edges[b as usize].push((a, id as u32));
                }
            }
        }
        let mut keys = BTreeMap::<(u32, Vec<u32>), u32>::new();
        let mut group = vec![u32::MAX; reduced.terms.len()];
        let mut members: Vec<Vec<u32>> = vec![];
        for (id, term) in reduced.terms.iter().enumerate() {
            work.tick()?;
            if term.arguments.is_empty() {
                continue;
            }
            let key = (
                term.symbol,
                term.arguments
                    .iter()
                    .map(|&argument| closure.representative[argument as usize])
                    .collect(),
            );
            let next = members.len() as u32;
            let index = *keys.entry(key).or_insert(next);
            if index == next {
                members.push(vec![]);
            }
            members[index as usize].push(id as u32);
            group[id] = index;
        }
        Ok(Self {
            edges,
            group,
            members,
        })
    }
    #[allow(clippy::too_many_arguments)]
    fn leaves(
        &self,
        closure: &Closure<'_>,
        a: u32,
        b: u32,
        depth: usize,
        out: &mut BTreeSet<u32>,
        memo: &mut BTreeMap<(u32, u32), BTreeSet<u32>>,
        work: &mut theory::Work,
    ) -> Result<(), rup::Refusal> {
        if a == b {
            return Ok(());
        }
        if let Some(known) = memo.get(&(a, b)) {
            out.extend(known.iter().copied());
            return Ok(());
        }
        let mut found = BTreeSet::new();
        self.search(closure, a, b, depth, &mut found, memo, work)?;
        out.extend(found.iter().copied());
        memo.insert((a, b), found);
        Ok(())
    }
    #[allow(clippy::too_many_arguments)]
    fn search(
        &self,
        closure: &Closure<'_>,
        a: u32,
        b: u32,
        depth: usize,
        out: &mut BTreeSet<u32>,
        memo: &mut BTreeMap<(u32, u32), BTreeSet<u32>>,
        work: &mut theory::Work,
    ) -> Result<(), rup::Refusal> {
        if depth >= SHORT_DEPTH {
            out.extend(closure.leaves(&[(a, b)], work)?);
            return Ok(());
        }
        // previous[x] = (from, atom), with atom u32::MAX for a congruence step.
        let mut previous: BTreeMap<u32, (u32, u32)> = BTreeMap::new();
        let mut queue = VecDeque::from([a]);
        previous.insert(a, (a, u32::MAX));
        'search: while let Some(at) = queue.pop_front() {
            work.tick()?;
            let group = self.group[at as usize];
            let congruent: &[u32] = if group == u32::MAX {
                &[]
            } else {
                &self.members[group as usize]
            };
            let steps = self.edges[at as usize]
                .iter()
                .copied()
                .chain(congruent.iter().map(|&next| (next, u32::MAX)));
            for (next, atom) in steps {
                work.tick()?;
                if let std::collections::btree_map::Entry::Vacant(entry) = previous.entry(next) {
                    entry.insert((at, atom));
                    if next == b {
                        break 'search;
                    }
                    queue.push_back(next);
                }
            }
        }
        if !previous.contains_key(&b) {
            out.extend(closure.leaves(&[(a, b)], work)?);
            return Ok(());
        }
        let mut at = b;
        while at != a {
            work.tick()?;
            let (from, atom) = previous[&at];
            if atom == u32::MAX {
                let (s, t) = (&closure.terms[from as usize], &closure.terms[at as usize]);
                for (&x, &y) in s.arguments.iter().zip(&t.arguments) {
                    self.leaves(closure, x, y, depth + 1, out, memo, work)?;
                }
            } else {
                out.insert(atom);
            }
            at = from;
        }
        Ok(())
    }
}

fn equal(a: u32, b: u32) -> GroundAtom {
    GroundAtom {
        predicate: u32::MAX,
        arguments: vec![a, b],
    }
}

fn equality(atoms: &[GroundAtom], id: u32) -> Result<(u32, u32), rup::Refusal> {
    let atom = atoms.get(id as usize).ok_or(rup::Refusal::Invalid)?;
    match (atom.predicate, atom.arguments.as_slice()) {
        (u32::MAX, &[a, b]) => Ok((a, b)),
        _ => Err(rup::Refusal::Invalid),
    }
}

/// The closure of exactly these equality atoms, merged in ascending ID order.
fn closure_of<'a>(
    reduced: &'a Reduction,
    premises: &BTreeSet<u32>,
    work: &mut theory::Work,
) -> Result<Closure<'a>, rup::Refusal> {
    let mut closure = Closure::new(&reduced.terms, work)?;
    for &id in premises {
        let (a, b) = equality(&reduced.atoms, id)?;
        closure.merge(a, b, Reason::Premise(id), work)?;
    }
    Ok(closure)
}

fn short(
    graph: &Graph,
    closure: &Closure<'_>,
    goal: &[(u32, u32)],
    memo: &mut BTreeMap<(u32, u32), BTreeSet<u32>>,
    work: &mut theory::Work,
) -> Result<BTreeSet<u32>, rup::Refusal> {
    let mut premises = BTreeSet::new();
    for &(a, b) in goal {
        graph.leaves(closure, a, b, 0, &mut premises, memo, work)?;
    }
    Ok(premises)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Check {
    /// The class of every term; equal classes for equal terms, and every atom's value agrees.
    Coherent {
        classes: Vec<u32>,
    },
    Conflicts(Vec<theory::Lemma>),
}

/// Checks an assignment against equality and congruence. Returns at most `maximum` lemmas, each
/// false under the assignment and valid in every interpretation.
pub fn inspect(
    reduced: &Reduction,
    values: &[bool],
    maximum: usize,
    work: &mut theory::Work,
) -> Result<Check, rup::Refusal> {
    if values.len() != reduced.atoms.len() || reduced.terms.is_empty() {
        return Err(rup::Refusal::Invalid);
    }
    let mut closure = Closure::new(&reduced.terms, work)?;
    for (id, atom) in reduced.atoms.iter().enumerate() {
        work.tick()?;
        if atom.predicate == u32::MAX && values[id] {
            let (a, b) = equality(&reduced.atoms, id as u32)?;
            closure.merge(a, b, Reason::Premise(id as u32), work)?;
        }
    }
    let graph = Graph::new(reduced, &closure, values, work)?;
    let mut memo = BTreeMap::new();
    let mut lemmas = vec![];
    let mut seen = BTreeSet::new();
    let mut tuples = BTreeMap::<(u32, Vec<u32>), u32>::new();
    for (id, atom) in reduced.atoms.iter().enumerate() {
        work.tick()?;
        if lemmas.len() >= maximum.max(1) {
            break;
        }
        let lemma = if atom.predicate == u32::MAX {
            let (a, b) = equality(&reduced.atoms, id as u32)?;
            if values[id] || !closure.same(a, b) {
                continue;
            }
            let goal = [(a, b)];
            theory::Lemma {
                edges: short(&graph, &closure, &goal, &mut memo, work)?
                    .into_iter()
                    .collect(),
                conclusion: theory::Conclusion::Equality(id as u32),
            }
        } else {
            let mut key = Vec::with_capacity(atom.arguments.len());
            for &argument in &atom.arguments {
                if argument as usize >= reduced.terms.len() {
                    return Err(rup::Refusal::Invalid);
                }
                key.push(closure.representative[argument as usize]);
            }
            let Some(&prior) = tuples.get(&(atom.predicate, key.clone())) else {
                tuples.insert((atom.predicate, key), id as u32);
                continue;
            };
            if values[prior as usize] == values[id] {
                continue;
            }
            let (antecedent, consequent) = if values[id] {
                (id as u32, prior)
            } else {
                (prior, id as u32)
            };
            let goal: Vec<_> = reduced.atoms[antecedent as usize]
                .arguments
                .iter()
                .copied()
                .zip(reduced.atoms[consequent as usize].arguments.iter().copied())
                .collect();
            theory::Lemma {
                edges: short(&graph, &closure, &goal, &mut memo, work)?
                    .into_iter()
                    .collect(),
                conclusion: theory::Conclusion::Predicate {
                    antecedent,
                    consequent,
                },
            }
        };
        if seen.insert(lemma.literals()) {
            lemmas.push(lemma);
        }
    }
    if !lemmas.is_empty() {
        return Ok(Check::Conflicts(lemmas));
    }
    let mut names = BTreeMap::new();
    let mut classes = Vec::with_capacity(reduced.terms.len());
    for term in 0..reduced.terms.len() {
        work.tick()?;
        let next = names.len() as u32;
        classes.push(*names.entry(closure.representative[term]).or_insert(next));
    }
    Ok(Check::Coherent { classes })
}

/// CDCL over the input clauses and `reduced.lemmas`, with lazy congruence lemmas. A refutation
/// cites `reduced.clauses` (input indices below their count) and the returned lemmas (indices
/// after them, `reduced.lemmas` first), as `theory::solve` does.
pub fn solve(
    reduced: &Reduction,
    limits: &crate::cdcl::Limits,
    maximum_lemmas: usize,
    per_round: usize,
) -> Result<theory::Candidate, rup::Refusal> {
    if reduced.atoms.len() != limits.proof.atoms {
        return Err(rup::Refusal::Invalid);
    }
    if reduced.clauses.len() + reduced.lemmas.len() > limits.proof.nodes
        || reduced.atoms.len() > 100_000
    {
        return Err(rup::Refusal::Resource);
    }
    let mut clauses: Vec<Vec<u32>> = reduced
        .clauses
        .iter()
        .map(|clause| clause.literals.clone())
        .chain(reduced.lemmas.iter().map(theory::Lemma::literals))
        .collect();
    let mut lemmas = reduced.lemmas.clone();
    let mut work = theory::Work {
        remaining: THEORY_OPERATIONS,
        deadline: limits
            .proof
            .deadline
            .map_or(limits.deadline, |end| end.min(limits.deadline)),
    };
    loop {
        work.tick()?;
        match crate::cdcl::solve(&clauses, limits)? {
            crate::cdcl::Candidate::Refutation(proof) => {
                let proof = shrink(proof, &clauses, limits);
                return Ok(theory::Candidate::Refutation { proof, lemmas });
            }
            crate::cdcl::Candidate::Assignment(values) => {
                match inspect(reduced, &values, per_round, &mut work)? {
                    Check::Coherent { classes } => {
                        return Ok(theory::Candidate::Assignment { values, classes });
                    }
                    Check::Conflicts(found) => {
                        for lemma in found {
                            if lemmas.len() >= reduced.lemmas.len() + maximum_lemmas {
                                return Err(rup::Refusal::Resource);
                            }
                            let clause = lemma.literals();
                            if clause.iter().any(|&literal| {
                                values[(literal >> 1) as usize] == (literal & 1 == 0)
                            }) {
                                return Err(rup::Refusal::Invalid);
                            }
                            clauses.push(clause);
                            lemmas.push(lemma);
                        }
                    }
                }
            }
        }
    }
}

/// The nodes a refutation's root depends on, and the input clauses among them.
fn cited(proof: &rup::Refutation) -> (usize, Vec<usize>) {
    let mut keep = vec![false; proof.nodes.len()];
    let mut pending = vec![proof.root];
    let mut inputs = BTreeSet::new();
    let mut count = 0;
    while let Some(id) = pending.pop() {
        if id >= keep.len() || keep[id] {
            continue;
        }
        keep[id] = true;
        count += 1;
        match proof.nodes[id].rule {
            rup::Rule::Input(index) => {
                inputs.insert(index);
            }
            rup::Rule::Resolve { left, right, .. } => pending.extend([left, right]),
        }
    }
    (count, inputs.into_iter().collect())
}

/// Refutes the clauses a refutation cites again, up to `CORE_ROUNDS` times, and keeps the
/// refutation with the fewest cited nodes; smaller proofs give smaller certificates. Input
/// indices of the result refer to `clauses`.
pub fn shrink(
    proof: rup::Refutation,
    clauses: &[Vec<u32>],
    limits: &crate::cdcl::Limits,
) -> rup::Refutation {
    const CORE_ROUNDS: usize = 3;
    let (mut size, mut core) = cited(&proof);
    let mut best = proof;
    for _ in 0..CORE_ROUNDS {
        let subset: Vec<Vec<u32>> = core.iter().map(|&index| clauses[index].clone()).collect();
        let Ok(crate::cdcl::Candidate::Refutation(mut next)) = crate::cdcl::solve(&subset, limits)
        else {
            break;
        };
        for node in &mut next.nodes {
            if let rup::Rule::Input(index) = &mut node.rule {
                *index = core[*index];
            }
        }
        let (next_size, next_core) = cited(&next);
        if next_size >= size {
            break;
        }
        (size, core, best) = (next_size, next_core, next);
    }
    best
}

/// A literal over the writer's term IDs.
type Literal = (bool, GroundAtom);

/// The witness kinds of `EprTheory.lean` that the writer uses, with chain links as
/// (reverse, next): `Equality(t, [])` proves `t = t`, `Equality(l, [(false, r)])` is the
/// hypothesis clause `l != r | l = r`, and `Predicate(p, chains without links)` is
/// `~p(x..) | p(x..)`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Witness {
    Equality(u32, Vec<(bool, u32)>),
    Predicate(u32, Vec<(u32, Vec<(bool, u32)>)>),
}
fn chain_premises(start: u32, links: &[(bool, u32)], out: &mut Vec<Literal>) {
    let mut at = start;
    for &(reverse, next) in links {
        out.push((
            false,
            if reverse {
                equal(next, at)
            } else {
                equal(at, next)
            },
        ));
        at = next;
    }
}
fn chain_finish(start: u32, links: &[(bool, u32)]) -> u32 {
    links.last().map_or(start, |&(_, next)| next)
}
/// `Witness.clause` of `EprTheory.lean`.
fn witness_clause(witness: &Witness) -> Vec<Literal> {
    let mut clause = vec![];
    match witness {
        Witness::Equality(start, links) => {
            chain_premises(*start, links, &mut clause);
            clause.push((true, equal(*start, chain_finish(*start, links))));
        }
        Witness::Predicate(symbol, chains) => {
            for (start, links) in chains {
                chain_premises(*start, links, &mut clause);
            }
            clause.push((
                false,
                GroundAtom {
                    predicate: *symbol,
                    arguments: chains.iter().map(|(start, _)| *start).collect(),
                },
            ));
            clause.push((
                true,
                GroundAtom {
                    predicate: *symbol,
                    arguments: chains
                        .iter()
                        .map(|(start, links)| chain_finish(*start, links))
                        .collect(),
                },
            ));
        }
    }
    clause
}

/// Where a paramodulation rewrites: a side of an equality or a predicate argument.
#[derive(Clone, Copy, Debug)]
enum Root {
    Right,
    Argument(usize),
}

struct Writer<'a> {
    reduced: &'a Reduction,
    /// The reduction's terms, then the intermediate terms of rewriting.
    terms: Vec<GroundTerm>,
    term_ids: BTreeMap<(u32, Vec<u32>), u32>,
    atom_ids: BTreeMap<GroundAtom, u32>,
    problem: usize,
    witnesses: Vec<Witness>,
    witness_ids: BTreeMap<Witness, usize>,
    inputs: BTreeMap<usize, usize>,
    clauses: Vec<Vec<Literal>>,
    header: String,
    body: String,
    work: theory::Work,
    bytes: usize,
    nodes: usize,
}
impl Writer<'_> {
    fn intern(&mut self, symbol: u32, arguments: Vec<u32>) -> Result<u32, rup::Refusal> {
        self.work.tick()?;
        let key = (symbol, arguments);
        if let Some(&id) = self.term_ids.get(&key) {
            return Ok(id);
        }
        if self.terms.len() >= self.reduced.terms.len() + 1_000_000 {
            return Err(rup::Refusal::Resource);
        }
        let id = self.terms.len() as u32;
        self.terms.push(GroundTerm {
            symbol: key.0,
            arguments: key.1.clone(),
        });
        self.term_ids.insert(key, id);
        Ok(id)
    }
    fn convert_term(&mut self, term: &Term, depth: usize) -> Result<u32, rup::Refusal> {
        let Term::Fun(symbol, arguments) = term else {
            return Err(rup::Refusal::Invalid);
        };
        if depth > RECURSION {
            return Err(rup::Refusal::Resource);
        }
        let mut ids = vec![];
        for argument in arguments {
            ids.push(self.convert_term(argument, depth + 1)?);
        }
        let id = self.intern(*symbol, ids)?;
        if id as usize >= self.reduced.terms.len() {
            return Err(rup::Refusal::Invalid);
        }
        Ok(id)
    }
    fn convert(&mut self, clause: &Clause) -> Result<Vec<Literal>, rup::Refusal> {
        let mut result = vec![];
        for literal in clause {
            let atom = match &literal.atom {
                Atom::Predicate(predicate, args) => {
                    let mut arguments = vec![];
                    for argument in args {
                        arguments.push(self.convert_term(argument, 0)?);
                    }
                    GroundAtom {
                        predicate: *predicate,
                        arguments,
                    }
                }
                Atom::Equal(left, right) => {
                    equal(self.convert_term(left, 0)?, self.convert_term(right, 0)?)
                }
            };
            result.push((literal.positive, atom));
        }
        Ok(result)
    }
    fn encode(&self, clause: &[Literal]) -> Result<Vec<u32>, rup::Refusal> {
        clause
            .iter()
            .map(|(positive, atom)| {
                self.atom_ids
                    .get(atom)
                    .map(|&id| 2 * id + u32::from(!positive))
                    .ok_or(rup::Refusal::Invalid)
            })
            .collect()
    }
    fn term_text(&self, id: u32, text: &mut String) {
        let term = &self.terms[id as usize];
        let _ = write!(text, "(f {}", term.symbol);
        for &argument in &term.arguments {
            text.push(' ');
            self.term_text(argument, text);
        }
        text.push(')');
    }
    fn clause_text(&self, clause: &[Literal], text: &mut String) {
        text.push_str("(clause");
        for (positive, atom) in clause {
            let _ = write!(text, " ({} ", if *positive { "pos" } else { "neg" });
            if atom.predicate == u32::MAX {
                text.push_str("(eq ");
                self.term_text(atom.arguments[0], text);
                text.push(' ');
                self.term_text(atom.arguments[1], text);
            } else {
                let _ = write!(text, "(pred {}", atom.predicate);
                for &argument in &atom.arguments {
                    text.push(' ');
                    self.term_text(argument, text);
                }
            }
            text.push_str("))");
        }
        text.push(')');
    }
    fn chain_text(&self, start: u32, links: &[(bool, u32)], text: &mut String) {
        text.push_str("(chain ");
        self.term_text(start, text);
        for &(reverse, next) in links {
            let _ = write!(text, " ({} ", if reverse { "reverse" } else { "forward" });
            self.term_text(next, text);
            text.push(')');
        }
        text.push(')');
    }
    fn room(&self, length: usize) -> bool {
        length
            <= self
                .bytes
                .saturating_sub(self.header.len() + self.body.len() + 64)
    }
    fn emit(&mut self, text: &str, clause: Vec<Literal>) -> Result<usize, rup::Refusal> {
        self.work.tick()?;
        if clause.len() > CLAUSE_LITERALS
            || self.clauses.len() >= self.nodes
            || !self.room(text.len())
        {
            return Err(rup::Refusal::Resource);
        }
        self.body.push_str(text);
        self.clauses.push(clause);
        Ok(self.clauses.len() - 1)
    }
    fn input(&mut self, index: usize, clause: Vec<Literal>) -> Result<usize, rup::Refusal> {
        if let Some(&node) = self.inputs.get(&index) {
            return Ok(node);
        }
        let text = format!("  (input {} {index})\n", self.clauses.len());
        let node = self.emit(&text, clause)?;
        self.inputs.insert(index, node);
        Ok(node)
    }
    fn witness(&mut self, witness: Witness) -> Result<usize, rup::Refusal> {
        let index = if let Some(&index) = self.witness_ids.get(&witness) {
            index
        } else {
            if self.witnesses.len() >= WITNESSES {
                return Err(rup::Refusal::Resource);
            }
            let mut text = String::new();
            match &witness {
                Witness::Equality(start, links) => {
                    text.push_str(" (equality ");
                    self.chain_text(*start, links, &mut text);
                    text.push(')');
                }
                Witness::Predicate(symbol, chains) => {
                    let _ = write!(text, " (predicate {symbol}");
                    for (start, links) in chains {
                        text.push(' ');
                        self.chain_text(*start, links, &mut text);
                    }
                    text.push(')');
                }
            }
            if witness_clause(&witness).len() > CLAUSE_LITERALS || !self.room(text.len()) {
                return Err(rup::Refusal::Resource);
            }
            self.header.push_str(&text);
            self.witnesses.push(witness.clone());
            self.witness_ids.insert(witness, self.witnesses.len() - 1);
            self.witnesses.len() - 1
        };
        let clause = witness_clause(&self.witnesses[index]);
        self.input(self.problem + index, clause)
    }
    fn resolve(
        &mut self,
        left: usize,
        i: usize,
        right: usize,
        j: usize,
    ) -> Result<usize, rup::Refusal> {
        let a = self.clauses.get(left).ok_or(rup::Refusal::Invalid)?;
        let b = self.clauses.get(right).ok_or(rup::Refusal::Invalid)?;
        let (x, y) = (
            a.get(i).ok_or(rup::Refusal::Invalid)?,
            b.get(j).ok_or(rup::Refusal::Invalid)?,
        );
        if x.0 == y.0 || x.1 != y.1 {
            return Err(rup::Refusal::Invalid);
        }
        let mut clause = a.clone();
        clause.remove(i);
        let mut rest = b.clone();
        rest.remove(j);
        clause.extend(rest);
        let mut text = format!(
            "  (resolve {} {left} {i} {right} {j} (subst) ",
            self.clauses.len()
        );
        self.clause_text(&clause, &mut text);
        text.push_str(")\n");
        self.emit(&text, clause)
    }
    fn factor_all(&mut self, mut node: usize) -> Result<usize, rup::Refusal> {
        loop {
            self.work.tick()?;
            let clause = &self.clauses[node];
            let mut duplicate = None;
            'search: for second in 1..clause.len() {
                for first in 0..second {
                    if clause[first] == clause[second] {
                        duplicate = Some((first, second));
                        break 'search;
                    }
                }
            }
            let Some((first, second)) = duplicate else {
                return Ok(node);
            };
            let mut clause = clause.clone();
            clause.remove(second);
            let mut text = format!(
                "  (factor {} {node} {first} {second} (subst) ",
                self.clauses.len()
            );
            self.clause_text(&clause, &mut text);
            text.push_str(")\n");
            node = self.emit(&text, clause)?;
        }
    }
    fn subterm(&self, mut term: u32, path: &[usize]) -> Option<u32> {
        for &index in path {
            term = *self.terms[term as usize].arguments.get(index)?;
        }
        Some(term)
    }
    fn replace(&mut self, term: u32, path: &[usize], by: u32) -> Result<u32, rup::Refusal> {
        let Some((&index, rest)) = path.split_first() else {
            return Ok(by);
        };
        let GroundTerm {
            symbol,
            mut arguments,
        } = self.terms[term as usize].clone();
        let child = *arguments.get(index).ok_or(rup::Refusal::Invalid)?;
        arguments[index] = self.replace(child, rest, by)?;
        self.intern(symbol, arguments)
    }
    /// Rewrites the subterm at `root`/`path` of literal `literal` of `target` with the hypothesis
    /// witness of equality atom `id`, from `from` to `to`. Returns the new node; the rewritten
    /// literal moves one position right.
    #[allow(clippy::too_many_arguments)]
    fn paramodulate(
        &mut self,
        id: u32,
        from: u32,
        to: u32,
        target: usize,
        literal: usize,
        root: Root,
        path: &[usize],
    ) -> Result<usize, rup::Refusal> {
        let (l, r) = equality(&self.reduced.atoms, id)?;
        let reverse = if (from, to) == (l, r) {
            false
        } else if (from, to) == (r, l) {
            true
        } else {
            return Err(rup::Refusal::Invalid);
        };
        let source = self.witness(Witness::Equality(l, vec![(false, r)]))?;
        let (sign, atom) = self.clauses[target]
            .get(literal)
            .ok_or(rup::Refusal::Invalid)?
            .clone();
        let position = match root {
            Root::Right if atom.predicate == u32::MAX => 1,
            Root::Argument(index) if atom.predicate != u32::MAX => index,
            _ => return Err(rup::Refusal::Invalid),
        };
        let selected = *atom.arguments.get(position).ok_or(rup::Refusal::Invalid)?;
        if self.subterm(selected, path) != Some(from) {
            return Err(rup::Refusal::Invalid);
        }
        let mut rewritten = atom.clone();
        rewritten.arguments[position] = self.replace(selected, path, to)?;
        let mut clause = vec![(false, equal(l, r))];
        let mut rest = self.clauses[target].clone();
        rest[literal] = (sign, rewritten);
        clause.extend(rest);
        let root_text = match root {
            Root::Right => "(equality-right)".to_string(),
            Root::Argument(index) => format!("(argument {index})"),
        };
        let mut text = format!(
            "  (paramodulate {} {source} {target} 1 {literal} {root_text} (path",
            self.clauses.len()
        );
        for index in path {
            let _ = write!(text, " {index}");
        }
        let _ = write!(
            text,
            ") {} (subst) ",
            if reverse { "reverse" } else { "forward" }
        );
        self.clause_text(&clause, &mut text);
        text.push_str(")\n");
        self.emit(&text, clause)
    }
    /// Rewrites the subterm at `root`/`path` of literal `literal` of `node` from `from` to `to`
    /// along the forest explanation; each premise cited adds its negation to the clause.
    #[allow(clippy::too_many_arguments)]
    fn rewrite(
        &mut self,
        closure: &Closure<'_>,
        mut node: usize,
        mut literal: usize,
        root: Root,
        path: &mut Vec<usize>,
        from: u32,
        to: u32,
        depth: usize,
    ) -> Result<(usize, usize), rup::Refusal> {
        if depth > RECURSION || path.len() > RECURSION {
            return Err(rup::Refusal::Resource);
        }
        for (x, y, reason) in closure.path(from, to, &mut self.work)? {
            match reason {
                Reason::Premise(id) => {
                    node = self.paramodulate(id, x, y, node, literal, root, path)?;
                    literal += 1;
                }
                Reason::Congruence(u, v) => {
                    if (x, y) != (u, v) && (x, y) != (v, u) {
                        return Err(rup::Refusal::Invalid);
                    }
                    let (s, t) = (
                        self.terms[x as usize].clone(),
                        self.terms[y as usize].clone(),
                    );
                    if s.symbol != t.symbol || s.arguments.len() != t.arguments.len() {
                        return Err(rup::Refusal::Invalid);
                    }
                    for (index, (&a, &b)) in s.arguments.iter().zip(&t.arguments).enumerate() {
                        if a == b {
                            continue;
                        }
                        path.push(index);
                        (node, literal) =
                            self.rewrite(closure, node, literal, root, path, a, b, depth + 1)?;
                        path.pop();
                    }
                }
            }
        }
        Ok((node, literal))
    }
    /// Derives a lemma's clause, or a subclause of it.
    fn lemma(&mut self, lemma: &theory::Lemma) -> Result<usize, rup::Refusal> {
        let premises: BTreeSet<u32> = lemma.edges.iter().copied().collect();
        let reduced = self.reduced;
        let closure = closure_of(reduced, &premises, &mut self.work)?;
        let node = match lemma.conclusion {
            theory::Conclusion::Equality(id) => {
                let (a, b) = equality(&reduced.atoms, id)?;
                let start = self.witness(Witness::Equality(a, vec![]))?;
                self.rewrite(&closure, start, 0, Root::Right, &mut vec![], a, b, 0)?
                    .0
            }
            theory::Conclusion::Predicate {
                antecedent,
                consequent,
            } => {
                let a = reduced
                    .atoms
                    .get(antecedent as usize)
                    .ok_or(rup::Refusal::Invalid)?;
                let b = reduced
                    .atoms
                    .get(consequent as usize)
                    .ok_or(rup::Refusal::Invalid)?;
                if a.predicate == u32::MAX
                    || a.predicate != b.predicate
                    || a.arguments.len() != b.arguments.len()
                {
                    return Err(rup::Refusal::Invalid);
                }
                let chains = a.arguments.iter().map(|&x| (x, vec![])).collect();
                let mut node = self.witness(Witness::Predicate(a.predicate, chains))?;
                let mut literal = 1;
                for (index, (&x, &y)) in a.arguments.iter().zip(&b.arguments).enumerate() {
                    (node, literal) = self.rewrite(
                        &closure,
                        node,
                        literal,
                        Root::Argument(index),
                        &mut vec![],
                        x,
                        y,
                        0,
                    )?;
                }
                node
            }
        };
        let node = self.factor_all(node)?;
        let literals = self.encode(&self.clauses[node])?;
        let expected = lemma.literals();
        if literals
            .iter()
            .any(|literal| expected.binary_search(literal).is_err())
        {
            return Err(rup::Refusal::Invalid);
        }
        Ok(node)
    }
}

fn subset(sorted: &[u32], of: &[u32]) -> bool {
    sorted
        .iter()
        .all(|literal| of.binary_search(literal).is_ok())
}

/// Expands a refutation of `solve` into an EPR certificate over the original clauses
/// (`original` is the prepared problem `reduced` was built from). Each derived clause is a
/// subclause of its refutation node's clause; a resolution whose pivot a premise lacks keeps
/// that premise.
pub fn expand(
    original: &[Clause],
    reduced: &Reduction,
    refutation: &rup::Refutation,
    lemmas: &[theory::Lemma],
    limits: proof::Limits,
) -> Result<String, rup::Refusal> {
    if refutation.nodes.len() > limits.nodes {
        return Err(rup::Refusal::Resource);
    }
    let mut writer = Writer {
        reduced,
        terms: reduced.terms.clone(),
        term_ids: reduced
            .terms
            .iter()
            .enumerate()
            .map(|(id, term)| ((term.symbol, term.arguments.clone()), id as u32))
            .collect(),
        atom_ids: reduced
            .atoms
            .iter()
            .enumerate()
            .map(|(id, atom)| (atom.clone(), id as u32))
            .collect(),
        problem: original.len(),
        witnesses: vec![],
        witness_ids: BTreeMap::new(),
        inputs: BTreeMap::new(),
        clauses: vec![],
        header: String::from("(fang-epr-proof 1\n  (theory"),
        body: String::new(),
        work: theory::Work {
            remaining: limits.operations,
            deadline: limits
                .deadline
                .unwrap_or_else(|| Instant::now() + Duration::from_secs(30)),
        },
        bytes: limits.bytes,
        nodes: limits.nodes,
    };
    if writer.term_ids.len() != reduced.terms.len() || writer.atom_ids.len() != reduced.atoms.len()
    {
        return Err(rup::Refusal::Invalid);
    }
    let mut keep = vec![false; refutation.nodes.len()];
    let mut pending = vec![refutation.root];
    while let Some(id) = pending.pop() {
        writer.work.tick()?;
        let node = refutation.nodes.get(id).ok_or(rup::Refusal::Invalid)?;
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
    let mut references: Vec<Option<usize>> = vec![None; refutation.nodes.len()];
    let mut cited = BTreeMap::new();
    for (id, node) in refutation.nodes.iter().enumerate() {
        if !keep[id] {
            continue;
        }
        let reference = match node.rule {
            rup::Rule::Input(index) => {
                if let Some(&reference) = cited.get(&index) {
                    reference
                } else {
                    let reference = if index < reduced.clauses.len() {
                        let source = reduced.clauses[index].input;
                        let clause =
                            writer.convert(original.get(source).ok_or(rup::Refusal::Invalid)?)?;
                        let input = writer.input(source, clause)?;
                        writer.factor_all(input)?
                    } else {
                        let lemma = lemmas
                            .get(index - reduced.clauses.len())
                            .ok_or(rup::Refusal::Invalid)?;
                        writer.lemma(lemma)?
                    };
                    cited.insert(index, reference);
                    reference
                }
            }
            rup::Rule::Resolve {
                left,
                right,
                variable,
            } => {
                let left = references[left].ok_or(rup::Refusal::Invalid)?;
                let right = references[right].ok_or(rup::Refusal::Invalid)?;
                let a = writer.encode(&writer.clauses[left])?;
                let b = writer.encode(&writer.clauses[right])?;
                let i = a.iter().position(|literal| literal >> 1 == variable);
                let j = b.iter().position(|literal| literal >> 1 == variable);
                match (i, j) {
                    (Some(i), Some(j)) => {
                        let resolved = writer.resolve(left, i, right, j)?;
                        writer.factor_all(resolved)?
                    }
                    (None, _) => left,
                    (Some(_), None) => right,
                }
            }
        };
        let mut literals = writer.encode(&writer.clauses[reference])?;
        literals.sort_unstable();
        literals.dedup();
        if !subset(&literals, &node.clause) {
            return Err(rup::Refusal::Invalid);
        }
        references[id] = Some(reference);
    }
    let root = references[refutation.root].ok_or(rup::Refusal::Invalid)?;
    if !writer.clauses[root].is_empty() {
        return Err(rup::Refusal::Invalid);
    }
    let mut text = writer.header;
    text.push_str(")\n");
    text.push_str(&writer.body);
    let _ = writeln!(text, "  (final {root}))");
    if text.len() > limits.bytes {
        return Err(rup::Refusal::Resource);
    }
    Ok(text)
}

/// For model transport: per function symbol, the cells that some term fixes, as (argument
/// classes, value class). The class of `f(s..)` is the value of `f` at the classes of `s..`;
/// two terms fixing one cell differently refuse.
pub fn function_cells(
    reduced: &Reduction,
    classes: &[u32],
) -> Result<BTreeMap<u32, BTreeMap<Vec<u32>, u32>>, rup::Refusal> {
    if classes.len() != reduced.terms.len() {
        return Err(rup::Refusal::Invalid);
    }
    let mut cells = BTreeMap::<u32, BTreeMap<Vec<u32>, u32>>::new();
    for (id, term) in reduced.terms.iter().enumerate() {
        let mut key = vec![];
        for &argument in &term.arguments {
            key.push(
                *classes
                    .get(argument as usize)
                    .ok_or(rup::Refusal::Invalid)?,
            );
        }
        let table = cells.entry(term.symbol).or_default();
        if let Some(&value) = table.get(&key) {
            if value != classes[id] {
                return Err(rup::Refusal::Invalid);
            }
        } else {
            table.insert(key, classes[id]);
        }
    }
    Ok(cells)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cdcl;
    use fang_equality_inference_core::Literal as InputLiteral;

    // Constants a = 0, b = 1, c = 2, d = 3; f = 4 unary, g = 5 binary; predicate p = 0 unary.
    const FUNCTIONS: [usize; 6] = [0, 0, 0, 0, 1, 2];
    const PREDICATES: [usize; 1] = [1];
    fn k(id: u32) -> Term {
        Term::Fun(id, vec![])
    }
    fn f(term: Term) -> Term {
        Term::Fun(4, vec![term])
    }
    fn g(left: Term, right: Term) -> Term {
        Term::Fun(5, vec![left, right])
    }
    fn eq(positive: bool, left: Term, right: Term) -> InputLiteral {
        InputLiteral {
            positive,
            atom: Atom::Equal(left, right),
        }
    }
    fn p(positive: bool, term: Term) -> InputLiteral {
        InputLiteral {
            positive,
            atom: Atom::Predicate(0, vec![term]),
        }
    }
    fn limits(atoms: usize) -> cdcl::Limits {
        cdcl::Limits {
            proof: rup::Limits {
                atoms,
                nodes: 1_000_000,
                literals: 20_000_000,
                operations: 400_000_000,
                deadline: None,
            },
            trace_units: 20_000_000,
            sat_literals: 10_000_000,
            conflicts: 1_000_000,
            deadline: Instant::now() + Duration::from_secs(20),
        }
    }
    fn reduced(clauses: &[Clause]) -> Reduction {
        reduce(clauses, &FUNCTIONS, &PREDICATES, &Limits::default()).unwrap()
    }
    fn solved(reduced: &Reduction) -> theory::Candidate {
        solve(reduced, &limits(reduced.atoms.len()), 10_000, 16).unwrap()
    }
    fn expanded(
        clauses: &[Clause],
        reduced: &Reduction,
        proof: &rup::Refutation,
        lemmas: &[theory::Lemma],
    ) -> Result<String, rup::Refusal> {
        expand(clauses, reduced, proof, lemmas, proof::Limits::default())
    }

    #[test]
    fn variables_and_wrong_signatures_refuse() {
        let variable = vec![vec![eq(true, f(Term::Var(0)), k(0))]];
        assert_eq!(
            reduce(&variable, &FUNCTIONS, &PREDICATES, &Limits::default()),
            Err(Refusal::Unsupported("positive-arity function"))
        );
        let arity = vec![vec![eq(true, Term::Fun(4, vec![k(0), k(1)]), k(0))]];
        assert_eq!(
            reduce(&arity, &FUNCTIONS, &PREDICATES, &Limits::default()),
            Err(Refusal::Invalid("function signature"))
        );
        let deep = vec![vec![eq(true, (0..30).fold(k(0), |t, _| f(t)), k(1))]];
        assert_eq!(
            reduce(&deep, &FUNCTIONS, &PREDICATES, &Limits::default()),
            Err(Refusal::Resource("term depth"))
        );
        let few = Limits {
            terms: 2,
            ..Limits::default()
        };
        assert_eq!(
            reduce(
                &[vec![eq(true, f(k(0)), k(1))]],
                &FUNCTIONS,
                &PREDICATES,
                &few
            ),
            Err(Refusal::Resource("terms"))
        );
    }

    #[test]
    fn congruence_refutation_expands_and_corruptions_refuse() {
        // f(a) = b, f(c) = d, a = c, b != d.
        let clauses = vec![
            vec![eq(true, f(k(0)), k(1))],
            vec![eq(true, f(k(2)), k(3))],
            vec![eq(true, k(0), k(2))],
            vec![eq(false, k(1), k(3))],
        ];
        let reduced = reduced(&clauses);
        let theory::Candidate::Refutation { proof, lemmas } = solved(&reduced) else {
            panic!("expected a refutation");
        };
        let text = expanded(&clauses, &reduced, &proof, &lemmas).unwrap();
        assert!(text.starts_with("(fang-epr-proof 1\n  (theory"));
        assert!(text.contains("(paramodulate "));
        assert!(text.ends_with("))\n") && text.contains("  (final "));
        // Without a necessary premise a lemma's conclusion is not explained; a redundant one may
        // go, since a subclause of the lemma still serves.
        let mut refused = 0;
        for (index, lemma) in lemmas.iter().enumerate() {
            for drop in 0..lemma.edges.len() {
                let mut corrupt = lemmas.clone();
                corrupt[index].edges.remove(drop);
                if let Err(error) = expanded(&clauses, &reduced, &proof, &corrupt) {
                    assert_eq!(error, rup::Refusal::Invalid);
                    refused += 1;
                }
            }
        }
        assert!(refused > 0);
        // A lemma claiming a conclusion its premises do not give refuses.
        let mut swapped = lemmas.clone();
        for lemma in &mut swapped {
            if let theory::Conclusion::Equality(id) = &mut lemma.conclusion {
                *id = reduced.atoms.len() as u32 - 1 - *id;
            }
        }
        assert!(expanded(&clauses, &reduced, &proof, &swapped).is_err());
        // A term table that no longer matches the input clauses refuses.
        let mut wrong = reduced.clone();
        let compound = wrong
            .terms
            .iter()
            .position(|term| !term.arguments.is_empty())
            .unwrap();
        wrong.terms[compound].symbol = 5;
        wrong.terms[compound].arguments.push(0);
        assert_eq!(
            expanded(&clauses, &wrong, &proof, &lemmas),
            Err(rup::Refusal::Invalid)
        );
        // Refutation nodes claiming clauses the derivation does not give refuse.
        let mut forged = proof.clone();
        for node in &mut forged.nodes {
            if matches!(node.rule, rup::Rule::Input(_)) {
                node.clause = vec![u32::MAX - 1];
            }
        }
        assert_eq!(
            expanded(&clauses, &reduced, &forged, &lemmas),
            Err(rup::Refusal::Invalid)
        );
    }

    #[test]
    fn eager_lemmas_follow_the_possible_values() {
        // g(f(a), b) = c, with f(a) = d or f(a) = a, g(d, b) = a and g(a, b) = a, refutes c != a.
        let clauses = vec![
            vec![eq(true, g(f(k(0)), k(1)), k(2))],
            vec![eq(true, f(k(0)), k(3)), eq(true, f(k(0)), k(0))],
            vec![eq(true, g(k(3), k(1)), k(0))],
            vec![eq(true, g(k(0), k(1)), k(0))],
            vec![eq(false, k(2), k(0))],
        ];
        let reduced = reduced(&clauses);
        assert!(reduced.atoms.len() > reduced.input_atoms);
        assert!(reduced.lemmas.iter().any(|lemma| lemma.edges.len() == 2));
        let theory::Candidate::Refutation { proof, lemmas } = solved(&reduced) else {
            panic!("expected a refutation");
        };
        let text = expanded(&clauses, &reduced, &proof, &lemmas).unwrap();
        assert!(text.contains("(path"));
        let limited = Limits {
            eager: 3,
            ..Limits::default()
        };
        let few = reduce(&clauses, &FUNCTIONS, &PREDICATES, &limited).unwrap();
        assert_eq!(few.lemmas.len(), 3);
        // Truncated eager lemmas change the search, not the result.
        let theory::Candidate::Refutation { proof, lemmas } = solved(&few) else {
            panic!("expected a refutation");
        };
        expanded(&clauses, &few, &proof, &lemmas).unwrap();
    }

    #[test]
    fn predicate_congruence_through_a_function() {
        // p(f(a)), a = b, ~p(f(b)).
        let clauses = vec![
            vec![p(true, f(k(0)))],
            vec![eq(true, k(0), k(1))],
            vec![p(false, f(k(1)))],
        ];
        let reduced = reduced(&clauses);
        let theory::Candidate::Refutation { proof, lemmas } = solved(&reduced) else {
            panic!("expected a refutation");
        };
        let text = expanded(&clauses, &reduced, &proof, &lemmas).unwrap();
        assert!(text.contains("(argument 0) (path 0)"));
    }

    /// Whether an interpretation of a, b and f over one to three elements, with p, satisfies the
    /// clauses (whose terms use only a, b and f).
    fn small_model_exists(clauses: &[Clause]) -> bool {
        fn value(term: &Term, constants: &[usize; 2], table: &[usize]) -> usize {
            match term {
                Term::Fun(4, args) => table[value(&args[0], constants, table)],
                Term::Fun(id, _) => constants[*id as usize],
                Term::Var(_) => unreachable!(),
            }
        }
        for size in 1..=3usize {
            for code in 0..size.pow(2 + size as u32) * (1 << size) {
                let mut rest = code;
                let mut digit = |base: usize| {
                    let value = rest % base;
                    rest /= base;
                    value
                };
                let constants = [digit(size), digit(size)];
                let table: Vec<usize> = (0..size).map(|_| digit(size)).collect();
                let predicate: Vec<bool> = (0..size).map(|_| digit(2) == 1).collect();
                let satisfied = clauses.iter().all(|clause| {
                    clause.iter().any(|literal| {
                        let truth = match &literal.atom {
                            Atom::Equal(l, r) => {
                                value(l, &constants, &table) == value(r, &constants, &table)
                            }
                            Atom::Predicate(_, args) => {
                                predicate[value(&args[0], &constants, &table)]
                            }
                        };
                        truth == literal.positive
                    })
                });
                if satisfied {
                    return true;
                }
            }
        }
        false
    }

    #[test]
    fn random_ground_problems_give_sound_refutations_and_coherent_models() {
        let terms = [k(0), k(1), f(k(0)), f(k(1)), f(f(k(0))), f(f(k(1)))];
        let mut random = 0x2545_f491_u32;
        let mut next = |bound: u32| {
            random ^= random << 13;
            random ^= random >> 17;
            random ^= random << 5;
            random % bound
        };
        let (mut refuted, mut models) = (0, 0);
        for _ in 0..1500 {
            let count = 3 + next(6) as usize;
            let mut clauses = vec![];
            for _ in 0..count {
                let width = 1 + next(2) as usize;
                let mut clause = vec![];
                for _ in 0..width {
                    let positive = next(2) == 0;
                    let left = terms[next(6) as usize].clone();
                    if next(4) == 0 {
                        clause.push(p(positive, left));
                    } else {
                        clause.push(eq(positive, left, terms[next(6) as usize].clone()));
                    }
                }
                clauses.push(clause);
            }
            let reduced = reduced(&clauses);
            match solved(&reduced) {
                theory::Candidate::Refutation { proof, lemmas } => {
                    assert!(!small_model_exists(&clauses), "{clauses:?}");
                    let text = expanded(&clauses, &reduced, &proof, &lemmas).unwrap();
                    assert!(text.contains("  (final "));
                    refuted += 1;
                }
                theory::Candidate::Assignment { values, classes } => {
                    function_cells(&reduced, &classes).unwrap();
                    for (id, atom) in reduced.atoms.iter().enumerate() {
                        if atom.predicate == u32::MAX {
                            let same = classes[atom.arguments[0] as usize]
                                == classes[atom.arguments[1] as usize];
                            assert_eq!(values[id], same);
                        }
                    }
                    for clause in &reduced.clauses {
                        assert!(clause.literals.iter().any(|&literal| {
                            values[(literal >> 1) as usize] == (literal & 1 == 0)
                        }));
                    }
                    let elements = classes.iter().max().unwrap() + 1;
                    assert!(elements > 3 || small_model_exists(&clauses), "{clauses:?}");
                    models += 1;
                }
            }
        }
        assert!(refuted > 200 && models > 200, "{refuted} {models}");
    }
}
