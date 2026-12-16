// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Clauses keep the exact literal order, equation orientation and variable numbering the checker computes, so
//! every derived clause is the claimed clause of its certificate step. Variables are numbered 0, 1, 2, ... by
//! first occurrence; an input clause also records its original variable numbers.

use crate::term::{Bank, Head, TermId};

pub type Id = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Atom {
    /// A predicate atom, stored as a bank term whose head is `functions + predicate`.
    Pred(TermId),
    /// An equation, left side first, as stated.
    Eq(TermId, TermId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Lit {
    pub positive: bool,
    pub atom: Atom,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Root {
    Argument(u16),
    Left,
    Right,
}

/// A position in a literal: the predicate argument or equation side, then argument indexes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pos {
    pub literal: u16,
    pub root: Root,
    pub path: Vec<u16>,
}

#[derive(Clone, Debug)]
pub enum Rule<P = Pos, I = Vec<u32>> {
    /// Clause `index` of the prepared problem; `original[x]` is the input's own number for internal variable x.
    Input { index: usize, original: I },
    /// The checker's `factor`: literal `second` removed after unifying it with literal `first`.
    Factor { parent: Id, first: u16, second: u16 },
    /// The checker's `eq-resolve` on negative equation `pivot`.
    EqRes { parent: Id, pivot: u16 },
    /// The checker's `resolve`, `left` renamed to even and `right` to odd variables.
    Resolve {
        left: Id,
        left_lit: u16,
        right: Id,
        right_lit: u16,
    },
    /// The checker's `paramodulate` with a unifier (superposition).
    Para {
        source: Id,
        pivot: u16,
        reverse: bool,
        target: Id,
        pos: P,
    },
    /// The checker's `paramodulate` with a match of a unit equation into the target (demodulation); `pivot` is 0.
    Demod {
        source: Id,
        pivot: u16,
        reverse: bool,
        target: Id,
        pos: P,
    },
    /// Equality factoring, written to certificates as an eq-factor node. Off by default in search.
    EqFactor { parent: Id, first: u16, second: u16 },
    /// A split component asserted under the name literal `name` (`avatar=on` only); variables numbered by first
    /// occurrence. The version-8 format cannot state it.
    Component { name: u32 },
}

impl<P, I> Rule<P, I> {
    /// Change the two variable-size payloads without changing parents or pivots.
    fn map_data<Q, J>(
        self,
        position: impl FnOnce(P) -> Q,
        input: impl FnOnce(I) -> J,
    ) -> Rule<Q, J> {
        match self {
            Rule::Input { index, original } => Rule::Input {
                index,
                original: input(original),
            },
            Rule::Factor {
                parent,
                first,
                second,
            } => Rule::Factor {
                parent,
                first,
                second,
            },
            Rule::EqRes { parent, pivot } => Rule::EqRes { parent, pivot },
            Rule::Resolve {
                left,
                left_lit,
                right,
                right_lit,
            } => Rule::Resolve {
                left,
                left_lit,
                right,
                right_lit,
            },
            Rule::Para {
                source,
                pivot,
                reverse,
                target,
                pos,
            } => Rule::Para {
                source,
                pivot,
                reverse,
                target,
                pos: position(pos),
            },
            Rule::Demod {
                source,
                pivot,
                reverse,
                target,
                pos,
            } => Rule::Demod {
                source,
                pivot,
                reverse,
                target,
                pos: position(pos),
            },
            Rule::EqFactor {
                parent,
                first,
                second,
            } => Rule::EqFactor {
                parent,
                first,
                second,
            },
            Rule::Component { name } => Rule::Component { name },
        }
    }

    pub fn parents(&self) -> Vec<Id> {
        match self {
            Rule::Input { .. } | Rule::Component { .. } => vec![],
            Rule::Factor { parent, .. }
            | Rule::EqRes { parent, .. }
            | Rule::EqFactor { parent, .. } => vec![*parent],
            Rule::Resolve { left, right, .. } => vec![*left, *right],
            Rule::Para { source, target, .. } | Rule::Demod { source, target, .. } => {
                vec![*source, *target]
            }
        }
    }

    /// The parents of `parents`, in the same order, without allocating: the first `count` entries of the array.
    pub fn parent_array(&self) -> ([Id; 2], usize) {
        match *self {
            Rule::Input { .. } | Rule::Component { .. } => ([0, 0], 0),
            Rule::Factor { parent, .. }
            | Rule::EqRes { parent, .. }
            | Rule::EqFactor { parent, .. } => ([parent, 0], 1),
            Rule::Resolve { left, right, .. } => ([left, right], 2),
            Rule::Para { source, target, .. } | Rule::Demod { source, target, .. } => {
                ([source, target], 2)
            }
        }
    }

    /// Replace every parent by its image under `map`, for a compaction of the clause store.
    pub fn remap_parents(&mut self, map: impl Fn(Id) -> Id) {
        match self {
            Rule::Input { .. } | Rule::Component { .. } => {}
            Rule::Factor { parent, .. }
            | Rule::EqRes { parent, .. }
            | Rule::EqFactor { parent, .. } => *parent = map(*parent),
            Rule::Resolve { left, right, .. } => {
                *left = map(*left);
                *right = map(*right);
            }
            Rule::Para { source, target, .. } | Rule::Demod { source, target, .. } => {
                *source = map(*source);
                *target = map(*target);
            }
        }
    }

    pub fn name(&self) -> &'static str {
        match self {
            Rule::Input { .. } => "input",
            Rule::Component { .. } => "component",
            Rule::Factor { .. } => "factor",
            Rule::EqRes { .. } => "eq-resolve",
            Rule::Resolve { .. } => "resolve",
            Rule::Para { .. } => "superposition",
            Rule::Demod { .. } => "demodulation",
            Rule::EqFactor { .. } => "equality-factoring",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    New,
    Passive,
    Active,
    Deleted,
}

/// Selection and maximality, computed when a clause is selected as given clause.
#[derive(Clone, Debug, Default)]
pub struct Eligibility {
    pub selected: Option<u16>,
    pub maximal: Vec<bool>,
    pub strictly_maximal: Vec<bool>,
}

/// What a clause can take part in, computed when it becomes active, so that pairs where no unification can
/// succeed are skipped without changing which inferences are made.
#[derive(Clone, Debug, Default)]
pub struct Filter {
    /// Top symbols of the subterms superposition may rewrite, sorted.
    pub into_symbols: Vec<u32>,
    /// Top symbols of the equation sides superposition may rewrite with, sorted.
    pub from_symbols: Vec<u32>,
    /// Some equation side superposition may rewrite with is a variable.
    pub from_variable: bool,
    /// Predicate symbol (u32::MAX for an equation) and sign of each literal resolution may use, sorted.
    pub resolution_keys: Vec<(u32, bool)>,
    /// Every non-variable position of each literal, as `positions` lists them, shared with the inference loops.
    pub positions: Vec<std::rc::Rc<Vec<(Pos, TermId)>>>,
    /// For each literal, the term order of an equation's left side against its right and of its right against its
    /// left; `(Equal, Equal)` for a predicate literal, whose entry is never read. Both are fixed once the clause
    /// exists, so the inference loops read them here instead of comparing again.
    pub sides: Vec<(crate::kbo::Cmp, crate::kbo::Cmp)>,
    /// Literal and symbol features for the subsumption tests.
    pub summary: crate::term_index::Summary,
    /// The fingerprint of each subterm of `positions`, in the same order, for superposition's unification test.
    pub prints: Vec<std::rc::Rc<[crate::term_index::Fingerprint]>>,
    /// The fingerprints of each literal's atom (`term_index::atom_prints`), for resolution's unification test.
    pub atom_prints: Vec<[crate::term_index::Fingerprint; 2]>,
}

/// A range of literals or argument indices in one of the search's buffers.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Span {
    start: u32,
    len: u32,
}

impl Span {
    fn appended(start: usize, len: usize) -> Option<Self> {
        let start = u32::try_from(start).ok()?;
        let len = u32::try_from(len).ok()?;
        start.checked_add(len)?;
        Some(Self { start, len })
    }

    fn compact<T: Copy>(&mut self, data: &mut [T], write: &mut u32) {
        if !self.is_empty() && self.start != *write {
            debug_assert!(self.start > *write);
            data.copy_within(self.range(), *write as usize);
        }
        self.start = *write;
        *write += self.len;
    }

    pub fn len(self) -> usize {
        self.len as usize
    }

    pub fn is_empty(self) -> bool {
        self.len == 0
    }

    fn range(self) -> std::ops::Range<usize> {
        self.start as usize..self.start as usize + self.len as usize
    }
}

#[test]
fn span_end_must_fit_the_compaction_cursor() {
    let end = u32::MAX as usize;
    assert!(Span::appended(end, 0).is_some());
    assert!(Span::appended(end - 1, 1).is_some());
    assert!(Span::appended(end, 1).is_none());
    assert!(Span::appended(1, end).is_none());
}

/// A rule records only a span for the argument indices. The owning search
/// materializes an ordinary position for replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoredPos {
    literal: u16,
    root: Root,
    path: Span,
}

pub type StoredRule = Rule<StoredPos, Box<[u32]>>;

/// Clause literals and proof paths in insertion order. A deleted clause can
/// still be a proof ancestor, so releasing its literals keeps its path intact.
#[derive(Debug, Default)]
pub(crate) struct LitStore {
    lits: Vec<Lit>,
    paths: Vec<u16>,
    released: usize,
}

impl LitStore {
    /// Check both ranges before appending anything.
    pub fn push(&mut self, lits: &[Lit], rule: Rule) -> Option<(Span, StoredRule)> {
        let span = Span::appended(self.lits.len(), lits.len())?;
        let path = match &rule {
            Rule::Para { pos, .. } | Rule::Demod { pos, .. } => {
                Span::appended(self.paths.len(), pos.path.len())?
            }
            _ => Span::default(),
        };
        let stored = rule.map_data(
            |pos| {
                self.paths.extend_from_slice(&pos.path);
                StoredPos {
                    literal: pos.literal,
                    root: pos.root,
                    path,
                }
            },
            Vec::into_boxed_slice,
        );
        self.lits.extend_from_slice(lits);
        Some((span, stored))
    }

    pub fn materialize(&self, rule: &StoredRule) -> Rule {
        rule.clone().map_data(
            |pos| Pos {
                literal: pos.literal,
                root: pos.root,
                path: self.paths[pos.path.range()].to_vec(),
            },
            |numbers| numbers.into_vec(),
        )
    }

    pub fn len(&self) -> usize {
        self.lits.len()
    }

    /// A discarded range occupies space until collection, but collection visits no literals in it.
    pub fn release(&mut self, span: &mut Span) {
        self.released += std::mem::take(span).len();
    }

    pub fn live_len(&self) -> usize {
        self.len() - self.released
    }

    /// The order of the surviving records is the order in which the search appended their literals.
    /// A released or empty span may point anywhere. Reset it before shrinking the buffer.
    pub fn compact(&mut self, clauses: &mut [ClauseRec]) {
        let mut write = 0u32;
        let mut path_write = 0u32;
        for record in clauses {
            record.lits.compact(&mut self.lits, &mut write);
            if let Rule::Para { pos, .. } | Rule::Demod { pos, .. } = &mut record.rule {
                pos.path.compact(&mut self.paths, &mut path_write);
            }
        }
        self.released = 0;
        self.lits.truncate(write as usize);
        self.lits.shrink_to_fit();
        self.paths.truncate(path_write as usize);
        self.paths.shrink_to_fit();
    }
}

impl std::ops::Index<Span> for LitStore {
    type Output = [Lit];

    fn index(&self, span: Span) -> &[Lit] {
        &self.lits[span.range()]
    }
}

impl std::ops::IndexMut<Span> for LitStore {
    fn index_mut(&mut self, span: Span) -> &mut [Lit] {
        &mut self.lits[span.range()]
    }
}

/// Allocated when a clause is selected. Eligibility precedes filter construction.
#[derive(Clone, Debug)]
pub struct GivenData {
    pub eligibility: Eligibility,
    pub filter: Option<Filter>,
}

#[derive(Clone, Debug)]
pub struct ClauseRec {
    /// The clause's literals in the search's `LitStore`.
    pub lits: Span,
    pub rule: StoredRule,
    pub weight: u32,
    pub depth: u32,
    pub vars: u32,
    pub state: State,
    pub given: Option<Box<GivenData>>,
    /// Position in the order of activation, from 1; 0 while never active.
    pub activation: u32,
    /// Some ancestor, or the clause itself, is a goal input.
    pub goal: bool,
    /// SInE level: 0 for a goal ancestor, else the least level of an input ancestor (u32::MAX when unreached).
    pub level: u32,
}

impl ClauseRec {
    pub fn filter(&self) -> Option<&Filter> {
        self.given.as_ref()?.filter.as_ref()
    }
}

/// The atom with each term replaced by its image under `map`, for a compaction of the term bank.
pub fn remap_atom(atom: Atom, map: &[TermId]) -> Atom {
    match atom {
        Atom::Pred(term) => Atom::Pred(map[term as usize]),
        Atom::Eq(left, right) => Atom::Eq(map[left as usize], map[right as usize]),
    }
}

/// The literal with each term replaced by its image under `map`.
pub fn remap_lit(literal: Lit, map: &[TermId]) -> Lit {
    Lit {
        positive: literal.positive,
        atom: remap_atom(literal.atom, map),
    }
}

pub fn atom_terms(atom: Atom) -> (TermId, Option<TermId>) {
    match atom {
        Atom::Pred(term) => (term, None),
        Atom::Eq(left, right) => (left, Some(right)),
    }
}

/// Weight, the largest argument height (an argument of a predicate atom counts from its own root), and the number
/// of distinct variables (the largest variable plus one, since numbering is dense).
pub fn measure(bank: &Bank, lits: &[Lit]) -> (u32, u32, u32) {
    let mut weight: u32 = 0;
    let mut depth = 0;
    let mut count = 0;
    for literal in lits {
        match literal.atom {
            Atom::Pred(term) => {
                weight = weight.saturating_add(bank.weight(term));
                depth = depth.max(bank.depth(term).saturating_sub(1));
                count = count.max(bank.var_bound(term));
            }
            Atom::Eq(left, right) => {
                weight = weight
                    .saturating_add(bank.weight(left))
                    .saturating_add(bank.weight(right));
                depth = depth.max(bank.depth(left)).max(bank.depth(right));
                count = count.max(bank.var_bound(left)).max(bank.var_bound(right));
            }
        }
    }
    (weight, depth, count)
}

/// The positions `positions` lists for one literal, in the same order, written into buffers reused between
/// calls: each entry is the subterm, its root and its path as a range of `paths`.
#[derive(Default)]
pub struct PositionBuffer {
    pub entries: Vec<(TermId, Root, u32, u32)>,
    paths: Vec<u16>,
    path: Vec<u16>,
}

impl PositionBuffer {
    pub fn fill(&mut self, bank: &Bank, literal: Lit) {
        self.entries.clear();
        self.paths.clear();
        match literal.atom {
            Atom::Pred(term) => {
                for (argument, &child) in bank.args(term).iter().enumerate() {
                    self.path.clear();
                    self.walk(bank, child, Root::Argument(argument as u16));
                }
            }
            Atom::Eq(left, right) => {
                for (root, term) in [(Root::Left, left), (Root::Right, right)] {
                    self.path.clear();
                    self.walk(bank, term, root);
                }
            }
        }
    }

    fn walk(&mut self, bank: &Bank, term: TermId, root: Root) {
        if bank.as_var(term).is_some() {
            return;
        }
        let start = self.paths.len() as u32;
        self.paths.extend_from_slice(&self.path);
        self.entries
            .push((term, root, start, self.path.len() as u32));
        for (index, &child) in bank.args(term).iter().enumerate() {
            self.path.push(index as u16);
            self.walk(bank, child, root);
            self.path.pop();
        }
    }

    /// The position of entry `entry` in literal `literal`, as `positions` writes it.
    pub fn pos(&self, entry: usize, literal: u16) -> Pos {
        let (_, root, start, length) = self.entries[entry];
        Pos {
            literal,
            root,
            path: self.paths[start as usize..(start + length) as usize].to_vec(),
        }
    }
}

/// Whether the atoms are equal, equations also up to symmetry.
pub fn same_atom_symmetric(a: Atom, b: Atom) -> bool {
    match (a, b) {
        (Atom::Eq(s, t), Atom::Eq(u, v)) => (s == u && t == v) || (s == v && t == u),
        _ => a == b,
    }
}

/// The predicate symbol of an atom, or None for an equation.
pub fn predicate_head(bank: &Bank, atom: Atom) -> Option<u32> {
    match atom {
        Atom::Pred(term) => match bank.head(term) {
            Head::Sym(symbol) => Some(symbol),
            Head::Var(_) => None,
        },
        Atom::Eq(..) => None,
    }
}

/// Every non-variable position of a literal with its subterm, in left-to-right preorder.
pub fn positions(bank: &Bank, index: u16, literal: Lit) -> Vec<(Pos, TermId)> {
    let mut found = Vec::new();
    let roots: Vec<(Root, TermId)> = match literal.atom {
        Atom::Pred(term) => bank
            .args(term)
            .iter()
            .enumerate()
            .map(|(argument, &child)| (Root::Argument(argument as u16), child))
            .collect(),
        Atom::Eq(left, right) => vec![(Root::Left, left), (Root::Right, right)],
    };
    for (root, term) in roots {
        let mut path = Vec::new();
        walk(bank, term, index, root, &mut path, &mut found);
    }
    found
}

fn walk(
    bank: &Bank,
    term: TermId,
    literal: u16,
    root: Root,
    path: &mut Vec<u16>,
    found: &mut Vec<(Pos, TermId)>,
) {
    if bank.as_var(term).is_some() {
        return;
    }
    found.push((
        Pos {
            literal,
            root,
            path: path.clone(),
        },
        term,
    ));
    for (index, &child) in bank.args(term).iter().enumerate() {
        path.push(index as u16);
        walk(bank, child, literal, root, path, found);
        path.pop();
    }
}

/// The subterm at `pos` below its root term.
pub fn subterm(bank: &Bank, literal: Lit, root: Root, path: &[u16]) -> Option<TermId> {
    let mut term = match (literal.atom, root) {
        (Atom::Pred(atom), Root::Argument(index)) => *bank.args(atom).get(index as usize)?,
        (Atom::Eq(left, _), Root::Left) => left,
        (Atom::Eq(_, right), Root::Right) => right,
        _ => return None,
    };
    for &index in path {
        term = *bank.args(term).get(index as usize)?;
    }
    Some(term)
}
