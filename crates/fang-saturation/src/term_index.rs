// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Term indexes that narrow candidate lists: discrimination trees for generalization retrieval (demodulation,
//! forward subsumption, subsumption resolution), clause summaries for subsumption, and fingerprints for
//! unification. Each drops only candidates that the exact check would reject, and the exact check still runs on
//! every candidate that is kept.

use crate::clause::{Atom, Lit, Pos, Root};
use crate::term::{Bank, Head, TermId};

/// The code of a variable in a flattened term and in a fingerprint.
pub const VARIABLE: u32 = u32::MAX;
/// Fingerprint code of a position below a variable: it may or may not exist in an instance.
const BELOW: u32 = u32::MAX - 1;
/// Fingerprint code of a position that exists in no instance.
const ABSENT: u32 = u32::MAX - 2;

/// Terms in preorder: each item is a symbol (or `VARIABLE`) and the index just after its subterm, so every subterm
/// is a range of the items; `terms` holds the subterm of each item.
#[derive(Debug, Default)]
pub struct Flat {
    pub items: Vec<(u32, u32)>,
    pub terms: Vec<TermId>,
    stack: Vec<TermId>,
}

impl Flat {
    pub fn clear(&mut self) {
        self.items.clear();
        self.terms.clear();
    }

    pub fn push_term(&mut self, bank: &Bank, term: TermId) {
        // A term's node count is its weight, unless the weight saturated: then the ends are counted.
        if bank.weight(term) == u32::MAX {
            self.push_counted(bank, term);
            return;
        }
        self.stack.clear();
        self.stack.push(term);
        while let Some(term) = self.stack.pop() {
            let at = self.items.len() as u32;
            match bank.head(term) {
                Head::Var(_) => self.items.push((VARIABLE, at + 1)),
                Head::Sym(symbol) => {
                    self.items.push((symbol, at + bank.weight(term)));
                    self.stack.extend(bank.args(term).iter().rev());
                }
            }
            self.terms.push(term);
        }
    }

    fn push_counted(&mut self, bank: &Bank, term: TermId) {
        let at = self.items.len();
        self.terms.push(term);
        match bank.head(term) {
            Head::Var(_) => self.items.push((VARIABLE, at as u32 + 1)),
            Head::Sym(symbol) => {
                self.items.push((symbol, 0));
                for &child in bank.args(term) {
                    self.push_counted(bank, child);
                }
                self.items[at].1 = self.items.len() as u32;
            }
        }
    }

    /// The arguments of an atom in order: those of a predicate atom, or the two sides of an equation, reversed
    /// with `swap`. This is the order in which `PositionBuffer` lists the positions of a literal.
    pub fn push_atom_args(&mut self, bank: &Bank, atom: Atom, swap: bool) {
        match atom {
            Atom::Pred(term) => {
                if bank.as_var(term).is_none() {
                    for &child in bank.args(term) {
                        self.push_term(bank, child);
                    }
                }
            }
            Atom::Eq(left, right) => {
                let (first, second) = if swap { (right, left) } else { (left, right) };
                self.push_term(bank, first);
                self.push_term(bank, second);
            }
        }
    }

    /// The position of item `at` in literal `literal` whose atom's arguments were pushed by `push_atom_args`
    /// without `swap`, as `PositionBuffer::pos` writes it.
    pub fn pos(&self, atom: Atom, literal: u16, at: usize) -> Pos {
        let mut root: u16 = 0;
        let mut start = 0;
        while self.items[start].1 as usize <= at {
            start = self.items[start].1 as usize;
            root += 1;
        }
        let mut path = Vec::new();
        let mut node = start;
        while node != at {
            let mut child = node + 1;
            let mut index: u16 = 0;
            while self.items[child].1 as usize <= at {
                child = self.items[child].1 as usize;
                index += 1;
            }
            path.push(index);
            node = child;
        }
        let root = match atom {
            Atom::Pred(_) => Root::Argument(root),
            Atom::Eq(..) if root == 0 => Root::Left,
            Atom::Eq(..) => Root::Right,
        };
        Pos {
            literal,
            root,
            path,
        }
    }
}

#[derive(Debug)]
struct Node<E> {
    /// The child reached by a pattern variable, 0 when there is none.
    star: u32,
    /// Children by symbol, sorted by symbol.
    edges: Vec<(u32, u32)>,
    entries: Vec<E>,
}

impl<E> Node<E> {
    fn new() -> Self {
        Self {
            star: 0,
            edges: Vec::new(),
            entries: Vec::new(),
        }
    }
}

/// An imperfect discrimination tree: patterns are stored as their preorder symbol sequence with every variable as
/// one wildcard, under a root chosen by the caller. Retrieval of the generalizations of a query returns every
/// pattern that matches it, and possibly non-linear patterns that do not.
#[derive(Debug)]
pub struct DiscTree<E> {
    /// Node 0 is unused, so that 0 can mean "no child".
    nodes: Vec<Node<E>>,
    roots: Vec<u32>,
    stack: Vec<(u32, u32)>,
    entries: usize,
}

impl<E> Default for DiscTree<E> {
    fn default() -> Self {
        Self {
            nodes: vec![Node::new()],
            roots: Vec::new(),
            stack: Vec::new(),
            entries: 0,
        }
    }
}

impl<E: Copy> DiscTree<E> {
    fn new_node(&mut self) -> u32 {
        self.nodes.push(Node::new());
        (self.nodes.len() - 1) as u32
    }

    /// Store `entry` under root `root` at the end of the path `pattern` (only the codes are read). Returns the leaf.
    pub fn insert(&mut self, root: usize, pattern: &[(u32, u32)], entry: E) -> u32 {
        if root >= self.roots.len() {
            self.roots.resize(root + 1, 0);
        }
        if self.roots[root] == 0 {
            self.roots[root] = self.new_node();
        }
        let mut node = self.roots[root];
        for &(code, _) in pattern {
            node = if code == VARIABLE {
                match self.nodes[node as usize].star {
                    0 => {
                        let child = self.new_node();
                        self.nodes[node as usize].star = child;
                        child
                    }
                    child => child,
                }
            } else {
                match self.nodes[node as usize]
                    .edges
                    .binary_search_by_key(&code, |&(symbol, _)| symbol)
                {
                    Ok(at) => self.nodes[node as usize].edges[at].1,
                    Err(at) => {
                        let child = self.new_node();
                        self.nodes[node as usize].edges.insert(at, (code, child));
                        child
                    }
                }
            };
        }
        self.nodes[node as usize].entries.push(entry);
        self.entries += 1;
        node
    }

    /// Append to `out` the entries of every pattern under `root` that generalizes the query `items[from..to]`, a
    /// sequence of whole subterms whose ends index `items`. Entries come grouped by leaf, not in insertion order.
    pub fn generalizations(
        &mut self,
        root: usize,
        items: &[(u32, u32)],
        from: usize,
        to: usize,
        out: &mut Vec<E>,
    ) {
        let start = self.roots.get(root).copied().unwrap_or(0);
        if start == 0 {
            return;
        }
        let mut stack = std::mem::take(&mut self.stack);
        stack.clear();
        stack.push((start, from as u32));
        while let Some((node, at)) = stack.pop() {
            let node = &self.nodes[node as usize];
            let at = at as usize;
            if at >= to {
                out.extend_from_slice(&node.entries);
                continue;
            }
            let (code, end) = items[at];
            if node.star != 0 {
                stack.push((node.star, end));
            }
            if code != VARIABLE
                && let Ok(edge) = node
                    .edges
                    .binary_search_by_key(&code, |&(symbol, _)| symbol)
            {
                stack.push((node.edges[edge].1, at as u32 + 1));
            }
        }
        self.stack = stack;
    }

    /// Keep only the entries of `leaf` for which `keep` holds.
    pub fn retain(&mut self, leaf: u32, keep: impl FnMut(&E) -> bool) {
        let entries = &mut self.nodes[leaf as usize].entries;
        let before = entries.len();
        entries.retain(keep);
        self.entries -= before - entries.len();
    }

    /// Replace every entry by its image under `map`, in place, for a compaction of the clause store.
    pub fn remap(&mut self, mut map: impl FnMut(E) -> E) {
        for node in &mut self.nodes {
            for entry in &mut node.entries {
                *entry = map(*entry);
            }
        }
    }

    /// The number of stored entries.
    pub fn len(&self) -> usize {
        self.entries
    }

    pub fn is_empty(&self) -> bool {
        self.entries == 0
    }
}

/// Features of a clause for subsumption: literal counts, symbol counts and symbol bit sets, by sign (index 1 for
/// positive literals). Under multiset subsumption the instance of the general clause is a sub-multiset of the
/// special clause, so none of these can be larger in the general clause.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Summary {
    literals: [u16; 2],
    symbols: [u32; 2],
    bits: [u64; 2],
}

/// The bit of a symbol in a bit set (equality has its own symbol, `u32::MAX`).
fn symbol_bit(symbol: u32) -> u64 {
    1 << (symbol.wrapping_mul(0x9e37_79b9) >> 26)
}

fn add_term(bank: &Bank, term: TermId, symbols: &mut u32, bits: &mut u64) {
    if let Head::Sym(symbol) = bank.head(term) {
        *symbols = symbols.saturating_add(1);
        *bits |= symbol_bit(symbol);
        for &child in bank.args(term) {
            add_term(bank, child, symbols, bits);
        }
    }
}

impl Summary {
    pub fn of(bank: &Bank, lits: &[Lit]) -> Self {
        let mut summary = Summary::default();
        for literal in lits {
            let sign = usize::from(literal.positive);
            summary.literals[sign] = summary.literals[sign].saturating_add(1);
            let (symbols, bits) = (&mut summary.symbols[sign], &mut summary.bits[sign]);
            match literal.atom {
                Atom::Pred(term) => add_term(bank, term, symbols, bits),
                Atom::Eq(left, right) => {
                    *bits |= symbol_bit(u32::MAX);
                    add_term(bank, left, symbols, bits);
                    add_term(bank, right, symbols, bits);
                }
            }
        }
        summary
    }

    /// Add a literal whose atom's arguments `items` were written by `Flat::push_atom_args`: summing the literals
    /// of a clause this way gives what `of` gives.
    pub fn add_literal(&mut self, bank: &Bank, literal: Lit, items: &[(u32, u32)]) {
        let sign = usize::from(literal.positive);
        self.literals[sign] = self.literals[sign].saturating_add(1);
        let (symbols, bits) = (&mut self.symbols[sign], &mut self.bits[sign]);
        match literal.atom {
            Atom::Pred(term) => {
                if let Head::Sym(symbol) = bank.head(term) {
                    *symbols = symbols.saturating_add(1);
                    *bits |= symbol_bit(symbol);
                }
            }
            Atom::Eq(..) => *bits |= symbol_bit(u32::MAX),
        }
        for &(code, _) in items {
            if code != VARIABLE {
                *symbols = symbols.saturating_add(1);
                *bits |= symbol_bit(code);
            }
        }
    }

    /// False only when a clause with this summary cannot subsume (multiset subsumption) one with `special`'s.
    pub fn may_subsume(&self, special: &Summary) -> bool {
        (0..2).all(|sign| {
            self.literals[sign] <= special.literals[sign]
                && self.symbols[sign] <= special.symbols[sign]
                && self.bits[sign] & !special.bits[sign] == 0
        })
    }

    /// The symbols of the clause, both signs together.
    pub fn all_bits(&self) -> u64 {
        self.bits[0] | self.bits[1]
    }
}

/// The codes at positions ε, 1, 2, 3, 1.1, 1.2, 2.1 and 2.2 of a term: a symbol, `VARIABLE`, `BELOW` (under a
/// variable) or `ABSENT` (no such position in any instance).
pub type Fingerprint = [u32; 8];

fn code(bank: &Bank, term: TermId) -> u32 {
    match bank.head(term) {
        Head::Var(_) => VARIABLE,
        Head::Sym(symbol) => symbol,
    }
}

pub fn fingerprint(bank: &Bank, term: TermId) -> Fingerprint {
    let Head::Sym(symbol) = bank.head(term) else {
        let mut print = [BELOW; 8];
        print[0] = VARIABLE;
        return print;
    };
    let mut print = [ABSENT; 8];
    print[0] = symbol;
    let args = bank.args(term);
    for (slot, &child) in args.iter().take(3).enumerate() {
        print[1 + slot] = code(bank, child);
    }
    for (parent, slot) in [(0, 4), (1, 6)] {
        let Some(&child) = args.get(parent) else {
            continue;
        };
        if bank.as_var(child).is_some() {
            print[slot] = BELOW;
            print[slot + 1] = BELOW;
            continue;
        }
        for (offset, &grandchild) in bank.args(child).iter().take(2).enumerate() {
            print[slot + offset] = code(bank, grandchild);
        }
    }
    print
}

fn compatible(a: u32, b: u32) -> bool {
    a == b
        || a == BELOW
        || b == BELOW
        || (a != ABSENT && b != ABSENT && (a == VARIABLE || b == VARIABLE))
}

/// False only when no substitution unifies two terms with these fingerprints (the variables of the two terms may
/// be shared or kept apart: the test reads only which positions hold which symbols).
pub fn unifiable(a: &Fingerprint, b: &Fingerprint) -> bool {
    a.iter().zip(b).all(|(&x, &y)| compatible(x, y))
}

/// The fingerprints `prints_unifiable` compares for an atom: a predicate atom's term (twice), or an equation's
/// two sides.
pub fn atom_prints(bank: &Bank, atom: Atom) -> [Fingerprint; 2] {
    match atom {
        Atom::Pred(term) => {
            let print = fingerprint(bank, term);
            [print, print]
        }
        Atom::Eq(left, right) => [fingerprint(bank, left), fingerprint(bank, right)],
    }
}

/// False only when the atoms, with fingerprints from `atom_prints`, cannot unify positionally, as `unify_atoms`
/// unifies them.
pub fn prints_unifiable(
    a: Atom,
    a_prints: &[Fingerprint; 2],
    b: Atom,
    b_prints: &[Fingerprint; 2],
) -> bool {
    match (a, b) {
        (Atom::Pred(_), Atom::Pred(_)) => unifiable(&a_prints[0], &b_prints[0]),
        (Atom::Eq(..), Atom::Eq(..)) => {
            unifiable(&a_prints[0], &b_prints[0]) && unifiable(&a_prints[1], &b_prints[1])
        }
        _ => false,
    }
}

#[cfg(test)]
#[path = "term_index_tests.rs"]
pub(crate) mod tests;
