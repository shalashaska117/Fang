// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Hash-consed terms: equal terms have equal identifiers. Function symbols keep their numbers; predicate p is
//! stored as symbol `functions + p`, so a predicate atom is an ordinary term of the bank.

pub type TermId = u32;
const NONE: u32 = u32::MAX;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Head {
    Var(u32),
    Sym(u32),
}

#[derive(Clone, Copy, Debug)]
struct Node {
    head: Head,
    start: u32,
    len: u32,
    /// Node count of the tree, saturating; every symbol and variable weighs 1.
    weight: u32,
    /// Height of the tree; a leaf has height 1.
    depth: u32,
    /// One more than the largest variable of the tree, saturating; 0 when the term is ground.
    vars: u32,
    /// The interning hash of the head and arguments (`hash_of`).
    hash: u32,
}

/// Terms are interned through an open-addressing table of node identifiers. Identifiers are assigned in creation
/// order, so the table and its hash pick only where a term is looked up, never which identifier it gets.
#[derive(Default)]
pub struct Bank {
    nodes: Vec<Node>,
    args: Vec<TermId>,
    /// Node identifiers by hash, linear probing, `NONE` when empty; a power of two at most half full.
    table: Vec<u32>,
    vars: Vec<TermId>,
    /// Nodes ever interned, compacted ones included (`compact`); the work count reads it, so that a compaction
    /// does not give back work already done.
    created: u64,
}

const MULTIPLIER: u64 = 0x9e37_79b9_7f4a_7c15;

fn hash_of(head: Head, args: &[TermId]) -> u32 {
    let mut hash = match head {
        Head::Var(variable) => u64::from(variable) << 1,
        Head::Sym(symbol) => (u64::from(symbol) << 1) | 1,
    }
    .wrapping_mul(MULTIPLIER);
    for &argument in args {
        hash = (hash.rotate_left(26) ^ u64::from(argument)).wrapping_mul(MULTIPLIER);
    }
    hash ^= hash >> 29;
    hash = hash.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    (hash >> 32) as u32
}

impl Bank {
    pub fn new() -> Self {
        Self::default()
    }

    fn intern(&mut self, head: Head, args: &[TermId]) -> TermId {
        if (self.nodes.len() + 1) * 2 > self.table.len() {
            self.grow();
        }
        let hash = hash_of(head, args);
        let mask = self.table.len() - 1;
        let mut slot = hash as usize & mask;
        loop {
            let at = self.table[slot];
            if at == NONE {
                break;
            }
            let node = &self.nodes[at as usize];
            if node.hash == hash
                && node.head == head
                && node.len as usize == args.len()
                && self.args[node.start as usize..(node.start + node.len) as usize]
                    .iter()
                    .zip(args)
                    .all(|(a, b)| a == b)
            {
                return at;
            }
            slot = (slot + 1) & mask;
        }
        let mut weight: u32 = 1;
        let mut depth = 0;
        let mut vars = match head {
            Head::Var(variable) => variable.saturating_add(1),
            Head::Sym(_) => 0,
        };
        for &argument in args {
            let child = &self.nodes[argument as usize];
            weight = weight.saturating_add(child.weight);
            depth = depth.max(child.depth);
            vars = vars.max(child.vars);
        }
        let start = self.args.len() as u32;
        self.args.extend_from_slice(args);
        let id = self.nodes.len() as u32;
        self.nodes.push(Node {
            head,
            start,
            len: args.len() as u32,
            weight,
            depth: depth + 1,
            vars,
            hash,
        });
        self.table[slot] = id;
        self.created += 1;
        id
    }

    /// Doubles the table and places every node again by its stored hash.
    fn grow(&mut self) {
        let size = (self.table.len() * 2).max(1024);
        self.table.clear();
        self.table.resize(size, NONE);
        let mask = size - 1;
        for (id, node) in self.nodes.iter().enumerate() {
            let mut slot = node.hash as usize & mask;
            while self.table[slot] != NONE {
                slot = (slot + 1) & mask;
            }
            self.table[slot] = id as u32;
        }
    }

    pub fn var(&mut self, variable: u32) -> TermId {
        let index = variable as usize;
        if index < self.vars.len() && self.vars[index] != NONE {
            return self.vars[index];
        }
        if index >= self.vars.len() {
            self.vars.resize(index + 1, NONE);
        }
        let id = self.intern(Head::Var(variable), &[]);
        self.vars[index] = id;
        id
    }

    pub fn app(&mut self, symbol: u32, args: &[TermId]) -> TermId {
        self.intern(Head::Sym(symbol), args)
    }

    pub fn head(&self, term: TermId) -> Head {
        self.nodes[term as usize].head
    }

    pub fn args(&self, term: TermId) -> &[TermId] {
        let node = &self.nodes[term as usize];
        &self.args[node.start as usize..(node.start + node.len) as usize]
    }

    pub fn arg(&self, term: TermId, index: usize) -> TermId {
        self.args(term)[index]
    }

    pub fn weight(&self, term: TermId) -> u32 {
        self.nodes[term as usize].weight
    }

    pub fn depth(&self, term: TermId) -> u32 {
        self.nodes[term as usize].depth
    }

    pub fn ground(&self, term: TermId) -> bool {
        self.nodes[term as usize].vars == 0
    }

    /// One more than the largest variable of `term`, 0 when it is ground; saturating, so a term whose largest variable
    /// is `u32::MAX` also gives `u32::MAX`.
    pub fn var_bound(&self, term: TermId) -> u32 {
        self.nodes[term as usize].vars
    }

    pub fn as_var(&self, term: TermId) -> Option<u32> {
        match self.head(term) {
            Head::Var(variable) => Some(variable),
            Head::Sym(_) => None,
        }
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// Nodes ever interned: `len` until a compaction, and never less afterwards.
    pub fn created(&self) -> u64 {
        self.created
    }

    /// Keep the nodes marked in `live`, every variable node and every subterm of a kept node, in their order, and drop
    /// the others. Returns the new identifier of each old one, `u32::MAX` for a dropped node. Identifiers keep their
    /// relative order, so a comparison of two kept identifiers answers as before, and a kept term is the same term
    /// under its new one.
    pub fn compact(&mut self, live: &mut [bool]) -> Vec<TermId> {
        let count = self.nodes.len();
        for &variable in &self.vars {
            if variable != NONE {
                live[variable as usize] = true;
            }
        }
        // Arguments are interned before their term, so one pass from the last node marks every subterm.
        for id in (0..count).rev() {
            if live[id] {
                let node = self.nodes[id];
                for &argument in &self.args[node.start as usize..(node.start + node.len) as usize] {
                    live[argument as usize] = true;
                }
            }
        }
        let mut map = vec![NONE; count];
        let (mut kept, mut kept_args) = (0usize, 0usize);
        for id in 0..count {
            if !live[id] {
                continue;
            }
            let mut node = self.nodes[id];
            // Kept arguments move down to `kept_args`, never above where they are read.
            for offset in 0..node.len as usize {
                let argument = self.args[node.start as usize + offset];
                self.args[kept_args + offset] = map[argument as usize];
            }
            node.start = kept_args as u32;
            node.hash = hash_of(
                node.head,
                &self.args[kept_args..kept_args + node.len as usize],
            );
            kept_args += node.len as usize;
            self.nodes[kept] = node;
            map[id] = kept as u32;
            kept += 1;
        }
        self.nodes.truncate(kept);
        self.args.truncate(kept_args);
        self.nodes.shrink_to_fit();
        self.args.shrink_to_fit();
        let mut size = 1024;
        while (kept + 1) * 2 > size {
            size *= 2;
        }
        // A table of the same size is cleared in place; otherwise the old one goes before the new one is built.
        if size == self.table.len() {
            self.table.fill(NONE);
        } else {
            self.table = Vec::new();
            self.table = vec![NONE; size];
        }
        let mask = size - 1;
        for (id, node) in self.nodes.iter().enumerate() {
            let mut slot = node.hash as usize & mask;
            while self.table[slot] != NONE {
                slot = (slot + 1) & mask;
            }
            self.table[slot] = id as u32;
        }
        for variable in self.vars.iter_mut().filter(|variable| **variable != NONE) {
            *variable = map[*variable as usize];
        }
        map
    }

    /// Whether `variable` occurs in `term`.
    pub fn contains_var(&self, term: TermId, variable: u32) -> bool {
        if variable >= self.var_bound(term) && self.var_bound(term) != u32::MAX {
            return false;
        }
        match self.head(term) {
            Head::Var(other) => other == variable,
            Head::Sym(_) => self
                .args(term)
                .iter()
                .any(|&child| self.contains_var(child, variable)),
        }
    }

    /// Variable occurrences of `term`, appended in left-to-right order.
    pub fn collect_vars(&self, term: TermId, found: &mut Vec<u32>) {
        if self.ground(term) {
            return;
        }
        match self.head(term) {
            Head::Var(variable) => found.push(variable),
            Head::Sym(_) => {
                for &child in self.args(term) {
                    self.collect_vars(child, found);
                }
            }
        }
    }

    /// Import a Fang term; `rename` maps each source variable to its internal number.
    pub fn import(
        &mut self,
        term: &fang::syntax::Term,
        rename: &mut dyn FnMut(u32) -> u32,
    ) -> TermId {
        match term {
            fang::syntax::Term::Var(variable) => {
                let internal = rename(*variable);
                self.var(internal)
            }
            fang::syntax::Term::Fun(symbol, arguments) => {
                let mut children = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    children.push(self.import(argument, rename));
                }
                self.app(*symbol, &children)
            }
        }
    }

    /// Export a term; `rename` maps each internal variable to its certificate number.
    pub fn export(&self, term: TermId, rename: &dyn Fn(u32) -> u32) -> fang::syntax::Term {
        match self.head(term) {
            Head::Var(variable) => fang::syntax::Term::Var(rename(variable)),
            Head::Sym(symbol) => fang::syntax::Term::Fun(
                symbol,
                self.args(term)
                    .iter()
                    .map(|&child| self.export(child, rename))
                    .collect(),
            ),
        }
    }
}

#[cfg(test)]
#[path = "shared_term_tests.rs"]
mod shared_term_tests;
