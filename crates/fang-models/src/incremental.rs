// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Incremental finite model search: one solver carries consecutive domain sizes, as in Paradox (Claessen and
//! Sörensson, "New Techniques that Improve MACE-style Finite Model Finding", 2003).
//!
//! Each sort has its own size. Growing a sort adds the new cells and the new ground instances and keeps every clause
//! already added, learned clauses included: a ground instance over the old elements is the same clause at every
//! larger size. Only "every cell has a value" depends on the size, so that clause carries the negation of a bound
//! literal of the value's sort, and the solver assumes the bound literal of each sort's current size. When the sort
//! grows, the old bound literal is set false for good, which retires the old clauses and the learned clauses that
//! used it. Sizes of one solver only grow, so no instance over elements beyond a sort's size is ever present.
//!
//! With `sort_sizes`, a monotone sort (see `sorts`) may stay smaller than the others. On an unsatisfiable answer the
//! failed bound literals name the sorts whose size the refutation used: monotone sorts among them below the common
//! size grow first; otherwise the common size is refuted (Reger, Suda and Voronkov, "Finding Finite Models in
//! Multi-Sorted First-Order Logic", SAT 2016, grow the sorts of the failed assumptions in the same way). The model of
//! the original problem has the largest size: each smaller monotone sort is extended by copying its element 0, which
//! keeps every clause true. The caller still evaluates the original formulas on it.
//!
//! The common size `N` is refuted when the failed bound literals belong to sorts of size `N` only: then no model
//! where every sort has `N` elements exists. A model with larger sorts restricts to an assignment of the current
//! clauses (values beyond a sort's size make every value literal of the cell false, and the bound literal is then
//! false too), and a model with a smaller monotone sort extends to its current size; an unsatisfiable answer without
//! failed bound literals therefore excludes every size from `N` on.
//!
//! Scheduling follows the installed engine (`search::search`): each size gets a conflict budget. The main line is
//! one solver that moves on to the next size when the current one is refuted or uses up its budget; a size it leaves
//! unrefuted is revisited later by a solver of its own, with a doubled budget each pass.

use crate::flatten::{Flat, FlatClause};
use crate::sat::{self, Lit, Outcome, Solver};
use crate::search::{Model, Search, Signature};
use crate::sorts::{self, Sorts};
use std::time::Instant;

pub struct Options {
    pub from: u32,
    pub to: u32,
    pub deadline: Instant,
    /// Conflicts a size gets before it is set aside; the budget doubles on every pass.
    pub initial_conflicts: u64,
    /// Ground literals one solver may hold.
    pub literal_budget: usize,
    /// Bytes all solvers together may plan for.
    pub memory_bytes: u64,
    pub trace: bool,
    /// Infer separate sorts (otherwise one sort).
    pub sorts: bool,
    /// Give monotone sorts their own sizes (otherwise every sort has the common size).
    pub sort_sizes: bool,
    /// Reset the branching heuristic when a solver moves to the next common size.
    pub reset_heuristics: bool,
}

pub struct Answer {
    pub search: Search,
    /// The size of each sort at a model; empty otherwise.
    pub sizes: Vec<u32>,
    /// A sort smaller than the model's domain was extended by copying an element.
    pub extended: bool,
    pub sorts: usize,
    pub monotone: usize,
}

/// Values below this count get pairwise at-most-one clauses; larger values join a sequential counter (Sinz, CP 2005)
/// whose first auxiliary covers all of them, so the encoding grows one value at a time.
const PAIRWISE: u32 = 16;

/// Maximum number of cells to extract per table. In compact mode we retain the solver's
/// argument extents and never materialize the copies of zero.
pub(crate) const MODEL_CELLS: u64 = 1 << 22;
/// Model extraction reads the deadline once per this many table cells.
const EXTRACT_STRIDE: u64 = 1 << 16;

/// Variables of one symbol, row-major over its extents (arguments, then the value for a function).
#[derive(Default)]
struct Table {
    extents: Vec<u32>,
    vars: Vec<u32>,
}

impl Table {
    fn index(&self, coordinates: &[u32]) -> usize {
        coordinates
            .iter()
            .zip(&self.extents)
            .fold(0usize, |index, (&coordinate, &extent)| {
                index * extent as usize + coordinate as usize
            })
    }

    /// Re-lay the table over larger extents; old entries keep their variables, new ones take fresh numbers from
    /// `next`.
    fn grow(&mut self, extents: Vec<u32>, next: &mut u64) -> Option<()> {
        let mut total = 1usize;
        for &extent in &extents {
            total = total.checked_mul(extent as usize)?;
        }
        let mut vars = Vec::with_capacity(total);
        let mut coordinates = vec![0u32; extents.len()];
        let old = !self.vars.is_empty();
        for _ in 0..total {
            let inside = old
                && coordinates
                    .iter()
                    .zip(&self.extents)
                    .all(|(&coordinate, &extent)| coordinate < extent);
            if inside {
                vars.push(self.vars[self.index(&coordinates)]);
            } else {
                vars.push(u32::try_from(*next).ok()?);
                *next += 1;
            }
            for position in (0..coordinates.len()).rev() {
                coordinates[position] += 1;
                if coordinates[position] < extents[position] {
                    break;
                }
                coordinates[position] = 0;
            }
        }
        self.extents = extents;
        self.vars = vars;
        Some(())
    }
}

/// What every solver of one search shares: the sorts and the per-clause data the grounding needs.
struct Shape<'a> {
    compact: bool,
    signature: &'a Signature,
    clauses: &'a [FlatClause],
    options: &'a Options,
    sorts: Sorts,
    /// Sorts with a size of their own (monotone sorts under `sort_sizes`).
    own: Vec<bool>,
    ceiling: Vec<u32>,
    groups: Vec<Vec<usize>>,
    caps: Vec<Vec<u32>>,
    sort_clauses: Vec<Vec<usize>>,
    function_users: Vec<Vec<usize>>,
    predicate_users: Vec<Vec<usize>>,
}

fn users(positions: &[Vec<u32>], count: usize) -> Vec<Vec<usize>> {
    let mut output = vec![Vec::new(); count];
    for (symbol, sorts) in positions.iter().enumerate() {
        let mut seen = sorts.clone();
        seen.sort_unstable();
        seen.dedup();
        for sort in seen {
            output[sort as usize].push(symbol);
        }
    }
    output
}

impl<'a> Shape<'a> {
    fn new(signature: &'a Signature, clauses: &'a [FlatClause], options: &'a Options) -> Self {
        let sorts = sorts::infer(signature, clauses, options.sorts);
        let own: Vec<bool> = (0..sorts.count)
            .map(|sort| options.sort_sizes && sorts.monotone[sort])
            .collect();
        let mut groups = vec![Vec::new(); sorts.count];
        let mut ceiling = vec![u32::MAX; signature.functions.len()];
        for (symbol, &arity) in signature.functions.iter().enumerate() {
            if arity == 0 && signature.active_functions[symbol] {
                let sort = sorts.functions[symbol][0] as usize;
                ceiling[symbol] = groups[sort].len() as u32;
                groups[sort].push(symbol);
            }
        }
        // A variable that a negated `c = x` binds to a constant ranges up to the constant's ceiling: every larger
        // value makes that literal true.
        let caps = clauses
            .iter()
            .map(|clause| {
                let mut cap = vec![u32::MAX; clause.variables as usize];
                for literal in &clause.literals {
                    if let Flat::Function {
                        positive: false,
                        symbol,
                        arguments,
                        value,
                    } = literal
                        && arguments.is_empty()
                    {
                        let bound = ceiling[*symbol as usize].saturating_add(1);
                        cap[*value as usize] = cap[*value as usize].min(bound);
                    }
                }
                cap
            })
            .collect();
        let sort_clauses = users(&sorts.variables, sorts.count);
        let function_users = users(&sorts.functions, sorts.count);
        let predicate_users = users(&sorts.predicates, sorts.count);
        Shape {
            compact: false,
            signature,
            clauses,
            options,
            own,
            ceiling,
            groups,
            caps,
            sort_clauses,
            function_users,
            predicate_users,
            sorts,
        }
    }

    /// The first sizes of a solver whose common size is `main`.
    fn initial(&self, main: u32) -> Vec<u32> {
        self.own
            .iter()
            .map(|&own| if own { 1 } else { main })
            .collect()
    }

    /// Estimated stored literals and planned bytes of the whole instance at the given sizes.
    fn estimate(&self, sizes: &[u32]) -> Option<(u64, u64)> {
        let mut literals = 0u64;
        let mut variables = 0u64;
        for positions in &self.sorts.functions {
            if positions.is_empty() {
                continue;
            }
            let arity = positions.len() - 1;
            let mut cells = 1u64;
            for &position in &positions[..arity] {
                cells = cells.checked_mul(u64::from(sizes[position as usize]))?;
            }
            let values = u64::from(sizes[positions[arity] as usize]);
            let pairwise = values.min(u64::from(PAIRWISE));
            let mut per_cell = values + 1 + pairwise * pairwise.saturating_sub(1);
            if values > u64::from(PAIRWISE) {
                per_cell += 2 * u64::from(PAIRWISE) + 6 * (values - u64::from(PAIRWISE));
            }
            literals = literals.checked_add(cells.checked_mul(per_cell)?)?;
            variables = variables.checked_add(cells.checked_mul(2 * values)?)?;
        }
        for positions in &self.sorts.predicates {
            let mut cells = 1u64;
            for &position in positions {
                cells = cells.checked_mul(u64::from(sizes[position as usize]))?;
            }
            variables = variables.checked_add(cells)?;
        }
        for (index, clause) in self.clauses.iter().enumerate() {
            let mut instances = 1u64;
            for (variable, &position) in self.sorts.variables[index].iter().enumerate() {
                let range = sizes[position as usize].min(self.caps[index][variable]);
                instances = instances.checked_mul(u64::from(range))?;
            }
            literals =
                literals.checked_add(instances.checked_mul(clause.literals.len() as u64)?)?;
        }
        let bytes = literals
            .saturating_mul(16)
            .saturating_add(variables.saturating_mul(96));
        Some((literals, bytes))
    }

    /// Planned bytes, or None when the instance passes the literal budget or the memory budget alone.
    fn needed(&self, sizes: &[u32]) -> Option<u64> {
        self.estimate(sizes)
            .filter(|&(literals, bytes)| {
                literals <= self.options.literal_budget as u64 && bytes <= self.options.memory_bytes
            })
            .map(|(_, bytes)| bytes)
    }
}

enum Step {
    Model(Model, bool),
    /// The common size has no model.
    Refuted,
    /// The conflict budget is spent.
    Deferred,
    /// No model from the common size on.
    Exhausted,
    Stop(&'static str),
}

struct Engine<'s, 'a> {
    shape: &'s Shape<'a>,
    sizes: Vec<u32>,
    /// Sizes to grow to before the next solve.
    planned: Vec<u32>,
    /// The common size; every sort without a size of its own has it, every other sort at most it.
    main: u32,
    solver: Solver,
    next: u64,
    functions: Vec<Table>,
    ladders: Vec<Table>,
    predicates: Vec<Table>,
    bounds: Vec<Option<u32>>,
    bound_sort: Vec<(u32, usize)>,
    /// The sorts of the last refutation's failed bound literals.
    failed: Vec<usize>,
    instances: u64,
    /// The clauses without variables were added; they belong to no sort, so no growth adds them.
    closed: bool,
    /// Cell-bound literals made true by retired bounds since the last simplification.
    retired: u64,
}

impl<'s, 'a> Engine<'s, 'a> {
    fn new(shape: &'s Shape<'a>, main: u32) -> Self {
        let signature = shape.signature;
        // Nullary predicates have one cell from the start.
        let mut next = 0u64;
        let mut predicates: Vec<Table> = Vec::with_capacity(signature.predicates.len());
        for (symbol, &arity) in signature.predicates.iter().enumerate() {
            let mut table = Table::default();
            if arity == 0 && signature.active_predicates[symbol] {
                table.vars.push(next as u32);
                next += 1;
            }
            predicates.push(table);
        }
        let mut solver = Solver::new(next as usize);
        solver.literal_budget = shape.options.literal_budget;
        let count = shape.sorts.count;
        Engine {
            shape,
            sizes: vec![0; count],
            planned: shape.initial(main),
            main,
            solver,
            next,
            functions: (0..signature.functions.len())
                .map(|_| Table::default())
                .collect(),
            ladders: (0..signature.functions.len())
                .map(|_| Table::default())
                .collect(),
            predicates,
            bounds: vec![None; count],
            bound_sort: Vec::new(),
            failed: Vec::new(),
            instances: 0,
            closed: false,
            retired: 0,
        }
    }

    fn function_var(&self, symbol: usize, cell: usize, value: u32) -> u32 {
        let table = &self.functions[symbol];
        let values = *table.extents.last().unwrap() as usize;
        table.vars[cell * values + value as usize]
    }

    fn ladder_var(&self, symbol: usize, cell: usize, value: u32) -> u32 {
        let table = &self.ladders[symbol];
        let values = *table.extents.last().unwrap() as usize;
        table.vars[cell * values + (value - (PAIRWISE - 1)) as usize]
    }

    /// At most one value per cell, for value `value` added to a cell that has the values below it.
    fn at_most_one(&mut self, symbol: usize, cell: usize, value: u32) {
        let current = self.function_var(symbol, cell, value);
        if value < PAIRWISE {
            for earlier in 0..value {
                let other = self.function_var(symbol, cell, earlier);
                self.solver
                    .add_clause(&[sat::negative(other), sat::negative(current)]);
            }
            return;
        }
        let previous = self.ladder_var(symbol, cell, value - 1);
        if value == PAIRWISE {
            for earlier in 0..PAIRWISE {
                let other = self.function_var(symbol, cell, earlier);
                self.solver
                    .add_clause(&[sat::negative(other), sat::positive(previous)]);
            }
        }
        let own = self.ladder_var(symbol, cell, value);
        self.solver
            .add_clause(&[sat::negative(current), sat::negative(previous)]);
        self.solver
            .add_clause(&[sat::negative(current), sat::positive(own)]);
        self.solver
            .add_clause(&[sat::negative(previous), sat::positive(own)]);
    }

    /// Grow sort `sort` to `size` elements: new cells, cell constraints, symmetry clauses and ground instances.
    fn grow(&mut self, sort: usize, size: u32) -> Result<(), &'static str> {
        let shape = self.shape;
        let old = self.sizes[sort];
        if size <= old {
            return Ok(());
        }
        self.sizes[sort] = size;
        let mut old_extents: Vec<(usize, Vec<u32>)> = Vec::new();
        for &symbol in &shape.function_users[sort] {
            let extents: Vec<u32> = shape.sorts.functions[symbol]
                .iter()
                .map(|&position| self.sizes[position as usize])
                .collect();
            let values = *extents.last().unwrap();
            let mut ladder: Vec<u32> = extents.clone();
            *ladder.last_mut().unwrap() = values.saturating_sub(PAIRWISE - 1);
            old_extents.push((symbol, self.functions[symbol].extents.clone()));
            self.functions[symbol]
                .grow(extents, &mut self.next)
                .ok_or("instance size")?;
            self.ladders[symbol]
                .grow(ladder, &mut self.next)
                .ok_or("instance size")?;
        }
        for &symbol in &shape.predicate_users[sort] {
            let extents: Vec<u32> = shape.sorts.predicates[symbol]
                .iter()
                .map(|&position| self.sizes[position as usize])
                .collect();
            self.predicates[symbol]
                .grow(extents, &mut self.next)
                .ok_or("instance size")?;
        }
        let bound = u32::try_from(self.next).map_err(|_| "instance size")?;
        self.next += 1;
        if self.next > u64::from(u32::MAX / 2) {
            return Err("instance size");
        }
        let added = self.next as usize - self.solver.variables();
        self.solver.add_variables(added);
        self.bound_sort.push((bound, sort));
        // Cell constraints: at most one value for every new value of a cell, at least one value for every cell of
        // this sort's functions (the bound changed) and for every new cell of the others.
        for (symbol, previous) in old_extents {
            let value_sort = *shape.sorts.functions[symbol].last().unwrap() as usize;
            let extents = self.functions[symbol].extents.clone();
            let arity = extents.len() - 1;
            let values = extents[arity];
            let old_values = previous.last().copied().unwrap_or(0);
            let value_bound = if value_sort == sort {
                Some(bound)
            } else {
                self.bounds[value_sort]
            };
            let cells: usize = extents[..arity]
                .iter()
                .map(|&extent| extent as usize)
                .product();
            let mut coordinates = vec![0u32; arity];
            for cell in 0..cells {
                let known = !previous.is_empty()
                    && coordinates
                        .iter()
                        .zip(&previous)
                        .all(|(&coordinate, &extent)| coordinate < extent);
                let start = if known { old_values } else { 0 };
                for value in start..values {
                    self.at_most_one(symbol, cell, value);
                }
                if (value_sort == sort || !known)
                    && values > 0
                    && let Some(bound) = value_bound
                {
                    let mut clause: Vec<Lit> = (0..values)
                        .map(|value| sat::positive(self.function_var(symbol, cell, value)))
                        .collect();
                    clause.push(sat::negative(bound));
                    self.solver.add_clause(&clause);
                }
                for position in (0..arity).rev() {
                    coordinates[position] += 1;
                    if coordinates[position] < extents[position] {
                        break;
                    }
                    coordinates[position] = 0;
                }
            }
        }
        // Least-number symmetry over the constants of the sort, for the new values: constant number i of a sort is
        // at most i, and value d > 0 needs an earlier constant of the sort with value d - 1.
        let group = &shape.groups[sort];
        for value in old..size {
            for (position, &symbol) in group.iter().enumerate() {
                let own = self.function_var(symbol, 0, value);
                if value as usize > position {
                    self.solver.add_clause(&[sat::negative(own)]);
                } else if value >= 1 {
                    let mut clause = vec![sat::negative(own)];
                    for &earlier in &group[..position] {
                        clause.push(sat::positive(self.function_var(earlier, 0, value - 1)));
                    }
                    self.solver.add_clause(&clause);
                }
            }
        }
        for &clause in &shape.sort_clauses[sort] {
            self.ground(clause, sort, old)?;
        }
        if let Some(previous) = self.bounds[sort] {
            self.solver.add_clause(&[sat::negative(previous)]);
            // The cell bounds of the old size are now true; count them for the next simplification.
            for &symbol in &shape.function_users[sort] {
                if *shape.sorts.functions[symbol].last().unwrap() as usize == sort {
                    let table = &self.functions[symbol];
                    let cells = table.vars.len() / size as usize;
                    self.retired += cells as u64 * u64::from(old + 1);
                }
            }
        }
        self.bounds[sort] = Some(bound);
        Ok(())
    }

    /// Add the instances of a clause with some variable of `sort` at an element from `old` on.
    fn ground(&mut self, index: usize, sort: usize, old: u32) -> Result<(), &'static str> {
        let shape = self.shape;
        let clause = &shape.clauses[index];
        let count = clause.variables as usize;
        let variable_sorts = &shape.sorts.variables[index];
        let high: Vec<u32> = (0..count)
            .map(|variable| {
                self.sizes[variable_sorts[variable] as usize].min(shape.caps[index][variable])
            })
            .collect();
        if high.contains(&0) {
            return Ok(());
        }
        let pivots: Vec<usize> = (0..count)
            .filter(|&variable| variable_sorts[variable] as usize == sort)
            .collect();
        let mut literals: Vec<Lit> = Vec::new();
        // Split the new instances by their first variable of the sort at a new element.
        for (order, &pivot) in pivots.iter().enumerate() {
            let mut low = vec![0u32; count];
            let mut top = high.clone();
            for &earlier in &pivots[..order] {
                top[earlier] = top[earlier].min(old);
            }
            low[pivot] = old;
            if (0..count).any(|variable| low[variable] >= top[variable]) {
                continue;
            }
            let mut assignment = low.clone();
            loop {
                self.instances += 1;
                if self.instances.is_multiple_of(65536)
                    && crate::cli_io::past(shape.options.deadline)
                {
                    return Err("time");
                }
                literals.clear();
                if self.instance(clause, &assignment, &mut literals)
                    && !self.solver.add_clause(&literals)
                {
                    return Ok(());
                }
                let mut position = 0;
                while position < count {
                    assignment[position] += 1;
                    if assignment[position] < top[position] {
                        break;
                    }
                    assignment[position] = low[position];
                    position += 1;
                }
                if position == count {
                    break;
                }
            }
        }
        Ok(())
    }

    /// The literals of one ground instance; false when the instance is already true.
    fn instance(&self, clause: &FlatClause, assignment: &[u32], literals: &mut Vec<Lit>) -> bool {
        for literal in &clause.literals {
            match literal {
                Flat::Same {
                    positive,
                    left,
                    right,
                } => {
                    if (assignment[*left as usize] == assignment[*right as usize]) == *positive {
                        return false;
                    }
                }
                Flat::Predicate {
                    positive,
                    symbol,
                    arguments,
                } => {
                    let table = &self.predicates[*symbol as usize];
                    let mut index = 0usize;
                    for (&argument, &extent) in arguments.iter().zip(&table.extents) {
                        index = index * extent as usize + assignment[argument as usize] as usize;
                    }
                    let variable = table.vars[index];
                    literals.push(if *positive {
                        sat::positive(variable)
                    } else {
                        sat::negative(variable)
                    });
                }
                Flat::Function {
                    positive,
                    symbol,
                    arguments,
                    value,
                } => {
                    let symbol = *symbol as usize;
                    // A constant above its symmetry ceiling makes `c = a` false.
                    if arguments.is_empty()
                        && assignment[*value as usize] > self.shape.ceiling[symbol]
                    {
                        if *positive {
                            continue;
                        }
                        return false;
                    }
                    let table = &self.functions[symbol];
                    let mut index = 0usize;
                    for (&argument, &extent) in arguments.iter().zip(&table.extents) {
                        index = index * extent as usize + assignment[argument as usize] as usize;
                    }
                    let values = table.extents[arguments.len()] as usize;
                    let variable =
                        table.vars[index * values + assignment[*value as usize] as usize];
                    literals.push(if *positive {
                        sat::positive(variable)
                    } else {
                        sat::negative(variable)
                    });
                }
            }
        }
        true
    }

    /// Grow to the planned sizes, one sort at a time.
    fn apply(&mut self) -> Result<(), &'static str> {
        if !self.closed {
            self.closed = true;
            let mut literals = Vec::new();
            for clause in self
                .shape
                .clauses
                .iter()
                .filter(|clause| clause.variables == 0)
            {
                literals.clear();
                if self.instance(clause, &[], &mut literals) {
                    self.solver.add_clause(&literals);
                }
            }
        }
        for sort in 0..self.planned.len() {
            self.grow(sort, self.planned[sort])?;
        }
        // A retired bound satisfies its cell bounds and every learned clause that used it; dropping them keeps the
        // solver as lean as a fresh one at the new sizes.
        if self.retired > 0 {
            self.solver.simplify();
            self.retired = 0;
        }
        Ok(())
    }

    /// Each extracted table fits `MODEL_CELLS`; all cell vectors together with all retained solvers fit the
    /// search's planned byte budget. Without a smaller sort the tables are the grounded cells, which the instance
    /// bounds already limit. The supervisor still enforces the process's whole-memory limit.
    fn tables_fit(&self, other_bytes: u64) -> bool {
        let largest = self.sizes.iter().copied().max().unwrap_or(0).max(1);
        if self.sizes.iter().all(|&own| own == largest) {
            return true;
        }
        let size = u64::from(largest);
        let tables = self
            .shape
            .sorts
            .functions
            .iter()
            .filter(|positions| !positions.is_empty())
            .map(|positions| {
                (
                    &positions[..positions.len() - 1],
                    std::mem::size_of::<u32>() as u64,
                )
            })
            .chain(
                self.shape
                    .sorts
                    .predicates
                    .iter()
                    .zip(&self.shape.signature.active_predicates)
                    .filter(|(_, active)| **active)
                    .map(|(positions, _)| {
                        (positions.as_slice(), std::mem::size_of::<bool>() as u64)
                    }),
            );
        let Some(mut bytes) = self.memory().checked_add(other_bytes) else {
            return false;
        };
        tables.into_iter().all(|(positions, cell_bytes)| {
            let Some(cells) = positions
                .iter()
                .try_fold(1u64, |n, &axis| {
                    let radix = if self.shape.compact {
                        self.sizes[axis as usize] as u64
                    } else {
                        size
                    };
                    n.checked_mul(radix)
                })
                .filter(|&cells| cells <= MODEL_CELLS)
            else {
                return false;
            };
            let Some(total) = cells
                .checked_mul(cell_bytes)
                .and_then(|cells| bytes.checked_add(cells))
            else {
                return false;
            };
            bytes = total;
            bytes <= self.shape.options.memory_bytes
        })
    }

    /// The model at the current sizes, or None once `deadline` passes (read every
    /// `EXTRACT_STRIDE` cells), so a large extended model never outlasts the producer's time limit.
    fn extract(&self, deadline: Instant) -> Option<(Model, bool)> {
        let mut cells_read = 0u64;
        let mut late = || {
            cells_read += 1;
            cells_read.is_multiple_of(EXTRACT_STRIDE) && crate::cli_io::past(deadline)
        };
        let size = self.sizes.iter().copied().max().unwrap_or(0).max(1);
        let n = size as usize;
        let extended = self.sizes.iter().any(|&own| own < size);
        let read = |positions: &[u32], cell: usize| -> Vec<u32> {
            let mut coordinates = vec![0u32; positions.len()];
            let mut rest = cell;
            for place in (0..positions.len()).rev() {
                let element = (rest % n) as u32;
                rest /= n;
                // An element beyond its sort's size copies element 0.
                coordinates[place] = if element < self.sizes[positions[place] as usize] {
                    element
                } else {
                    0
                };
            }
            coordinates
        };
        let functions = self
            .shape
            .sorts
            .functions
            .iter()
            .enumerate()
            .map(|(symbol, positions)| {
                if positions.is_empty() {
                    return Some(Vec::new());
                }
                let arity = positions.len() - 1;
                let table = &self.functions[symbol];
                let values = self.sizes[positions[arity] as usize];
                let count = if self.shape.compact {
                    table.vars.len() / values as usize
                } else {
                    n.pow(arity as u32)
                };
                (0..count)
                    .map(|cell| {
                        if late() {
                            return None;
                        }
                        let base = if self.shape.compact {
                            cell * values as usize
                        } else {
                            let mut coordinates = read(&positions[..arity], cell);
                            coordinates.push(0);
                            table.index(&coordinates)
                        };
                        Some(
                            (0..values)
                                .find(|&value| {
                                    self.solver.model_value(table.vars[base + value as usize])
                                })
                                .unwrap_or(0),
                        )
                    })
                    .collect::<Option<Vec<_>>>()
            })
            .collect::<Option<Vec<_>>>()?;
        let predicates = self
            .shape
            .sorts
            .predicates
            .iter()
            .enumerate()
            .map(|(symbol, positions)| {
                if !self.shape.signature.active_predicates[symbol] {
                    return Some(Vec::new());
                }
                let table = &self.predicates[symbol];
                let count = if self.shape.compact {
                    table.vars.len()
                } else {
                    n.pow(positions.len() as u32)
                };
                (0..count)
                    .map(|cell| {
                        if late() {
                            return None;
                        }
                        let index = if self.shape.compact {
                            cell
                        } else {
                            table.index(&read(positions, cell))
                        };
                        Some(self.solver.model_value(table.vars[index]))
                    })
                    .collect::<Option<Vec<_>>>()
            })
            .collect::<Option<Vec<_>>>()?;
        // An argument at or above its sort's size copies element 0, so each position's bound is that size.
        let bounds = |positions: &[u32]| -> Vec<u32> {
            positions
                .iter()
                .map(|&position| self.sizes[position as usize])
                .collect()
        };
        let function_bounds = self
            .shape
            .sorts
            .functions
            .iter()
            .map(|positions| match positions.split_last() {
                Some((_, arguments)) => bounds(arguments),
                None => Vec::new(),
            })
            .collect();
        let predicate_bounds = self
            .shape
            .sorts
            .predicates
            .iter()
            .map(|positions| bounds(positions))
            .collect();
        Some((
            Model {
                size,
                functions,
                predicates,
                function_bounds,
                predicate_bounds,
            },
            extended,
        ))
    }

    fn describe(&self) -> String {
        let mut text = format!("main {}", self.main);
        let own: Vec<String> = (0..self.sizes.len())
            .filter(|&sort| self.shape.own[sort])
            .map(|sort| format!("{sort}:{}", self.sizes[sort]))
            .collect();
        if !own.is_empty() {
            text.push_str(" own ");
            text.push_str(&own.join(","));
        }
        text
    }

    fn fits(&self, sizes: &[u32]) -> bool {
        self.shape.needed(sizes).is_some()
    }

    /// Solve at the current common size until a model, a refutation of the common size, the end of the conflict
    /// budget or a stop. A refutation that names a sort of its own below the common size grows that sort and goes
    /// on.
    fn attempt(&mut self, budget: u64, other_bytes: u64) -> (Step, u64) {
        let options = self.shape.options;
        let mut used = 0u64;
        loop {
            if crate::cli_io::past(options.deadline) {
                return (Step::Stop("time"), used);
            }
            if used >= budget {
                return (Step::Deferred, used);
            }
            if !self.closed || self.planned != self.sizes {
                if !self.fits(&self.planned) {
                    return (Step::Stop("instance size"), used);
                }
                let started = Instant::now();
                if let Err(reason) = self.apply() {
                    return (Step::Stop(reason), used);
                }
                if options.trace {
                    eprintln!(
                        "trace: {} grounded in {:.3} s literals {} bytes {}",
                        self.describe(),
                        started.elapsed().as_secs_f64(),
                        self.solver.stored_literals(),
                        self.solver.memory_bytes()
                    );
                }
            }
            let assumptions: Vec<Lit> = self
                .bounds
                .iter()
                .flatten()
                .map(|&bound| sat::positive(bound))
                .collect();
            let before = self.solver.conflicts;
            let started = Instant::now();
            let outcome = self
                .solver
                .solve_assuming(&assumptions, options.deadline, budget - used);
            used += self.solver.conflicts - before;
            if options.trace {
                eprintln!(
                    "trace: {} budget {budget} outcome {outcome:?} conflicts {} literals {} seconds {:.3}",
                    self.describe(),
                    self.solver.conflicts - before,
                    self.solver.stored_literals(),
                    started.elapsed().as_secs_f64()
                );
            }
            match outcome {
                Outcome::Satisfiable => {
                    if !self.tables_fit(other_bytes) {
                        return (Step::Stop("model size"), used);
                    }
                    let Some((model, extended)) = self.extract(options.deadline) else {
                        return (Step::Stop("time"), used);
                    };
                    return (Step::Model(model, extended), used);
                }
                Outcome::Stopped if crate::cli_io::past(options.deadline) => {
                    return (Step::Stop("time"), used);
                }
                Outcome::Stopped if self.solver.stored_literals() > options.literal_budget => {
                    return (Step::Stop("instance size"), used);
                }
                Outcome::Stopped => return (Step::Deferred, used),
                Outcome::Unsatisfiable => {}
            }
            let mut failed: Vec<usize> = self
                .solver
                .failed()
                .iter()
                .filter_map(|&literal| {
                    let variable = literal >> 1;
                    self.bound_sort
                        .iter()
                        .find(|(bound, _)| *bound == variable)
                        .map(|&(_, sort)| sort)
                })
                .collect();
            failed.sort_unstable();
            failed.dedup();
            if failed.is_empty() {
                return (Step::Exhausted, used);
            }
            let smaller: Vec<usize> = failed
                .iter()
                .copied()
                .filter(|&sort| self.shape.own[sort] && self.sizes[sort] < self.main)
                .collect();
            self.failed = failed;
            if smaller.is_empty() {
                return (Step::Refuted, used);
            }
            // Grow all of them when that fits, else the one whose growth gives the smallest instance.
            let mut all = self.sizes.clone();
            for &sort in &smaller {
                all[sort] += 1;
            }
            if self.fits(&all) {
                self.planned = all;
                continue;
            }
            let best = smaller
                .iter()
                .filter_map(|&sort| {
                    let mut one = self.sizes.clone();
                    one[sort] += 1;
                    self.shape.needed(&one).map(|bytes| (bytes, one))
                })
                .min_by_key(|(bytes, _)| *bytes);
            match best {
                Some((_, one)) => self.planned = one,
                None => return (Step::Stop("instance size"), used),
            }
        }
    }

    /// After a refutation: the next common size, with the refutation's own sorts at the old common size grown too
    /// when that fits.
    fn advance(&mut self) {
        if self.shape.options.reset_heuristics {
            self.solver.reset_heuristics();
        }
        let previous = self.main;
        self.main += 1;
        let mut planned = self.sizes.clone();
        for (sort, size) in planned.iter_mut().enumerate() {
            if !self.shape.own[sort] {
                *size = self.main;
            }
        }
        let mut with = planned.clone();
        for &sort in &self.failed {
            if self.shape.own[sort] && self.sizes[sort] == previous {
                with[sort] = self.main;
            }
        }
        self.planned = if self.fits(&with) { with } else { planned };
    }

    /// Leave the common size unrefuted and go on with the next one.
    fn jump(&mut self) {
        if self.shape.options.reset_heuristics {
            self.solver.reset_heuristics();
        }
        let previous = self.main;
        self.main += 1;
        for (sort, size) in self.planned.iter_mut().enumerate() {
            // Own sorts at the old common size move too, so that the instance changes even without other sorts.
            if !self.shape.own[sort] || *size == previous {
                *size = self.main;
            }
        }
    }

    fn memory(&self) -> u64 {
        self.solver.memory_bytes()
    }
}

struct Pending<'s, 'a> {
    size: u32,
    /// The sizes the line had planned when it left this common size; a revisiting solver starts there.
    sizes: Vec<u32>,
    engine: Option<Engine<'s, 'a>>,
    budget: u64,
}

/// Search common sizes `from..=to`.
/// The main line's solver, or what rebuilds it after it was dropped to make room.
struct Line<'s, 'a> {
    engine: Option<Engine<'s, 'a>>,
    main: u32,
    /// The sizes it had planned when it was dropped.
    planned: Option<Vec<u32>>,
    active: bool,
}

impl Line<'_, '_> {
    fn drop_solver(&mut self) {
        if let Some(engine) = self.engine.take() {
            self.main = engine.main;
            self.planned = Some(engine.planned);
        }
    }
}

/// Measured memory of every solver except the one about to run.
fn retained_memory(line: Option<&Line>, pending: &[Pending], active: Option<usize>) -> u64 {
    let line_bytes = line
        .and_then(|line| line.engine.as_ref())
        .map_or(0, Engine::memory);
    pending
        .iter()
        .enumerate()
        .filter(|(index, _)| Some(*index) != active)
        .filter_map(|(_, item)| item.engine.as_ref())
        .fold(line_bytes, |total, engine| {
            total.saturating_add(engine.memory())
        })
}

/// Drop solvers until `needed` more bytes fit: solvers set aside, largest first, then the main line when it may go.
/// Solvers count with their measured bytes; the estimate of the solver about to be grounded is raised by half, since a
/// solver stores about 24 bytes per literal where the estimate counts 16.
fn make_room(needed: u64, memory: u64, line: Option<&mut Line>, pending: &mut [Pending]) {
    let needed = needed.saturating_add(needed / 2);
    let mut line = line;
    let line_bytes = |line: &Option<&mut Line>| {
        line.as_ref()
            .and_then(|line| line.engine.as_ref())
            .map_or(0, Engine::memory)
    };
    let mut held = line_bytes(&line)
        + pending
            .iter()
            .filter_map(|item| item.engine.as_ref().map(Engine::memory))
            .sum::<u64>();
    while held.saturating_add(needed) > memory {
        let largest = pending
            .iter_mut()
            .filter(|item| item.engine.is_some())
            .max_by_key(|item| item.engine.as_ref().map_or(0, Engine::memory));
        let line_held = line_bytes(&line);
        match largest {
            Some(item) if item.engine.as_ref().map_or(0, Engine::memory) >= line_held => {
                held -= item.engine.as_ref().map_or(0, Engine::memory);
                item.engine = None;
            }
            _ if line_held > 0 => {
                held -= line_held;
                if let Some(line) = line.as_mut() {
                    line.drop_solver();
                }
            }
            Some(item) => {
                held -= item.engine.as_ref().map_or(0, Engine::memory);
                item.engine = None;
            }
            None => break,
        }
    }
}

/// Search common sizes `from..=to`.
pub fn search(signature: &Signature, clauses: &[FlatClause], options: &Options) -> Answer {
    search_for_finder(signature, clauses, options, false)
}

/// Compact cells are addressed using the bounds vectors. The caller must use the folded
/// evaluator and certificate writer for the returned model.
pub(crate) fn search_for_finder(
    signature: &Signature,
    clauses: &[FlatClause],
    options: &Options,
    compact: bool,
) -> Answer {
    let mut shape = Shape::new(signature, clauses, options);
    shape.compact = compact;
    let answer = |search: Search, sizes: Vec<u32>, extended: bool| Answer {
        search,
        sizes,
        extended,
        sorts: shape.sorts.count,
        monotone: shape.sorts.monotone.iter().filter(|&&flag| flag).count(),
    };
    if options.trace {
        eprintln!(
            "trace: incremental sorts {} monotone {} own {}",
            shape.sorts.count,
            shape.sorts.monotone.iter().filter(|&&flag| flag).count(),
            shape.own.iter().filter(|&&flag| flag).count()
        );
    }
    let initial = options.initial_conflicts.max(1);
    let start = options.from.max(1);
    // Common sizes above `limit` have no model or are out of range.
    let mut limit = options.to;
    let mut line = Line {
        engine: None,
        main: start,
        planned: None,
        active: start <= limit,
    };
    let mut pending: Vec<Pending> = Vec::new();
    let mut revisit = 0u64;
    // The smallest size given up on a resource bound, with the bound.
    let mut blocked: Option<(u32, &'static str)> = None;
    let lowest = |line: &Line, pending: &[Pending], blocked: Option<(u32, &str)>| {
        let mut lowest = u32::MAX;
        if line.active {
            lowest = line.engine.as_ref().map_or(line.main, |engine| engine.main);
        }
        for item in pending {
            lowest = lowest.min(item.size);
        }
        if let Some((size, _)) = blocked {
            lowest = lowest.min(size);
        }
        lowest
    };
    let stopped = |size: u32| Answer {
        search: Search::Stopped {
            size,
            reason: "time",
        },
        sizes: Vec::new(),
        extended: false,
        sorts: shape.sorts.count,
        monotone: shape.sorts.monotone.iter().filter(|&&flag| flag).count(),
    };
    loop {
        let allowance = revisit.max(initial);
        let mut opened = 0u64;
        let mut deferred = 0;
        while line.active && (deferred == 0 || opened < allowance) {
            if line.engine.is_none() {
                let planned = line
                    .planned
                    .take()
                    .unwrap_or_else(|| shape.initial(line.main));
                if shape.needed(&planned).is_none() {
                    blocked = Some((line.main, "instance size"));
                    line.active = false;
                    break;
                }
                let mut engine = Engine::new(&shape, line.main);
                engine.planned = planned;
                line.engine = Some(engine);
            }
            if let Some(bytes) = shape.needed(&line.engine.as_ref().unwrap().planned) {
                make_room(bytes, options.memory_bytes, None, &mut pending);
            }
            let other_bytes = retained_memory(None, &pending, None);
            let engine = line.engine.as_mut().unwrap();
            // What the solvers hold by their count, for a caller that runs this search on a thread (`cli_io::count`):
            // before the attempt at least the estimate of the instance it may ground, after it the measure.
            let estimate = shape.needed(&engine.planned).unwrap_or(0);
            crate::cli_io::count(other_bytes.saturating_add(engine.memory().max(estimate)));
            let (step, used) = engine.attempt(initial, other_bytes);
            crate::cli_io::count(other_bytes.saturating_add(engine.memory()));
            opened += used;
            match step {
                Step::Model(model, extended) => {
                    return answer(Search::Model(model), engine.sizes.clone(), extended);
                }
                Step::Refuted => {
                    if engine.main >= limit {
                        line.active = false;
                    } else {
                        engine.advance();
                    }
                }
                Step::Deferred => {
                    pending.push(Pending {
                        size: engine.main,
                        sizes: engine.planned.clone(),
                        engine: None,
                        budget: initial.saturating_mul(2),
                    });
                    deferred += 1;
                    if engine.main >= limit {
                        line.active = false;
                    } else {
                        engine.jump();
                    }
                }
                Step::Exhausted => {
                    limit = engine.main - 1;
                    line.active = false;
                    pending.retain(|item| item.size <= limit);
                }
                Step::Stop("time") => return stopped(lowest(&line, &pending, blocked)),
                Step::Stop(reason) => {
                    blocked = Some((engine.main, reason));
                    line.active = false;
                }
            }
            if let Some(engine) = &line.engine {
                line.main = engine.main;
            }
        }
        if !line.active {
            line.engine = None;
        }
        if pending.is_empty() {
            return answer(
                match blocked {
                    Some((size, reason)) => Search::Stopped { size, reason },
                    None => Search::Exhausted { last: options.to },
                },
                Vec::new(),
                false,
            );
        }
        revisit = 0;
        let mut index = 0;
        while index < pending.len() {
            let size = pending[index].size;
            if size > limit {
                pending.remove(index);
                continue;
            }
            if pending[index].engine.is_none() {
                let planned = pending[index].sizes.clone();
                let Some(bytes) = shape.needed(&planned) else {
                    if blocked.is_none_or(|(known, _)| size < known) {
                        blocked = Some((size, "instance size"));
                    }
                    pending.remove(index);
                    continue;
                };
                make_room(bytes, options.memory_bytes, Some(&mut line), &mut pending);
                let mut engine = Engine::new(&shape, size);
                engine.planned = planned;
                pending[index].engine = Some(engine);
            }
            let budget = pending[index].budget;
            let other_bytes = retained_memory(Some(&line), &pending, Some(index));
            let engine = pending[index].engine.as_mut().unwrap();
            let estimate = shape.needed(&engine.planned).unwrap_or(0);
            crate::cli_io::count(other_bytes.saturating_add(engine.memory().max(estimate)));
            let (step, used) = engine.attempt(budget, other_bytes);
            crate::cli_io::count(other_bytes.saturating_add(engine.memory()));
            revisit += used;
            match step {
                Step::Model(model, extended) => {
                    return answer(Search::Model(model), engine.sizes.clone(), extended);
                }
                Step::Refuted => {
                    pending.remove(index);
                }
                Step::Exhausted => {
                    limit = size - 1;
                    line.active = false;
                    line.engine = None;
                    pending.retain(|item| item.size < size);
                }
                Step::Deferred => {
                    pending[index].budget = budget.saturating_mul(2);
                    index += 1;
                }
                Step::Stop("time") => return stopped(lowest(&line, &pending, blocked)),
                Step::Stop(reason) => {
                    if blocked.is_none_or(|(known, _)| size < known) {
                        blocked = Some((size, reason));
                    }
                    pending.remove(index);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn table_growth_keeps_old_variables() {
        let mut table = Table::default();
        let mut next = 0u64;
        table.grow(vec![2, 2], &mut next).unwrap();
        assert_eq!(table.vars, vec![0, 1, 2, 3]);
        table.grow(vec![3, 2], &mut next).unwrap();
        assert_eq!(table.vars, vec![0, 1, 2, 3, 4, 5]);
        table.grow(vec![3, 3], &mut next).unwrap();
        assert_eq!(table.vars, vec![0, 1, 6, 2, 3, 7, 4, 5, 8]);
        assert_eq!(table.vars[table.index(&[2, 1])], 5);
        let mut nullary = Table::default();
        nullary.grow(vec![], &mut next).unwrap();
        assert_eq!(nullary.vars, vec![9]);
        nullary.grow(vec![], &mut next).unwrap();
        assert_eq!(nullary.vars, vec![9]);
    }
}

#[cfg(test)]
mod retained_engine_limits {
    use super::*;
    use std::time::Duration;

    #[test]
    fn model_expansion_counts_retained_main_and_pending_engines() {
        let signature = Signature {
            functions: vec![],
            predicates: vec![1, 1],
            active_functions: vec![],
            active_predicates: vec![true, true],
            value_sorts: vec![],
        };
        let clauses: Vec<FlatClause> = (0..2)
            .map(|symbol| FlatClause {
                literals: vec![Flat::Predicate {
                    positive: true,
                    symbol,
                    arguments: vec![0],
                }],
                variables: 1,
            })
            .collect();
        let options = Options {
            from: 2,
            to: 2,
            deadline: Instant::now() + Duration::from_secs(10),
            initial_conflicts: 100,
            literal_budget: 10000,
            memory_bytes: 1 << 20,
            trace: false,
            sorts: true,
            sort_sizes: true,
            reset_heuristics: false,
        };
        let shape = Shape::new(&signature, &clauses, &options);
        assert_eq!(shape.sorts.count, 2);
        let engine = || {
            let mut engine = Engine::new(&shape, 2);
            engine.planned = vec![2, 1];
            engine.apply().unwrap();
            engine
        };
        let line = Line {
            engine: Some(engine()),
            main: 2,
            planned: None,
            active: true,
        };
        let pending: Vec<Pending> = (0..2)
            .map(|_| Pending {
                size: 2,
                sizes: vec![2, 1],
                engine: Some(engine()),
                budget: 100,
            })
            .collect();
        let one = line.engine.as_ref().unwrap().memory();
        assert!(one > 0);
        assert_eq!(retained_memory(None, &pending, None), 2 * one);
        assert_eq!(retained_memory(Some(&line), &pending, Some(0)), 2 * one);
        assert_eq!(retained_memory(Some(&line), &pending, None), 3 * one);

        let mut active = engine();
        assert!(matches!(active.attempt(100, 0).0, Step::Model(_, true)));
        // The active engine and model alone fit. Retaining other engines consumes
        // the remaining budget and must refuse before allocating the model.
        let remaining = options.memory_bytes - active.memory();
        assert!(matches!(
            active.attempt(100, remaining).0,
            Step::Stop("model size")
        ));
        assert!(matches!(
            active.attempt(100, u64::MAX).0,
            Step::Stop("model size")
        ));
    }
}
