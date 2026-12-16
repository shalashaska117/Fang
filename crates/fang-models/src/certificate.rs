// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The model certificate the Lean checker reads (`ModelCertificate.lean`, with the folded tables of
//! `ModelCompact.lean`): one table per function and predicate symbol of the statements, keyed by the hexadecimal name
//! the Lean decoders store and the arity. A table whose argument positions have bounds below the domain (an argument at
//! or above its bound reads as element 0) is written folded, over its bounds only, when that writes no more cells than
//! the plain table, even where the folded line is a few bytes longer: only folded positions let the checker skip copies
//! of element 0. A certificate that would write more than `MAXIMUM_WRITTEN_CELLS` cells or `MAXIMUM_BYTES` bytes
//! is not written.

use crate::problem::Problem;
use crate::search::Model;
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write;
use std::time::Instant;

/// Dense tables up to this many cells; larger ones are sparse when that is shorter.
pub(crate) const DENSE_CELLS: usize = 1 << 16;

/// Cells a certificate may write in all; with the byte bound it keeps a certificate within the checker's 1 MiB.
pub const MAXIMUM_WRITTEN_CELLS: usize = 500_000;

/// The checker's certificate limit.
pub const MAXIMUM_BYTES: usize = 1 << 20;

pub fn hex(name: &str) -> String {
    name.bytes().map(|byte| format!("{byte:02x}")).collect()
}

/// The arguments of a row-major cell index over `extents`, first argument most significant.
fn arguments(mut cell: usize, extents: &[usize]) -> Vec<usize> {
    let mut output = vec![0; extents.len()];
    for position in (0..extents.len()).rev() {
        output[position] = cell % extents[position];
        cell /= extents[position];
    }
    output
}

/// ` dense ...` or ` sparse DEFAULT COUNT ...` for cells in row-major order over `extents`, and the cells written.
fn layout<T: Copy + Eq + std::hash::Hash + Ord>(
    cells: &[T],
    extents: &[usize],
    render: impl Fn(T) -> usize,
    with_value: bool,
) -> (String, usize) {
    let mut output = String::new();
    let mut counts: HashMap<T, usize> = HashMap::new();
    for &cell in cells {
        *counts.entry(cell).or_default() += 1;
    }
    let (&common, &count) = counts
        .iter()
        .max_by_key(|(value, count)| (**count, std::cmp::Reverse(**value)))
        .unwrap();
    let exceptions = cells.len() - count;
    let per_exception = extents.len() + usize::from(with_value);
    if cells.len() <= DENSE_CELLS && cells.len() <= 2 + exceptions * per_exception {
        output.push_str(" dense");
        for &cell in cells {
            write!(output, " {}", render(cell)).unwrap();
        }
        return (output, cells.len());
    }
    write!(output, " sparse {} {exceptions}", render(common)).unwrap();
    for (index, &cell) in cells.iter().enumerate() {
        if cell == common {
            continue;
        }
        for argument in arguments(index, extents) {
            write!(output, " {argument}").unwrap();
        }
        if with_value {
            write!(output, " {}", render(cell)).unwrap();
        }
    }
    (output, exceptions)
}

/// One table line after its kind, name and arity, folded when that writes no more cells; and the cells written.
fn table<T: Copy + Eq + std::hash::Hash + Ord>(
    cells: &[T],
    size: usize,
    arity: usize,
    bounds: Option<&[u32]>,
    render: impl Fn(T) -> usize + Copy,
    with_value: bool,
) -> (String, usize) {
    let plain = layout(cells, &vec![size; arity], render, with_value);
    let Some(bounds) = bounds.filter(|bounds| {
        bounds.len() == arity
            && bounds.iter().any(|&bound| (bound as usize) < size)
            && bounds.iter().all(|&bound| bound >= 1)
    }) else {
        return plain;
    };
    let extents: Vec<usize> = bounds.iter().map(|&bound| bound as usize).collect();
    let count: usize = extents.iter().product();
    let mut inner = Vec::with_capacity(count);
    for cell in 0..count {
        let index = arguments(cell, &extents)
            .iter()
            .fold(0usize, |index, &argument| index * size + argument);
        inner.push(cells[index]);
    }
    let (body, written) = layout(&inner, &extents, render, with_value);
    if written > plain.1 {
        return plain;
    }
    let mut output = " folded".to_string();
    for bound in &extents {
        write!(output, " {bound}").unwrap();
    }
    output.push_str(&body);
    (output, written)
}

/// The certificate text for the input symbols that occur in the statements, or `certificate size` when it would
/// write more than `MAXIMUM_WRITTEN_CELLS` cells or `MAXIMUM_BYTES` bytes.
pub fn render(
    problem: &Problem,
    model: &Model,
    functions: &BTreeSet<u32>,
    predicates: &BTreeSet<u32>,
) -> Result<String, &'static str> {
    render_until(problem, model, functions, predicates, None)
}

/// As `render`, refused with `time` once the deadline passes; it is read before each table.
pub fn render_until(
    problem: &Problem,
    model: &Model,
    functions: &BTreeSet<u32>,
    predicates: &BTreeSet<u32>,
    deadline: Option<Instant>,
) -> Result<String, &'static str> {
    let late = || deadline.is_some_and(crate::cli_io::past);
    let size = model.size as usize;
    let mut output = format!("fang-model 1\ndomain {size}\n");
    let mut written = 0usize;
    for &symbol in functions {
        if late() {
            return Err("time");
        }
        let entry = &problem.functions[symbol as usize];
        let bounds = model
            .function_bounds
            .get(symbol as usize)
            .map(Vec::as_slice);
        let (line, cells) = table(
            &model.functions[symbol as usize],
            size,
            entry.arity,
            bounds,
            |value| value as usize,
            true,
        );
        written += cells;
        writeln!(
            output,
            "function {} {}{line}",
            hex(&entry.name),
            entry.arity
        )
        .unwrap();
        if written > MAXIMUM_WRITTEN_CELLS || output.len() > MAXIMUM_BYTES {
            return Err("certificate size");
        }
    }
    for &symbol in predicates {
        if late() {
            return Err("time");
        }
        let entry = &problem.predicates[symbol as usize];
        let bounds = model
            .predicate_bounds
            .get(symbol as usize)
            .map(Vec::as_slice);
        let (line, cells) = table(
            &model.predicates[symbol as usize],
            size,
            entry.arity,
            bounds,
            usize::from,
            false,
        );
        written += cells;
        writeln!(
            output,
            "predicate {} {}{line}",
            hex(&entry.name),
            entry.arity
        )
        .unwrap();
        if written > MAXIMUM_WRITTEN_CELLS || output.len() > MAXIMUM_BYTES {
            return Err("certificate size");
        }
    }
    output.push_str("end\n");
    if output.len() > MAXIMUM_BYTES {
        return Err("certificate size");
    }
    Ok(output)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_table_with_copies_is_folded_and_reads_back() {
        // f(x, y) over four elements where y = 1, 2, 3 copy y = 0.
        let cells = [2u32, 2, 2, 2, 0, 0, 0, 0, 1, 1, 1, 1, 3, 3, 3, 3];
        let (line, written) = table(&cells, 4, 2, Some(&[4, 1]), |value| value as usize, true);
        assert_eq!(line, " folded 4 1 dense 2 0 1 3");
        assert_eq!(written, 4);
        // Without bounds, or with bounds equal to the domain, the plain layout is kept.
        let plain = " dense 2 2 2 2 0 0 0 0 1 1 1 1 3 3 3 3";
        assert_eq!(
            table(&cells, 4, 2, None, |value| value as usize, true).0,
            plain
        );
        assert_eq!(
            table(&cells, 4, 2, Some(&[4, 4]), |value| value as usize, true).0,
            plain
        );
    }

    #[test]
    fn folding_never_writes_more_cells() {
        // Three equal cells: the plain line ` sparse 2 0` writes no cell and ` folded 1 dense 2` would write one, so the
        // plain line stays; bounds equal to the domain keep the plain line.
        let (line, _) = table(
            &[2u32, 2, 2],
            3,
            1,
            Some(&[1]),
            |value| value as usize,
            true,
        );
        assert_eq!(line, " sparse 2 0");
        let (line, _) = table(
            &[1u32, 2, 0],
            3,
            1,
            Some(&[3]),
            |value| value as usize,
            true,
        );
        assert_eq!(line, " dense 1 2 0");
    }
}
