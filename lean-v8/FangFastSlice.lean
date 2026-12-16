/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Linear-time `Slice.from`. A `ListN` cell stores the length of its tail, and the
   library's `ListN.fromList` computes that length afresh for every cell, so building a
   slice from a list costs time quadratic in its length. `fromListFast` builds the cells
   from the end, carrying the length. `slice_from_eq_fast` proves the slices equal and
   registers the replacement with `csimp` for code compiled in modules that import this
   one. -/
import Aeneas

namespace FangFastSlice
open Aeneas Aeneas.Std Aeneas.Data.ListN

universe u

/-- The cells of `rest` in reverse order, consed onto `built`. -/
def onto {α : Type u} : (rest : List α) → {count : Nat} → ListN α count → ListN α (count + rest.length)
  | [], _, built => built
  | head :: tail, count, built =>
    (shift count tail.length ▸ onto tail (ListN.cons head built) : ListN α (count + (tail.length + 1)))
where
  shift (count length : Nat) : count + 1 + length = count + (length + 1) := by omega

theorem toList_cast {α : Type u} {m n : Nat} (same : m = n) (cells : ListN α m) :
    (same ▸ cells : ListN α n).toList = cells.toList := by
  subst same
  rfl

theorem onto_toList {α : Type u} : ∀ (rest : List α) {count : Nat} (built : ListN α count),
    (onto rest built).toList = rest.reverse ++ built.toList
  | [], _, _ => rfl
  | head :: tail, count, built => by
    rw [onto, toList_cast, onto_toList tail]
    simp [ListN.toList]

/-- `ListN.fromList` in time linear in the length of the list. -/
def fromListFast {α : Type u} (values : List α) : ListN α values.length :=
  (by simp : 0 + values.reverse.length = values.length) ▸ onto values.reverse (ListN.nil : ListN α 0)

theorem fromListFast_eq {α : Type u} (values : List α) : fromListFast values = ListN.fromList values := by
  apply ListN.toList_inj
  rw [fromListFast, toList_cast, onto_toList, ListN.from_to_inverse]
  simp [ListN.toList]

def sliceFromFast {α : Type u} (values : List α) (bound : values.length ≤ Usize.max) : Slice α :=
  { leng := values.length, list := fromListFast values, bound := bound }

/-- Compiled code calls `sliceFromFast` for `Slice.from`: equal on every argument. -/
@[csimp] theorem slice_from_eq_fast : @Slice.from = @sliceFromFast := by
  funext α values bound
  simp only [Slice.from, sliceFromFast, fromListFast_eq]

end FangFastSlice

#print axioms FangFastSlice.slice_from_eq_fast
