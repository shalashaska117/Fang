import EprNamingCall
import VectorKernel

open Aeneas Aeneas.Std
namespace FangEprNamingGenerator

theorem insert_from {α : Type} (values : List α) (bound : values.length ≤ Usize.max)
    (index : Usize) (value : α) (within : index.val < values.length)
    (fits : values.length < Usize.max) :
    alloc.vec.Vec.insert ⟨Slice.from values bound⟩ index value =
      .ok (FangQuantifiedKernel.vector (values.insertIdx index.val value)
        (List.length_insertIdx_le_succ.trans (Nat.succ_le_of_lt fits))) := by
  simp only [alloc.vec.Vec.insert, alloc.vec.Vec.length, alloc.vec.Vec.val,
    Slice.from_val, within, fits, ↓reduceIte, ↓reduceDIte]
  rfl

theorem insert_outside {α : Type} (values : List α) (bound : values.length ≤ Usize.max)
    (index : Usize) (value : α) (outside : values.length ≤ index.val) :
    alloc.vec.Vec.insert ⟨Slice.from values bound⟩ index value =
      .fail .arrayOutOfBounds := by
  have stopped : ¬ index.val < values.length := Nat.not_lt.mpr outside
  simp only [alloc.vec.Vec.insert, alloc.vec.Vec.length, alloc.vec.Vec.val,
    Slice.from_val, stopped, ↓reduceIte]

theorem insert_full {α : Type} (values : List α) (bound : values.length ≤ Usize.max)
    (index : Usize) (value : α) (within : index.val < values.length)
    (full : values.length = Usize.max) :
    alloc.vec.Vec.insert ⟨Slice.from values bound⟩ index value =
      .fail .maximumSizeExceeded := by
  have stopped : ¬ values.length < Usize.max := by omega
  simp only [alloc.vec.Vec.insert, alloc.vec.Vec.length, alloc.vec.Vec.val,
    Slice.from_val, within, stopped, ↓reduceIte, ↓reduceDIte]

#print axioms insert_from
#print axioms insert_outside
#print axioms insert_full

end FangEprNamingGenerator
