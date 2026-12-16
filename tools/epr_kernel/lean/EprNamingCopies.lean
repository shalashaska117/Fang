import EprNamingCall
import BooleanClausifierPrimitives
import RectifyPrimitives

open Aeneas Aeneas.Std
open Lean Meta Elab Tactic
open FangKernelGenerator
namespace FangEprNamingGenerator

theorem copy_empty_arguments (limits : fang_fof_core.Limits) (work : fang_fof_core.Work)
    (copied : alloc.vec.Vec fang_fof_core.fang.syntax.Term) :
    fang_fof_core.copy_arguments_loop (Slice.from [] (by simp)) limits work copied 0#usize =
      .ok (.Ok copied, work) := by
  erw [fang_fof_core.copy_arguments_loop]
  rfl

#print axioms copy_empty_arguments

theorem copy_arguments_finished (arguments : Slice fang_fof_core.fang.syntax.Term)
    (limits : fang_fof_core.Limits) (work : fang_fof_core.Work)
    (copied : alloc.vec.Vec fang_fof_core.fang.syntax.Term) (index : Usize)
    (finished : arguments.val.length ≤ index.val) :
    fang_fof_core.copy_arguments_loop arguments limits work copied index =
      .ok (.Ok copied, work) := by
  erw [fang_fof_core.copy_arguments_loop]
  have stopped : ¬ index < Slice.len arguments := by
    simpa only [UScalar.lt_equiv, Slice.len, Usize.ofNatCore_val_eq] using (Nat.not_lt.mpr finished)
  simp only [stopped, ↓reduceIte]

#print axioms copy_arguments_finished

end FangEprNamingGenerator
