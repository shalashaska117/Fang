/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license. -/
import InfiniteEntries
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Basic

namespace Fang.TptpCandidate.FullFof.Infinite

theorem domain_infinite : _root_.Infinite Nat := inferInstance

theorem successor_injective : _root_.Function.Injective (fun x : Nat => x + 1) := by
  intro x y same
  dsimp at same
  omega

theorem successor_avoids_zero (x : Nat) : x + 1 ≠ 0 := by omega

theorem finite_no_injective_non_surjective {D : Type} [Finite D] (f : D → D) (zero : D)
    (injective : _root_.Function.Injective f) (avoids : ∀ x, f x ≠ zero) : False := by
  obtain ⟨x, same⟩ := Finite.surjective_of_injective injective zero
  exact avoids x same

end Fang.TptpCandidate.FullFof.Infinite
