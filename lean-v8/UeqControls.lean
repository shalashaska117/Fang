/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Fixed parameters of the completion checker, stated so that a change shows in review. -/
import UeqEntries

namespace Fang.Ueq

theorem work_cap : maximumWork = 10354878 := rfl
theorem unify_fuel : unifyFuel = 100000 := rfl
theorem certificate_bytes : maximumCertificateBytes = 4194304 := rfl
theorem rule_cap : maximumRules = 4096 := rfl

/-- Renaming apart never identifies a variable of one rule with a variable of the other. -/
theorem ren_disjoint (m n : Nat) : ren₁ m ≠ ren₂ n := by
  simp only [ren₁, ren₂, ne_eq, Term.var.injEq]
  omega

/-- Ground terms have no variables, so the variable condition holds between any two of them. -/
theorem ground_condition (s t : Ground) : varCond s t = true := ground_varCond s t

end Fang.Ueq
