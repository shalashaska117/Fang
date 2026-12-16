/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Small closed and open sentences over two elements. The constant z denotes zero. -/
import ModelJoin

namespace Fang.TptpCandidate.FullFof.Model.Fast.Witness.Controls

open Fang.TptpCandidate.FullFof.Model

set_option maxRecDepth 100000
set_option cbv.maxSteps 20000000
set_option maxHeartbeats 2000000

attribute [local cbv_eval] foldedAt_eq

private def model : CModel := embed ⟨1, {}, {}⟩
private def zero (label : String) : Formula := .equal (.var label) (.app "z" [])
private def same : Formula := .equal (.var "X") (.var "Y")
private def both (left right : Formula) : Formula := .ex "X" (.ex "Y" (.pair .conj left right))
private def certified (f : Formula) := (probe model.lookup f 512).1
private def answer : Decided → Option Bool
  | .value b _ => some b
  | _ => none

/-- No value for Y works when X is zero. Both choices must eventually be one. -/
private def backtrack := both same (.neg (.pair .conj (zero "X") (zero "Y")))

theorem backtracks : certified backtrack = true := by cbv
theorem agrees : answer (sentenceStepsJ model backtrack 2048) =
    answer (sentenceStepsC model backtrack 2048) := by cbv

/-- The failure at Z depends on X, so retry X even though Y was chosen in between. -/
private def jump := Formula.ex "X" (.ex "Y" (.ex "Z"
  (.pair .conj (.pair .conj same same)
    (.pair .conj (.equal (.var "X") (.var "Z")) (.neg (.pair .conj (zero "X") (zero "Z")))))))

theorem skips_unrelated_choice : certified jump = true := by cbv

/-- The inner X shadows both witnesses. Its universal quantifier remains in the final check. -/
private def shadow := Formula.ex "X" (.ex "X" (.pair .conj (.neg (zero "X"))
  (.all "X" (.equal (.var "X") (.var "X")))))

theorem handles_shadow : certified shadow = true := by cbv

/-- Closed conjuncts have no bucket. The final replay must reject this assignment. -/
private def bad := both same .falsity

theorem replay_rejects : certified bad = false := by cbv
theorem fallback_rejects : answer (sentenceStepsJ model bad 2048) = some false := by cbv

/-- Finding a value for the free Z would not prove the universal closure. -/
private def openInput := both same (zero "Z")

theorem skips_open : certified openInput = false := by cbv
theorem checks_free_name : answer (sentenceStepsJ model openInput 2048) = some false := by cbv

theorem inconsistent : certified (both same (.neg same)) = false := by cbv
theorem no_budget : sentenceStepsJ model backtrack 0 = .work := by cbv
theorem probe_exhausted : (probe model.lookup backtrack 1).1 = false := by cbv
theorem fallback_after_exhaustion : answer (sentenceStepsJ model backtrack 128) = some true := by cbv
theorem no_block : probe model.lookup .truth 512 = (false, 512) := by cbv

#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Witness.introduce
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Witness.probe_sound
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Witness.decideSentence_iff
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Witness.decideSentence_ne_scope
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Witness.Controls.backtracks
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Witness.Controls.agrees
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Witness.Controls.skips_unrelated_choice
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Witness.Controls.handles_shadow
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Witness.Controls.replay_rejects
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Witness.Controls.fallback_rejects
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Witness.Controls.skips_open
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Witness.Controls.checks_free_name
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Witness.Controls.inconsistent
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Witness.Controls.no_budget
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Witness.Controls.probe_exhausted
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Witness.Controls.fallback_after_exhaustion
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Witness.Controls.no_block

end Fang.TptpCandidate.FullFof.Model.Fast.Witness.Controls
