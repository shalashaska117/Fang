/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Signed bundle acceptance of split certificates. The chain of NamedCore,
   NamedSigned and NamedRoleDepth restated from a refutation of the prepared
   problem instead of an accepted ordered certificate; each proof is the
   original's with that one hypothesis replaced. -/
import NamedRoleDepth
import SplitCertificateInput

open Aeneas Aeneas.Std

namespace Fang.TptpCandidate.FullFof.Integration.Named
open Aeneas Aeneas.Std
open Fang.QuantifiedCertificate FangQuantifiedPipeline FangNaming
open Fang.TptpCandidate.FullFof.Integration
open FangQuantifiedEqualityReplay (bind_success mapError_success)

/-- `named_unsat` from a refutation of the converted problem. -/
theorem named_unsat_of_refuted {declarations : List NumericDeclaration} {original : fang_fof_equality_bridge.Reservation}
    {first : U32} {named : List Fang.Problem × U32 × List Usize} {ordinary : Fang.Problem}
    {limits : FangOriginalReplay.Limits} {threshold maximumPredicates maximumLiterals : Usize}
    {formulas : List fang_skolem_core.fang_quantified_fof_core.Nnf} {problem : Fang.Equality.Problem}
    (valid : original.equality.val = original.original_predicates.val.length)
    (firstRun : firstNamed original.equality = .ok first)
    (namedRun : replayNamedBlocks limits threshold first.val first formulas = .ok named)
    (assemblyRun : FangOriginalReplay.assemble declarations named.1 = .ok ordinary)
    (finished : finishWith declarations original first named ordinary maximumPredicates maximumLiterals =
      .ok problem)
    {D : Type} [Nonempty D] (base skolemized : Fang.Interpretation D) {bound : Nat}
    (preserved : Fang.QuantifiedFOF.Skolem.PreservesBelow bound
      (Fang.EqualityBridge.reserveInterpretation original.equality.val base) skolemized)
    (formulasHold : ∀ formula ∈ formulas,
      (∃ signature count, InputScoped signature (.Bound count) (skolemNnf formula)) ∧
        Fang.QuantifiedFOF.BinderRemoval.RectifiedWithin [] (FangSkolemCore.decodeIndependentNnf formula) ∧
        ∀ valuation, (FangSkolemCore.decodeIndependentNnf formula).Holds skolemized valuation)
    (retainedModels : (retained declarations).Models skolemized)
    (refuted : ¬ Fang.Equality.Satisfiable problem) : False := by
  unfold finishWith at finished
  split at finished
  next checks =>
    obtain ⟨table, tableRun, finished⟩ := bind_success finished
    obtain ⟨reservation, reservationRun, conversionRun⟩ := bind_success finished
    simp only [Bool.and_eq_true, beq_iff_eq] at checks
    obtain ⟨⟨retainedCheck, ordinaryCheck⟩, countCheck⟩ := checks
    have firstValue := firstNamed_success firstRun
    obtain ⟨extended, agree, blocksModels, _, _⟩ :=
      replayNamedBlocks_models limits threshold first.val skolemized formulas first named namedRun (le_refl _)
        formulasHold skolemized (agreeBelow_refl _ skolemized)
    have retainedExtended : (retained declarations).Models extended :=
      problem_agreeBelow agree (problemBelow_sound retainedCheck) retainedModels
    have layout := FangOriginalReplay.assemble_layout assemblyRun
    have ordinaryModels : ordinary.Models extended :=
      (mixedLayout_models layout extended).mpr ⟨retainedExtended, blocksModels⟩
    have renumbered := renumber_models original.equality.val (named.2.1.val - first.val) ordinary
      (fun clause member literal inside => by
        have := problemBelow_sound ordinaryCheck clause member literal inside
        omega)
      extended ordinaryModels
    obtain ⟨tableSame, reservationValid, _⟩ :=
      spec_eq_ok (FangEqualityBridge.reservation_new_spec table maximumPredicates)
        (observeReservation_success reservationRun)
    have equalityIndex : reservation.equality.val = original.equality.val + (named.2.1.val - first.val) := by
      have lengths := reservationValid
      unfold FangEqualityBridge.ValidReservation at lengths
      rw [lengths, tableSame, tableOf_success tableRun, List.length_append, countCheck, ← valid]
    have preserved' : Fang.QuantifiedFOF.Skolem.PreservesBelow 0
        (Fang.EqualityBridge.reserveInterpretation reservation.equality.val
          (renumberedModel original.equality.val (named.2.1.val - first.val) extended))
        (renumberedModel original.equality.val (named.2.1.val - first.val) extended) := by
      refine ⟨fun symbol below => absurd below (Nat.not_lt_zero _), fun predicate arguments => ?_⟩
      simp only [Fang.EqualityBridge.reserveInterpretation]
      split
      · rename_i atSlot
        rw [atSlot, equalityIndex]
        have back : previous original.equality.val (named.2.1.val - first.val)
            (original.equality.val + (named.2.1.val - first.val)) = original.equality.val := by
          unfold previous
          split_ifs <;> omega
        simp only [renumberedModel, back]
        rw [← agree.2 _ (by omega), preserved.2]
        simp [Fang.EqualityBridge.reserveInterpretation]
      · rfl
    have converted := FangQuantifiedEqualityReplay.Conversion.problem_actual (mapError_twice conversionRun)
    have equalityModel := (FangQuantifiedEquality.actualProblem_models _ _ reservation 0 reservationValid
      preserved' converted).mp renumbered
    exact refuted
      ⟨D, inferInstance, Fang.EqualityBridge.recoverInterpretation _ _, equalityModel⟩
  next => cases finished

end Fang.TptpCandidate.FullFof.Integration.Named

namespace Fang.TptpCandidate.Roles.Signed
open FullFof Numeric
open FangQuantifiedEqualityReplay (bind_success mapError_success)

/-- Naming preserves the refutation argument for tasks with bounded retained terms. -/
theorem replayNamedTask_unsat_below_of_refuted {input task limits threshold maximumPredicates maximumLiterals prepared}
    (below : FangQuantifiedPipeline.ProblemBelow input.functions.length (retainedClauses task))
    (success : replayNamedTask input task limits threshold maximumPredicates maximumLiterals = .ok prepared)
    (refuted : ¬ Fang.Equality.Satisfiable prepared.problem) :
    ¬ TaskSatisfiable input task := by
  unfold replayNamedTask at success
  obtain ⟨encoded, inputRun, success⟩ := bind_success success
  obtain ⟨declarations, declarationsRun, success⟩ := bind_success success
  obtain ⟨slice, sliceRun, success⟩ := bind_success success
  obtain ⟨transformed, skolemRun, success⟩ := bind_success success
  obtain ⟨first, firstRun, success⟩ := bind_success success
  obtain ⟨named, namedRun, success⟩ := bind_success success
  obtain ⟨ordinary, assemblyRun, success⟩ := bind_success success
  obtain ⟨finished, finishRun, success⟩ := bind_success success
  cases Except.ok.inj success
  rintro ⟨D, nonempty, model, holds⟩
  let : Nonempty D := nonempty
  obtain ⟨valid, _, slot, _, functions, _⟩ := Integration.transport_tables (mapError_success inputRun)
  obtain ⟨retainedHold, signedHold⟩ := taskModels_parts holds
  have signedDeclarations : FangQuantifiedPipeline.SignedDeclarationsHold
      (FullFof.reserve input.predicates.length model) slice.val := by
    rw [FangOriginalInput.checkedSlice_values (mapError_success sliceRun)]
    exact (signed_hold (encodeSigned_related (mapError_success declarationsRun)) _).mpr signedHold
  have reservedHolds :
      (retainedClauses task).Models
        (Fang.EqualityBridge.reserveInterpretation encoded.reservation.equality.val model) ∧
      FangQuantifiedPipeline.SignedDeclarationsHold
        (Fang.EqualityBridge.reserveInterpretation encoded.reservation.equality.val model) slice.val := by
    rw [slot, ← Integration.reserve_interpretation]
    exact ⟨retainedHold, signedDeclarations⟩
  have count : encoded.signature.functions.val.length = input.functions.length := by
    simpa only [List.length_map, tables] using congrArg List.length functions
  have bounded : FangQuantifiedPipeline.ProblemBelow encoded.signature.functions.val.length
      (retainedClauses task) := by
    rw [count]
    exact below
  have skolemSuccess := FangOriginalReplay.observe_success (mapError_success skolemRun)
  obtain ⟨skolemized, preserved, meaning⟩ := FangSkolemCore.skolemize_problem_independent_meaning
    skolemSuccess (Fang.EqualityBridge.reserveInterpretation encoded.reservation.equality.val model)
  have retainedModels : (Fang.QuantifiedCertificate.retained (taskDeclarations task)).Models skolemized := by
    rw [retained_taskDeclarations]
    exact (FangQuantifiedPipeline.problem_preserved preserved _ bounded).mpr reservedHolds.1
  exact Integration.Named.named_unsat_of_refuted valid (mapError_success firstRun) (mapError_success namedRun)
    (mapError_success assemblyRun) (mapError_success finishRun) model skolemized preserved
    (fun formula member =>
      ⟨⟨_, FangQuantifiedPipeline.skolemize_problem_scoped skolemSuccess formula member⟩,
        (FangSkolemCore.skolemize_problem_output skolemSuccess formula member).1,
        fun valuation => (meaning valuation).mp
          (fun declaration present => reservedHolds.2 declaration present valuation) formula member⟩)
    retainedModels refuted

end Fang.TptpCandidate.Roles.Signed

namespace Fang.TptpCandidate.Roles.Bundle.V3.Depth.Named
open FullFof Numeric
open FangQuantifiedEqualityReplay (bind_success mapError_success)

theorem prepareGoal_entails_of_refuted {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes index limits threshold maximumPredicates maximumLiterals prepared}
    (success : prepareGoal frame files maximumBytes index limits threshold maximumPredicates maximumLiterals = .ok prepared)
    (refuted : ¬ Fang.Equality.Satisfiable prepared.replay.problem) :
    GoalEntailed frame files maximumBytes bundleFuel prepared.item := by
  obtain ⟨read, before, goal, after, entry, task, readRun, selected, identified, built, replayRun⟩ :=
    prepareGoal_witness success
  obtain ⟨expanded, _, signed⟩ := readBundle_witness readRun
  have split := (Signed.goalSplits_member (List.mem_of_getElem? selected)).1
  have unsat := Signed.replayNamedTask_unsat_below_of_refuted
    (task_below (frameSound expanded.1) signed (goalTask_fromRows split built)) replayRun refuted
  exact goal_item_entailed frameSound expanded signed selected identified built unsat

/-- Checker acceptance on the no-goal task proves `ByteUnsatisfiable`; the entry refuses a bundle with a selected conjecture. -/
theorem prepareInputs_unsat_of_refuted {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes limits threshold maximumPredicates maximumLiterals prepared}
    (success : prepareInputs frame files maximumBytes limits threshold maximumPredicates maximumLiterals = .ok prepared)
    (refuted : ¬ Fang.Equality.Satisfiable prepared.problem) :
    ByteUnsatisfiable frame files maximumBytes bundleFuel := by
  obtain ⟨read, readRun, success⟩ := bind_success success
  obtain ⟨expanded, _, signed⟩ := readBundle_witness (mapError_success readRun)
  split at success
  · rename_i empty
    exact unsatisfiable_of_refuted frameSound expanded signed (List.isEmpty_iff.mp empty)
      (Signed.replayNamedTask_unsat_below_of_refuted (task_below (frameSound expanded.1) signed (inputsTask_fromRows read.input))
        (mapError_success success) refuted)
  · cases success


/-! Acceptance of version-8 and version-9 certificates. -/

inductive SplitAcceptError where
  | task : TaskError → SplitAcceptError
  | certificate : Fang.SplitCertificateInput.CertificateError → SplitAcceptError

/-- The version-8 entry's errors in the split entry's terms. -/
def legacyError : AcceptError → SplitAcceptError
  | .task error => .task error
  | .certificate error => .certificate (.legacy error)

def acceptsGoalSplit (frame : Frame) (files : List (Coverage.Key × List UInt8)) (maximumBytes index : Nat)
    (proof : String) (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) :
    Except SplitAcceptError Coverage.Item := do
  let prepared ← (prepareGoal frame files maximumBytes index limits threshold maximumPredicates maximumLiterals).mapError .task
  (Fang.SplitCertificateInput.checkProblem prepared.replay.problem prepared.replay.functionArities
    prepared.replay.predicateArities maximumPredicates.val proof).mapError .certificate
  pure prepared.item

def acceptsInputsSplit (frame : Frame) (files : List (Coverage.Key × List UInt8)) (maximumBytes : Nat)
    (proof : String) (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) :
    Except SplitAcceptError Unit := do
  let prepared ← (prepareInputs frame files maximumBytes limits threshold maximumPredicates maximumLiterals).mapError .task
  (Fang.SplitCertificateInput.checkProblem prepared.problem prepared.functionArities prepared.predicateArities
    maximumPredicates.val
    proof).mapError .certificate

theorem acceptsGoalSplit_entails {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes index proof limits threshold maximumPredicates maximumLiterals item}
    (accepted : acceptsGoalSplit frame files maximumBytes index proof limits threshold maximumPredicates
      maximumLiterals = .ok item) :
    GoalEntailed frame files maximumBytes bundleFuel item := by
  obtain ⟨prepared, run, rest⟩ := bind_success accepted
  obtain ⟨_, checked, finished⟩ := bind_success rest
  cases Except.ok.inj finished
  exact prepareGoal_entails_of_refuted frameSound (mapError_success run)
    (Fang.SplitCertificateInput.checkProblem_unsat (mapError_success checked))

theorem acceptsInputsSplit_unsat {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes proof limits threshold maximumPredicates maximumLiterals}
    (accepted : acceptsInputsSplit frame files maximumBytes proof limits threshold maximumPredicates
      maximumLiterals = .ok ()) :
    ByteUnsatisfiable frame files maximumBytes bundleFuel := by
  obtain ⟨prepared, run, checked⟩ := bind_success accepted
  exact prepareInputs_unsat_of_refuted frameSound (mapError_success run)
    (Fang.SplitCertificateInput.checkProblem_unsat (mapError_success checked))

/-- Theorem endpoint: at least one selected conjecture, and an accepted certificate for every goal item. -/
theorem acceptsGoalsSplit_theorem {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes bundle items limits threshold maximumPredicates maximumLiterals}
    (expanded : Expanded frame files maximumBytes bundleFuel bundle items)
    (nonempty : goalItems bundle items ≠ [])
    (accepted : ∀ pair ∈ goalItems bundle items, ∃ index proof,
      acceptsGoalSplit frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals =
        .ok pair.1) :
    ByteTheorem frame files maximumBytes bundleFuel :=
  byteTheorem_of_entailed expanded nonempty fun pair member => by
    obtain ⟨index, proof, run⟩ := accepted pair member
    exact acceptsGoalSplit_entails frameSound run

/-- On a text whose version token is not 9 the split goal entry returns the version-8 entry's result. -/
theorem acceptsGoalSplit_not_nine {frame files maximumBytes index proof limits threshold maximumPredicates
    maximumLiterals} (other : Fang.SplitCertificateInput.versionNine proof = false) :
    acceptsGoalSplit frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals =
      (acceptsGoal frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals).mapError
        legacyError := by
  unfold acceptsGoalSplit acceptsGoal
  simp only [Fang.SplitCertificateInput.checkProblem_not_nine other]
  cases prepareGoal frame files maximumBytes index limits threshold maximumPredicates maximumLiterals with
  | error error => rfl
  | ok prepared =>
    simp only [Except.mapError, Bind.bind, Except.bind]
    cases FullFof.Integration.checkProblem prepared.replay.problem prepared.replay.functionArities
      prepared.replay.predicateArities proof <;> rfl

/-- On a text whose version token is not 9 the split inputs entry returns the version-8 entry's result. -/
theorem acceptsInputsSplit_not_nine {frame files maximumBytes proof limits threshold maximumPredicates
    maximumLiterals} (other : Fang.SplitCertificateInput.versionNine proof = false) :
    acceptsInputsSplit frame files maximumBytes proof limits threshold maximumPredicates maximumLiterals =
      (acceptsInputs frame files maximumBytes proof limits threshold maximumPredicates maximumLiterals).mapError
        legacyError := by
  unfold acceptsInputsSplit acceptsInputs
  simp only [Fang.SplitCertificateInput.checkProblem_not_nine other]
  cases prepareInputs frame files maximumBytes limits threshold maximumPredicates maximumLiterals with
  | error error => rfl
  | ok prepared =>
    simp only [Except.mapError, Bind.bind, Except.bind]
    cases FullFof.Integration.checkProblem prepared.problem prepared.functionArities
      prepared.predicateArities proof <;> rfl

end Fang.TptpCandidate.Roles.Bundle.V3.Depth.Named
