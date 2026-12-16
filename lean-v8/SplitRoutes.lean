/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Version-9 acceptance on the single-file, axiom bundle and cited signed routes. Each entry is the version-8
   entry with `SplitCertificateInput.checkProblem` in place of the version-8 `checkProblem`. Each soundness proof
   is the version-8 proof restated from a refutation of the prepared problem instead of an accepted ordered
   certificate, and each entry returns the version-8 entry's result on every text whose version token is not 9. -/
import NamedDepthEntry
import BundleReplayLimit
import NamedCitedDepth
import SplitAccept

open Aeneas Aeneas.Std

/-! Single-file route. -/

namespace Fang.TptpCandidate.FullFof.Integration.Named
open Fang.QuantifiedCertificate FangQuantifiedPipeline FangNaming
open Fang.TptpCandidate.FullFof.Integration
open FangQuantifiedEqualityReplay (bind_success mapError_success)

/-- `replayNamedFrom_check_unsat` from a refutation of the prepared problem. -/
theorem replayNamedFrom_unsat_of_refuted {numeric limits threshold maximumPredicates maximumLiterals prepared}
    (below : ∀ value ∈ numeric.declarations, DeclarationBelow numeric.functions.length value)
    (success : replayNamedFrom numeric limits threshold maximumPredicates maximumLiterals = .ok prepared)
    (refuted : ¬ Fang.Equality.Satisfiable prepared.problem) :
    ¬ numeric.Satisfiable := by
  unfold replayNamedFrom at success
  obtain ⟨encoded, inputRun, success⟩ := bind_success success
  obtain ⟨transformed, skolemRun, success⟩ := bind_success success
  obtain ⟨first, firstRun, success⟩ := bind_success success
  obtain ⟨named, namedRun, success⟩ := bind_success success
  obtain ⟨ordinary, assemblyRun, success⟩ := bind_success success
  rintro ⟨D, nonempty, original, holds⟩
  let : Nonempty D := nonempty
  have inputSuccess := mapError_twice inputRun
  obtain ⟨valid, _, slot, _, functions, _⟩ := transport_tables inputSuccess
  have count : encoded.signature.functions.val.length = numeric.functions.length := by
    simpa only [List.length_map] using congrArg List.length functions
  have bounded : ProblemBelow encoded.signature.functions.val.length (retained numeric.declarations) := by
    rw [count]
    exact retained_below below
  have reservedHolds :
      (retained numeric.declarations).Models
        (Fang.EqualityBridge.reserveInterpretation encoded.reservation.equality.val original) ∧
      SignedDeclarationsHold
        (Fang.EqualityBridge.reserveInterpretation encoded.reservation.equality.val original)
        encoded.declarations.val := by
    rw [slot, ← reserve_interpretation]
    exact transport_models inputSuccess holds
  have skolemSuccess := FangOriginalReplay.observe_success (mapError_twice skolemRun)
  obtain ⟨skolemized, preserved, meaning⟩ := FangSkolemCore.skolemize_problem_independent_meaning
    skolemSuccess (Fang.EqualityBridge.reserveInterpretation encoded.reservation.equality.val original)
  exact named_unsat_of_refuted valid firstRun (mapError_twice namedRun) (mapError_twice assemblyRun)
    (finishNamed_success success) original
    skolemized preserved
    (fun formula member =>
      ⟨⟨_, skolemize_problem_scoped skolemSuccess formula member⟩,
        (FangSkolemCore.skolemize_problem_output skolemSuccess formula member).1,
        fun valuation => (meaning valuation).mp
          (fun declaration present => reservedHolds.2 declaration present valuation) formula member⟩)
    ((problem_preserved preserved _ bounded).mpr reservedHolds.1) refuted

/-- `prepareNamedD_check_original_unsat` from a refutation of the prepared problem. -/
theorem prepareNamedD_original_unsat_of_refuted {limit maxDepth bytes maximumBytes limits threshold maximumPredicates
    maximumLiterals prepared}
    (success : prepareNamedD limit maxDepth bytes maximumBytes limits threshold maximumPredicates maximumLiterals =
      .ok prepared)
    (refuted : ¬ Fang.Equality.Satisfiable prepared.problem) :
    ¬ CnfBoolean.BytesSatisfiable bytes maximumBytes := by
  obtain ⟨numeric, decoded, replayRun⟩ := bind_success success
  obtain ⟨values, parsed, numericRun⟩ := decodeNumericLimitedD_witness (mapError_success decoded)
  exact decodeUpToD_readInput_unsat parsed numericRun
    (replayNamedFrom_unsat_of_refuted (readInput_below numericRun) replayRun refuted)

inductive AcceptNamedSplitError where
  | replay : NamedError → AcceptNamedSplitError
  | certificate : Fang.SplitCertificateInput.CertificateError → AcceptNamedSplitError

/-- `acceptsNamedD` with the version-9 envelope and checker. -/
def acceptsNamedSplitD (limit maxDepth : Nat) (bytes : List UInt8) (maximumBytes : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) :
    Except AcceptNamedSplitError Unit := do
  let prepared ← (prepareNamedD limit maxDepth bytes maximumBytes limits threshold maximumPredicates
    maximumLiterals).mapError .replay
  (Fang.SplitCertificateInput.checkProblem prepared.problem prepared.functionArities prepared.predicateArities
    maximumPredicates.val
    proof).mapError .certificate

/-- Acceptance proves that the original bytes have no model. -/
theorem acceptsNamedSplitD_original_unsat {limit maxDepth bytes maximumBytes proof limits threshold
    maximumPredicates maximumLiterals}
    (accepted : acceptsNamedSplitD limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
      maximumLiterals = .ok ()) :
    ¬ CnfBoolean.BytesSatisfiable bytes maximumBytes := by
  obtain ⟨prepared, replayRun, checked⟩ := bind_success accepted
  exact prepareNamedD_original_unsat_of_refuted (mapError_success replayRun)
    (Fang.SplitCertificateInput.checkProblem_unsat (mapError_success checked))

/-- The version-8 entry's errors in the split entry's terms. -/
def namedLegacyError : AcceptNamedError → AcceptNamedSplitError
  | .replay error => .replay error
  | .certificate error => .certificate (.legacy error)

/-- On a text whose version token is not 9 the split entry returns the version-8 entry's result. -/
theorem acceptsNamedSplitD_not_nine {limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
    maximumLiterals} (other : Fang.SplitCertificateInput.versionNine proof = false) :
    acceptsNamedSplitD limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates maximumLiterals =
      (acceptsNamedD limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
        maximumLiterals).mapError namedLegacyError := by
  unfold acceptsNamedSplitD acceptsNamedD
  simp only [Fang.SplitCertificateInput.checkProblem_not_nine other]
  cases prepareNamedD limit maxDepth bytes maximumBytes limits threshold maximumPredicates maximumLiterals with
  | error error => rfl
  | ok prepared =>
    simp only [Except.mapError, Bind.bind, Except.bind]
    cases checkProblem prepared.problem prepared.functionArities prepared.predicateArities proof <;> rfl

end Fang.TptpCandidate.FullFof.Integration.Named

/-! Axiom bundle route. -/

namespace Fang.TptpCandidate.FullFof.Coverage.BundleV8
open Aeneas.Std
open Fang.QuantifiedCertificate FangQuantifiedPipeline
open FangQuantifiedEqualityReplay (bind_success mapError_success)
open Fang.TptpCandidate.FullFof.Integration
open Fang.TptpCandidate.FullFof.Coverage.FramerV2

/-- `replayFrom_check_unsat` from a refutation of the prepared problem. -/
theorem replayFrom_unsat_of_refuted {numeric limits maximumPredicates maximumLiterals prepared}
    (below : ∀ value ∈ numeric.declarations, DeclarationBelow numeric.functions.length value)
    (success : replayFrom numeric limits maximumPredicates maximumLiterals = .ok prepared)
    (refuted : ¬ Fang.Equality.Satisfiable prepared.problem) :
    ¬ numeric.Satisfiable := by
  obtain ⟨encoded, transformed, blocks, ordinary, _, inputRun, skolemRun, steps, layout, converted⟩ :=
    replayFrom_witness success
  rintro ⟨D, nonempty, original, holds⟩
  let : Nonempty D := nonempty
  obtain ⟨valid, _, slot, _, functions, _⟩ := transport_tables inputRun
  have count : encoded.signature.functions.val.length = numeric.functions.length := by
    simpa only [List.length_map] using congrArg List.length functions
  have bounded : ProblemBelow encoded.signature.functions.val.length (retained numeric.declarations) := by
    rw [count]
    exact retained_below below
  have originalHolds := transport_models inputRun holds
  have reservedHolds :
      (retained numeric.declarations).Models
        (Fang.EqualityBridge.reserveInterpretation encoded.reservation.equality.val original) ∧
      SignedDeclarationsHold
        (Fang.EqualityBridge.reserveInterpretation encoded.reservation.equality.val original)
        encoded.declarations.val := by
    rw [slot, ← reserve_interpretation]
    exact originalHolds
  obtain ⟨extended, preserved, grouped⟩ := skolem_actual_problem_models skolemRun
    (retained numeric.declarations) bounded blocks steps
    (Fang.EqualityBridge.reserveInterpretation encoded.reservation.equality.val original)
  have groupedModel := grouped.mpr reservedHolds
  have mixedModel : ordinary.Models extended := (mixedLayout_models layout extended).mpr
    ((FangQuantifiedPipeline.models_append extended _ _).mp groupedModel)
  have equalityModel := (FangQuantifiedEquality.actualProblem_models original extended
    encoded.reservation encoded.signature.functions.val.length valid preserved converted).mp mixedModel
  exact refuted ⟨D, nonempty, Fang.EqualityBridge.recoverInterpretation original extended, equalityModel⟩

end Fang.TptpCandidate.FullFof.Coverage.BundleV8

namespace Fang.TptpCandidate.FullFof.Coverage.BundleLimit
open Aeneas.Std
open Fang.QuantifiedCertificate FangQuantifiedPipeline
open FangQuantifiedEqualityReplay (bind_success mapError_success)
open Fang.TptpCandidate.FullFof.Integration
open Fang.TptpCandidate.FullFof.Coverage
open Fang.TptpCandidate.FullFof.Coverage.FramerV2 (wellShaped objectNames NamedSeparated)
open Fang.TptpCandidate.FullFof.Coverage.FramerLimit (Frame FrameSound ByteBundleSatisfiable frameBundle
  frameBundleHashed)
open Fang.TptpCandidate.FullFof.Coverage.BundleV8 (bundleFuel BundleReplayError BundleAcceptError
  replayFrom_unsat_of_refuted)

inductive BundleSplitAcceptError where
  | replay : BundleReplayError → BundleSplitAcceptError
  | certificate : Fang.SplitCertificateInput.CertificateError → BundleSplitAcceptError

/-- `acceptsBundle` with the version-9 envelope and checker. -/
def acceptsBundleSplit (frame : Frame) (files : List (Key × List UInt8)) (maximumBytes : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (maximumPredicates maximumLiterals : Usize) :
    Except BundleSplitAcceptError Unit := do
  let prepared ← (prepareBundle frame files maximumBytes limits maximumPredicates maximumLiterals).mapError .replay
  (Fang.SplitCertificateInput.checkProblem prepared.problem prepared.functionArities prepared.predicateArities
    maximumPredicates.val
    proof).mapError .certificate

/-- Acceptance excludes every model of the bundle under a sound frame, distinct objects separated. -/
theorem acceptsBundleSplit_original_unsat {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes proof limits maximumPredicates maximumLiterals}
    (accepted : acceptsBundleSplit frame files maximumBytes proof limits maximumPredicates maximumLiterals =
      .ok ()) :
    ¬ ByteBundleSatisfiable frame files maximumBytes bundleFuel := by
  obtain ⟨prepared, prepareRun, checked⟩ := bind_success accepted
  obtain ⟨numeric, numericRun, replayRun⟩ := bind_success (mapError_success prepareRun)
  have numericOk := mapError_success numericRun
  exact bundleNumeric_unsat frameSound numericOk
    (replayFrom_unsat_of_refuted (bundleNumeric_below frameSound numericOk) (mapError_success replayRun)
      (Fang.SplitCertificateInput.checkProblem_unsat (mapError_success checked)))

theorem acceptsBundleSplit_refuted {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes proof limits maximumPredicates maximumLiterals}
    (accepted : acceptsBundleSplit frame files maximumBytes proof limits maximumPredicates maximumLiterals =
      .ok ()) :
    BundleRefuted frame files maximumBytes bundleFuel := by
  refine ⟨?_, acceptsBundleSplit_original_unsat frameSound accepted⟩
  obtain ⟨prepared, prepareRun, _⟩ := bind_success accepted
  obtain ⟨numeric, numericRun, _⟩ := bind_success (mapError_success prepareRun)
  obtain ⟨bundle, items, _, framed, shaped, expanded, _, _⟩ := bundleNumeric_witness (mapError_success numericRun)
  exact ⟨bundle, items, framed, shaped, expanded⟩

/-- The native frame: acceptance refutes the bundle under the list framer at the record's limit. -/
theorem acceptsBundleSplitLimited_refuted {files maximumBytes proof limits maximumPredicates maximumLiterals}
    (accepted : acceptsBundleSplit limited files maximumBytes proof limits maximumPredicates maximumLiterals =
      .ok ()) :
    BundleRefuted limitedSpecification files maximumBytes bundleFuel := by
  rw [limited_eq] at accepted
  exact acceptsBundleSplit_refuted limitedSpecification_sound accepted

/-- The version-8 entry's errors in the split entry's terms. -/
def bundleLegacyError : BundleAcceptError → BundleSplitAcceptError
  | .replay error => .replay error
  | .certificate error => .certificate (.legacy error)

/-- On a text whose version token is not 9 the split entry returns the version-8 entry's result. -/
theorem acceptsBundleSplit_not_nine {frame files maximumBytes proof limits maximumPredicates maximumLiterals}
    (other : Fang.SplitCertificateInput.versionNine proof = false) :
    acceptsBundleSplit frame files maximumBytes proof limits maximumPredicates maximumLiterals =
      (acceptsBundle frame files maximumBytes proof limits maximumPredicates maximumLiterals).mapError
        bundleLegacyError := by
  unfold acceptsBundleSplit acceptsBundle
  simp only [Fang.SplitCertificateInput.checkProblem_not_nine other]
  cases prepareBundle frame files maximumBytes limits maximumPredicates maximumLiterals with
  | error error => rfl
  | ok prepared =>
    simp only [Except.mapError, Bind.bind, Except.bind]
    cases checkProblem prepared.problem prepared.functionArities prepared.predicateArities proof <;> rfl

end Fang.TptpCandidate.FullFof.Coverage.BundleLimit

/-! Cited signed route. -/

namespace Fang.TptpCandidate.Roles.Bundle.V3.Depth.Named
open FullFof Numeric
open FangQuantifiedEqualityReplay (bind_success mapError_success)

/-- `prepareGoalCited_check_entails` from a refutation of the prepared problem. -/
theorem prepareGoalCited_entails_of_refuted {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes index cited limits threshold maximumPredicates maximumLiterals prepared}
    (success : prepareGoalCited frame files maximumBytes index cited limits threshold maximumPredicates maximumLiterals =
      .ok prepared)
    (refuted : ¬ Fang.Equality.Satisfiable prepared.replay.problem) :
    GoalEntailed frame files maximumBytes bundleFuel prepared.item := by
  obtain ⟨read, entry, input, position, before, goal, after, keptEntry, task, readRun, identified, readKept,
    located, selected, built, replayRun⟩ := prepareGoalCited_witness success
  obtain ⟨expanded, _, _⟩ := readBundle_witness readRun
  have sound := frameSound expanded.1
  have sub := keptItems_sublist read.items cited (some prepared.item)
  have split := (Signed.goalSplits_member (List.mem_of_getElem? selected)).1
  have unsat := Signed.replayNamedTask_unsat_below_of_refuted
    (task_below sound readKept (goalTask_fromRows split built)) replayRun refuted
  have holds := goal_holds_of_refuted_lifted sound sub readKept split built unsat
  have declared : goal.declaration = entryDeclaration keptEntry := by
    have chosen : ((splits input.rows).filter (fun split => decide (split.2.1.role = .conjecture)))[position]? =
        some (before, goal, after) := selected
    have mapped := congrArg (fun list => list[position]?) (goal_rows_items readKept)
    simp only [List.getElem?_map, chosen, located, Option.map_some, Option.some.injEq] at mapped
    exact mapped
  have sameEntry : keptEntry = entry := by
    have first := V2.goalItems_entry (List.mem_of_getElem? located)
    have second := V2.goalItems_entry (List.mem_of_getElem? identified)
    rw [first] at second
    simpa using second
  subst sameEntry
  refine ⟨read.bundle, read.items, keptEntry, expanded, List.mem_of_getElem? identified, ?_⟩
  intro D inhabited model separated premisesHold
  have goalHolds := holds D inhabited model separated premisesHold
  rw [declared] at goalHolds
  exact goalHolds

/-- `prepareInputsCited_check_unsat` from a refutation of the prepared problem. -/
theorem prepareInputsCited_unsat_of_refuted {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes cited limits threshold maximumPredicates maximumLiterals prepared}
    (success : prepareInputsCited frame files maximumBytes cited limits threshold maximumPredicates maximumLiterals =
      .ok prepared)
    (refuted : ¬ Fang.Equality.Satisfiable prepared.problem) :
    ByteUnsatisfiable frame files maximumBytes bundleFuel := by
  obtain ⟨read, input, readRun, empty, readKept, replayRun⟩ := prepareInputsCited_witness success
  obtain ⟨expanded, _, _⟩ := readBundle_witness readRun
  have sound := frameSound expanded.1
  have sub := keptItems_sublist read.items cited none
  have unsat := Signed.replayNamedTask_unsat_below_of_refuted
    (task_below sound readKept (inputsTask_fromRows input)) replayRun refuted
  exact ⟨read.bundle, read.items, expanded, empty, inputs_fail_of_refuted_lifted sound sub readKept unsat⟩

inductive CitedSplitAcceptError where
  | task : CitedError → CitedSplitAcceptError
  | certificate : Fang.SplitCertificateInput.CertificateError → CitedSplitAcceptError

/-- `acceptsGoalCited` with the version-9 envelope and checker. -/
def acceptsGoalCitedSplit (frame : Frame) (files : List (Coverage.Key × List UInt8)) (maximumBytes index : Nat)
    (cited : List Coverage.Item) (proof : String) (limits : FangOriginalReplay.Limits)
    (threshold maximumPredicates maximumLiterals : Usize) : Except CitedSplitAcceptError Coverage.Item := do
  let prepared ← (prepareGoalCited frame files maximumBytes index cited limits threshold maximumPredicates
    maximumLiterals).mapError .task
  (Fang.SplitCertificateInput.checkProblem prepared.replay.problem prepared.replay.functionArities
    prepared.replay.predicateArities maximumPredicates.val proof).mapError .certificate
  pure prepared.item

/-- `acceptsInputsCited` with the version-9 envelope and checker. -/
def acceptsInputsCitedSplit (frame : Frame) (files : List (Coverage.Key × List UInt8)) (maximumBytes : Nat)
    (cited : List Coverage.Item) (proof : String) (limits : FangOriginalReplay.Limits)
    (threshold maximumPredicates maximumLiterals : Usize) : Except CitedSplitAcceptError Unit := do
  let prepared ← (prepareInputsCited frame files maximumBytes cited limits threshold maximumPredicates
    maximumLiterals).mapError .task
  (Fang.SplitCertificateInput.checkProblem prepared.problem prepared.functionArities prepared.predicateArities
    maximumPredicates.val
    proof).mapError .certificate

theorem acceptsGoalCitedSplit_entails {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes index cited proof limits threshold maximumPredicates maximumLiterals item}
    (accepted : acceptsGoalCitedSplit frame files maximumBytes index cited proof limits threshold maximumPredicates
      maximumLiterals = .ok item) :
    GoalEntailed frame files maximumBytes bundleFuel item := by
  obtain ⟨prepared, run, rest⟩ := bind_success accepted
  obtain ⟨_, checked, finished⟩ := bind_success rest
  cases Except.ok.inj finished
  exact prepareGoalCited_entails_of_refuted frameSound (mapError_success run)
    (Fang.SplitCertificateInput.checkProblem_unsat (mapError_success checked))

theorem acceptsInputsCitedSplit_unsat {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes cited proof limits threshold maximumPredicates maximumLiterals}
    (accepted : acceptsInputsCitedSplit frame files maximumBytes cited proof limits threshold maximumPredicates
      maximumLiterals = .ok ()) :
    ByteUnsatisfiable frame files maximumBytes bundleFuel := by
  obtain ⟨prepared, run, checked⟩ := bind_success accepted
  exact prepareInputsCited_unsat_of_refuted frameSound (mapError_success run)
    (Fang.SplitCertificateInput.checkProblem_unsat (mapError_success checked))

/-- Theorem endpoint: at least one selected conjecture, and an accepted certificate for every goal item, each with
    its own citations. -/
theorem acceptsGoalsCitedSplit_theorem {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes bundle items limits threshold maximumPredicates maximumLiterals}
    (expanded : Expanded frame files maximumBytes bundleFuel bundle items)
    (nonempty : goalItems bundle items ≠ [])
    (accepted : ∀ pair ∈ goalItems bundle items, ∃ index cited proof,
      acceptsGoalCitedSplit frame files maximumBytes index cited proof limits threshold maximumPredicates
        maximumLiterals = .ok pair.1) :
    ByteTheorem frame files maximumBytes bundleFuel :=
  byteTheorem_of_entailed expanded nonempty fun pair member => by
    obtain ⟨index, cited, proof, run⟩ := accepted pair member
    exact acceptsGoalCitedSplit_entails frameSound run

/-- The version-8 entry's errors in the split entry's terms. -/
def citedLegacyError : CitedAcceptError → CitedSplitAcceptError
  | .task error => .task error
  | .certificate error => .certificate (.legacy error)

/-- On a text whose version token is not 9 the split cited goal entry returns the version-8 entry's result. -/
theorem acceptsGoalCitedSplit_not_nine {frame files maximumBytes index cited proof limits threshold
    maximumPredicates maximumLiterals} (other : Fang.SplitCertificateInput.versionNine proof = false) :
    acceptsGoalCitedSplit frame files maximumBytes index cited proof limits threshold maximumPredicates
        maximumLiterals =
      (acceptsGoalCited frame files maximumBytes index cited proof limits threshold maximumPredicates
        maximumLiterals).mapError citedLegacyError := by
  unfold acceptsGoalCitedSplit acceptsGoalCited
  simp only [Fang.SplitCertificateInput.checkProblem_not_nine other]
  cases prepareGoalCited frame files maximumBytes index cited limits threshold maximumPredicates
    maximumLiterals with
  | error error => rfl
  | ok prepared =>
    simp only [Except.mapError, Bind.bind, Except.bind]
    cases FullFof.Integration.checkProblem prepared.replay.problem prepared.replay.functionArities
      prepared.replay.predicateArities proof <;> rfl

/-- On a text whose version token is not 9 the split cited inputs entry returns the version-8 entry's result. -/
theorem acceptsInputsCitedSplit_not_nine {frame files maximumBytes cited proof limits threshold maximumPredicates
    maximumLiterals} (other : Fang.SplitCertificateInput.versionNine proof = false) :
    acceptsInputsCitedSplit frame files maximumBytes cited proof limits threshold maximumPredicates
        maximumLiterals =
      (acceptsInputsCited frame files maximumBytes cited proof limits threshold maximumPredicates
        maximumLiterals).mapError citedLegacyError := by
  unfold acceptsInputsCitedSplit acceptsInputsCited
  simp only [Fang.SplitCertificateInput.checkProblem_not_nine other]
  cases prepareInputsCited frame files maximumBytes cited limits threshold maximumPredicates maximumLiterals with
  | error error => rfl
  | ok prepared =>
    simp only [Except.mapError, Bind.bind, Except.bind]
    cases FullFof.Integration.checkProblem prepared.problem prepared.functionArities prepared.predicateArities
      proof <;> rfl

end Fang.TptpCandidate.Roles.Bundle.V3.Depth.Named
