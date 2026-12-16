/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   EPR equality acceptance over the sealed original include bundle. -/
import EprCertificate
import NamedRoleDepth
import NamedSignedModels

namespace Fang.TptpCandidate.Roles.Bundle.V3.Depth.Epr
open Aeneas.Std FullFof Numeric
open FangQuantifiedEqualityReplay (bind_success mapError_success)

theorem replay_refuted {input task limits threshold maximumPredicates maximumLiterals prepared}
    (below : FangQuantifiedPipeline.ProblemBelow input.functions.length (retainedClauses task))
    (success : Signed.replayNamedTask input task limits threshold maximumPredicates maximumLiterals = .ok prepared)
    (refuted : ¬ Fang.Equality.Satisfiable prepared.problem) : ¬ TaskSatisfiable input task := by
  intro satisfiable
  exact refuted (Signed.replayNamedTask_models_below below success satisfiable)

theorem prepareGoal_refuted_entails {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes index limits threshold maximumPredicates maximumLiterals prepared}
    (success : Named.prepareGoal frame files maximumBytes index limits threshold maximumPredicates maximumLiterals = .ok prepared)
    (refuted : ¬ Fang.Equality.Satisfiable prepared.replay.problem) :
    GoalEntailed frame files maximumBytes bundleFuel prepared.item := by
  obtain ⟨read, before, goal, after, entry, task, readRun, selected, identified, built, replayRun⟩ :=
    Named.prepareGoal_witness success
  obtain ⟨expanded, _, signed⟩ := readBundle_witness readRun
  have split := (Signed.goalSplits_member (List.mem_of_getElem? selected)).1
  have unsat := replay_refuted (task_below (frameSound expanded.1) signed (goalTask_fromRows split built)) replayRun refuted
  exact goal_item_entailed frameSound expanded signed selected identified built unsat

theorem prepareInputs_refuted_unsat {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes limits threshold maximumPredicates maximumLiterals prepared}
    (success : Named.prepareInputs frame files maximumBytes limits threshold maximumPredicates maximumLiterals = .ok prepared)
    (refuted : ¬ Fang.Equality.Satisfiable prepared.problem) :
    ByteUnsatisfiable frame files maximumBytes bundleFuel := by
  obtain ⟨read, readRun, success⟩ := bind_success success
  obtain ⟨expanded, _, signed⟩ := readBundle_witness (mapError_success readRun)
  split at success
  · rename_i empty
    exact unsatisfiable_of_refuted frameSound expanded signed (List.isEmpty_iff.mp empty)
      (replay_refuted (task_below (frameSound expanded.1) signed (inputsTask_fromRows read.input))
        (mapError_success success) refuted)
  · cases success

def acceptsGoal (frame : Frame) (files : List (Coverage.Key × List UInt8)) (maximumBytes index : Nat)
    (proof : String) (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) :
    Except Named.AcceptError Coverage.Item := do
  let prepared ← (Named.prepareGoal frame files maximumBytes index limits threshold maximumPredicates maximumLiterals).mapError .task
  (Fang.Equality.Epr.Certificate.checkProblem prepared.replay.problem prepared.replay.functionArities
    prepared.replay.predicateArities proof).mapError .certificate
  pure prepared.item

def acceptsInputs (frame : Frame) (files : List (Coverage.Key × List UInt8)) (maximumBytes : Nat)
    (proof : String) (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) :
    Except Named.AcceptError Unit := do
  let prepared ← (Named.prepareInputs frame files maximumBytes limits threshold maximumPredicates maximumLiterals).mapError .task
  (Fang.Equality.Epr.Certificate.checkProblem prepared.problem prepared.functionArities prepared.predicateArities proof).mapError .certificate

theorem acceptsGoal_entails {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes index proof limits threshold maximumPredicates maximumLiterals item}
    (accepted : acceptsGoal frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok item) :
    GoalEntailed frame files maximumBytes bundleFuel item := by
  obtain ⟨prepared, run, rest⟩ := bind_success accepted
  obtain ⟨_, checked, finished⟩ := bind_success rest
  cases Except.ok.inj finished
  exact prepareGoal_refuted_entails frameSound (mapError_success run)
    (Fang.Equality.Epr.Certificate.checkProblem_unsat (mapError_success checked))

theorem acceptsInputs_unsat {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes proof limits threshold maximumPredicates maximumLiterals}
    (accepted : acceptsInputs frame files maximumBytes proof limits threshold maximumPredicates maximumLiterals = .ok ()) :
    ByteUnsatisfiable frame files maximumBytes bundleFuel := by
  obtain ⟨prepared, run, checked⟩ := bind_success accepted
  exact prepareInputs_refuted_unsat frameSound (mapError_success run)
    (Fang.Equality.Epr.Certificate.checkProblem_unsat (mapError_success checked))

theorem acceptsGoals_theorem {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes bundle items limits threshold maximumPredicates maximumLiterals}
    (expanded : Expanded frame files maximumBytes bundleFuel bundle items)
    (nonempty : goalItems bundle items ≠ [])
    (accepted : ∀ pair ∈ goalItems bundle items, ∃ index proof,
      acceptsGoal frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok pair.1) :
    ByteTheorem frame files maximumBytes bundleFuel :=
  byteTheorem_of_entailed expanded nonempty fun pair member => by
    obtain ⟨index, proof, run⟩ := accepted pair member
    exact acceptsGoal_entails frameSound run

#print axioms replay_refuted
#print axioms prepareGoal_refuted_entails
#print axioms prepareInputs_refuted_unsat
#print axioms acceptsGoal_entails
#print axioms acceptsInputs_unsat
#print axioms acceptsGoals_theorem
end Fang.TptpCandidate.Roles.Bundle.V3.Depth.Epr
