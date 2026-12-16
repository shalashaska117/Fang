/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Full original-bundle traces, with proved equality witnesses. -/
import EprBundle
import CitedModels

namespace Fang.TptpCandidate.EprBundleDocument
open Aeneas.Std FullFof Roles.Bundle Roles.Bundle.V3 Roles.Bundle.V3.Depth
open Fang.QuantifiedEqualityTstp
open FangQuantifiedEqualityReplay (bind_success mapError_success)
open Fang.Equality.Epr (augment)

def decode (text : String) : Except String Fang.Equality.Epr.Certificate.Parsed :=
  match Integration.decodeV8 text with
  | .ok proof => .ok ⟨[], proof⟩
  | .error _ => Fang.Equality.Epr.Certificate.decode text

structure Output where
  prepared : BundleGoalPrepared
  certificate : Fang.Equality.Ordered.Certificate
  clauses : List Fang.Equality.Clause

inductive BuildError where
  | task : Named.TaskError → BuildError
  | certificate : String → BuildError
  | signature
  | inference : Fang.Equality.TraceError → BuildError

abbrev wellFormed := GoalDocument.NamedDepth.GoalWellFormed

def extend (prepared : BundleGoalPrepared) (theory : List Fang.Equality.Epr.Witness) : BundleGoalPrepared :=
  { prepared with replay := { prepared.replay with problem := augment prepared.replay.problem theory } }

def build (frame : Frame) (files : List (Coverage.Key × List UInt8)) (maximumBytes index : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Aeneas.Std.Usize) :
    Except BuildError Output :=
  match Named.prepareGoal frame files maximumBytes index limits threshold maximumPredicates maximumLiterals with
  | .error reason => .error (.task reason)
  | .ok original =>
    match decode proof with
    | .error reason => .error (.certificate reason)
    | .ok parsed =>
      let prepared := extend original parsed.theory
      if wellFormed prepared.replay parsed.proof then
        match retain prepared.replay.problem parsed.proof with
        | .error reason => .error (.inference reason)
        | .ok clauses => .ok ⟨prepared, parsed.proof, clauses⟩
      else .error .signature

theorem build_witness {frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals output}
    (success : build frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output) :
    ∃ original parsed,
      Named.prepareGoal frame files maximumBytes index limits threshold maximumPredicates maximumLiterals = .ok original ∧
      decode proof = .ok parsed ∧
      output.prepared = extend original parsed.theory ∧ output.certificate = parsed.proof ∧
      wellFormed output.prepared.replay output.certificate = true ∧
      retain output.prepared.replay.problem output.certificate = .ok output.clauses := by
  cases preparedRun : Named.prepareGoal frame files maximumBytes index limits threshold maximumPredicates maximumLiterals with
  | error reason => simp [build, preparedRun] at success
  | ok original =>
    cases decoded : decode proof with
    | error reason => simp [build, preparedRun, decoded] at success
    | ok parsed =>
      by_cases valid : wellFormed (extend original parsed.theory).replay parsed.proof = true
      · cases retained : retain (extend original parsed.theory).replay.problem parsed.proof with
        | error reason => simp [build, preparedRun, decoded, valid, retained] at success
        | ok clauses =>
          simp [build, preparedRun, decoded, valid, retained] at success
          subst success
          exact ⟨original, parsed, rfl, rfl, rfl, rfl, valid, retained⟩
      · simp [build, preparedRun, decoded, valid] at success

theorem build_retained {frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals output}
    (success : build frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output) :
    retain output.prepared.replay.problem output.certificate = .ok output.clauses := by
  obtain ⟨_, _, _, _, _, _, _, retained⟩ := build_witness success
  exact retained

theorem build_check {frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals output}
    (success : build frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output) :
    Fang.Equality.Ordered.check output.prepared.replay.problem output.certificate = .ok () := by
  rw [← retain_erases, build_retained success]
  rfl

theorem build_entails {frame : Frame} (frameSound : Roles.Bundle.V3.Depth.FrameSound frame)
    {files maximumBytes index proof limits threshold maximumPredicates maximumLiterals output}
    (success : build frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output) :
    GoalEntailed frame files maximumBytes bundleFuel output.prepared.item := by
  obtain ⟨original, parsed, preparedRun, _, preparedSame, proofSame, _, _⟩ := build_witness success
  have checked := build_check success
  rw [preparedSame, proofSame] at checked
  have refuted := Fang.Equality.Epr.check_original_unsat original.replay.problem parsed.theory parsed.proof checked
  have entails := Epr.prepareGoal_refuted_entails frameSound preparedRun refuted
  simpa only [preparedSame, extend] using entails

def expandedOutput (output : Output) : Expanded.Output :=
  ⟨⟨Roles.Signed.tables output.prepared.replay.input, output.prepared.replay.problem,
    output.prepared.replay.functionArities, output.prepared.replay.predicateArities⟩,
    output.certificate, output.clauses⟩

theorem rows_checked {frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals output}
    (success : build frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output) :
    Derivation.Checked output.prepared.replay.problem [] (Expanded.rows (expandedOutput output)) ∧
      (Expanded.rows (expandedOutput output)).map Prod.snd = output.clauses := by
  obtain ⟨checkedSteps, _, _, _⟩ := retain_witness (build_retained success)
  obtain ⟨values, checked, sameSteps, sameClauses⟩ := Derivation.checkSteps_rows checkedSteps
  simp only [List.nil_append] at sameClauses
  have paired : Expanded.rows (expandedOutput output) = values := by
    show output.certificate.steps.zip output.clauses = values
    rw [← sameSteps, ← sameClauses, Derivation.zip_projections]
  exact ⟨paired.symm ▸ checked, by simpa [paired] using sameClauses⟩

theorem final_row_empty {frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals output}
    (success : build frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output) :
    ((Expanded.rows (expandedOutput output))[output.certificate.final]?).map Prod.snd = some [] ∧
      output.certificate.final + 1 = (Expanded.rows (expandedOutput output)).length := by
  obtain ⟨_, _, last, empty⟩ := retain_witness (build_retained success)
  have clauses := (rows_checked success).2
  have clausesLength := congrArg List.length clauses
  simp only [List.length_map] at clausesLength
  refine ⟨?_, by rw [clausesLength]; exact last⟩
  rw [← clauses] at empty
  simpa using empty

#print axioms build_witness
#print axioms build_check
#print axioms build_entails
#print axioms rows_checked
#print axioms final_row_empty
end Fang.TptpCandidate.EprBundleDocument