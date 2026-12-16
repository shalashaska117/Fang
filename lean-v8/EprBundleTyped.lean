/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Typed failures and one proof reconstruction per exported document. -/
import EprBundleLabelledGoalSemantics
import EprBundleLabelledInputsDocument

namespace Fang.TptpCandidate.EprBundleTyped
open Aeneas.Std FullFof Roles.Bundle Roles.Bundle.V3 Roles.Bundle.V3.Depth
open Fang.QuantifiedEqualityTstp
open FangQuantifiedEqualityReplay (bind_success mapError_success)
open EprBundleDocument (BuildError wellFormed)

def decode (text : String) : Except String Fang.Equality.Epr.Certificate.Parsed :=
  match Integration.decodeV8 text with
  | .ok proof => .ok ⟨[], proof⟩
  | .error error =>
    if error.startsWith "resource-exhaustion" then .error error
    else Fang.Equality.Epr.Certificate.decode text

theorem decode_refines {text parsed} (success : decode text = .ok parsed) :
    EprBundleDocument.decode text = .ok parsed := by
  cases original : Integration.decodeV8 text with
  | ok proof => simpa only [decode, EprBundleDocument.decode, original] using success
  | error error =>
    simp only [decode, original] at success
    split at success
    · cases success
    · simpa only [EprBundleDocument.decode, original] using success

def buildGoal (frame : Frame) (files : List (Coverage.Key × List UInt8)) (maximumBytes index : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) :
    Except BuildError EprBundleDocument.Output :=
  match Named.prepareGoal frame files maximumBytes index limits threshold maximumPredicates maximumLiterals with
  | .error reason => .error (.task reason)
  | .ok original =>
    match decode proof with
    | .error reason => .error (.certificate reason)
    | .ok parsed =>
      let prepared := EprBundleDocument.extend original parsed.theory
      if wellFormed prepared.replay parsed.proof then
        match retain prepared.replay.problem parsed.proof with
        | .error reason => .error (.inference reason)
        | .ok clauses => .ok ⟨prepared, parsed.proof, clauses⟩
      else .error .signature

theorem buildGoal_refines {frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals output}
    (success : buildGoal frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output) :
    EprBundleDocument.build frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output := by
  cases prepared : Named.prepareGoal frame files maximumBytes index limits threshold maximumPredicates maximumLiterals with
  | error reason => simp [buildGoal, prepared] at success
  | ok original =>
    cases decoded : decode proof with
    | error reason => simp [buildGoal, prepared, decoded] at success
    | ok parsed =>
      simp only [buildGoal, EprBundleDocument.build, prepared, decoded, decode_refines decoded] at success ⊢
      convert success using 1

def buildInputs (frame : Frame) (files : List (Coverage.Key × List UInt8)) (maximumBytes : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) :
    Except BuildError EprBundleDocument.Inputs.Output :=
  match Named.prepareInputs frame files maximumBytes limits threshold maximumPredicates maximumLiterals with
  | .error reason => .error (.task reason)
  | .ok original =>
    match decode proof with
    | .error reason => .error (.certificate reason)
    | .ok parsed =>
      let prepared := EprBundleDocument.Inputs.extend original parsed.theory
      if wellFormed prepared parsed.proof then
        match retain prepared.problem parsed.proof with
        | .error reason => .error (.inference reason)
        | .ok clauses => .ok ⟨prepared, parsed.proof, clauses⟩
      else .error .signature

theorem buildInputs_refines {frame files maximumBytes proof limits threshold maximumPredicates maximumLiterals output}
    (success : buildInputs frame files maximumBytes proof limits threshold maximumPredicates maximumLiterals = .ok output) :
    EprBundleDocument.Inputs.build frame files maximumBytes proof limits threshold maximumPredicates maximumLiterals = .ok output := by
  cases prepared : Named.prepareInputs frame files maximumBytes limits threshold maximumPredicates maximumLiterals with
  | error reason => simp [buildInputs, prepared] at success
  | ok original =>
    cases decoded : decode proof with
    | error reason => simp [buildInputs, prepared, decoded] at success
    | ok parsed =>
      simp only [buildInputs, EprBundleDocument.Inputs.build, prepared, decoded, decode_refines decoded] at success ⊢
      convert success using 1

inductive Error where
  | build : BuildError → Error
  | source : V2.ReadError → Error
  | missingGoal
  | goalFormula : String → Error
  | document : String → Error

def exportGoal (frame : Frame) (maxDepth : Nat) (files : List (Coverage.Key × List UInt8))
    (maximumBytes index : Nat) (proof : String) (limits : FangOriginalReplay.Limits)
    (threshold maximumPredicates maximumLiterals : Usize) : Except Error String := do
  let output ← (buildGoal frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals).mapError .build
  let read ← (readBundle frame files maximumBytes).mapError .source
  let some source := EprBundleLabelledDocument.goalSource read.bundle read.items output.prepared.item
    | .error .missingGoal
  let formula ← (EprBundleLabelledDocument.goalFormula source.original).mapError .goalFormula
  let values := EprBundleLabelledDocument.labelledEntries read.bundle read.items
  let labels := GoalDocument.NamedDepth.goalLabels (GoalDocument.NamedDepth.atomNames values)
    (Expanded.rows (EprBundleDocument.expandedOutput output)).length
  (EprBundleLabelledDocument.goalDocumentOf maxDepth output read source formula
    (EprBundleDocument.outputNames output.prepared.replay) labels.1 labels.2.1 labels.2.2).mapError .document

theorem exportGoal_refines {frame maxDepth files maximumBytes index proof limits threshold maximumPredicates maximumLiterals text}
    (success : exportGoal frame maxDepth files maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok text) :
    ∃ proposed negatedLabel groupLabel labels,
      EprBundleLabelledDocument.goalDocument frame maxDepth files maximumBytes index proof limits threshold maximumPredicates maximumLiterals
        proposed negatedLabel groupLabel labels = .ok text := by
  unfold exportGoal at success
  obtain ⟨output, built, success⟩ := bind_success success
  obtain ⟨read, readRun, success⟩ := bind_success success
  split at success
  · rename_i source sourceAt
    obtain ⟨formula, formulaRun, rendered⟩ := bind_success success
    have checked := buildGoal_refines (mapError_success built)
    have decoded := mapError_success readRun
    have original := mapError_success formulaRun
    let labels := GoalDocument.NamedDepth.goalLabels
      (GoalDocument.NamedDepth.atomNames (EprBundleLabelledDocument.labelledEntries read.bundle read.items))
      (Expanded.rows (EprBundleDocument.expandedOutput output)).length
    refine ⟨EprBundleDocument.outputNames output.prepared.replay, labels.1, labels.2.1, labels.2.2, ?_⟩
    simpa only [EprBundleLabelledDocument.goalDocument, checked, decoded, sourceAt, original,
      Except.mapError, Bind.bind, Except.bind] using mapError_success rendered
  · cases success

def exportInputs (frame : Frame) (maxDepth : Nat) (files : List (Coverage.Key × List UInt8))
    (maximumBytes : Nat) (proof : String) (limits : FangOriginalReplay.Limits)
    (threshold maximumPredicates maximumLiterals : Usize) : Except Error String := do
  let output ← (buildInputs frame files maximumBytes proof limits threshold maximumPredicates maximumLiterals).mapError .build
  let read ← (readBundle frame files maximumBytes).mapError .source
  let values := EprBundleLabelledDocument.labelledEntries read.bundle read.items
  let labels := GoalDocument.NamedDepth.goalLabels (GoalDocument.NamedDepth.atomNames values)
    (Expanded.rows (EprBundleDocument.Inputs.expandedOutput output)).length
  (EprBundleLabelledDocument.Inputs.documentOf maxDepth output read
    (EprBundleDocument.outputNames output.prepared) labels.2.1 labels.2.2).mapError .document

theorem exportInputs_refines {frame maxDepth files maximumBytes proof limits threshold maximumPredicates maximumLiterals text}
    (success : exportInputs frame maxDepth files maximumBytes proof limits threshold maximumPredicates maximumLiterals = .ok text) :
    ∃ proposed groupLabel labels,
      EprBundleLabelledDocument.Inputs.document frame maxDepth files maximumBytes proof limits threshold maximumPredicates maximumLiterals
        proposed groupLabel labels = .ok text := by
  unfold exportInputs at success
  obtain ⟨output, built, success⟩ := bind_success success
  obtain ⟨read, readRun, rendered⟩ := bind_success success
  have checked := buildInputs_refines (mapError_success built)
  have decoded := mapError_success readRun
  let labels := GoalDocument.NamedDepth.goalLabels
    (GoalDocument.NamedDepth.atomNames (EprBundleLabelledDocument.labelledEntries read.bundle read.items))
    (Expanded.rows (EprBundleDocument.Inputs.expandedOutput output)).length
  refine ⟨EprBundleDocument.outputNames output.prepared, labels.2.1, labels.2.2, ?_⟩
  simpa only [EprBundleLabelledDocument.Inputs.document, checked, decoded, Except.mapError, Bind.bind, Except.bind]
    using mapError_success rendered

#print axioms decode_refines
#print axioms buildGoal_refines
#print axioms buildInputs_refines
#print axioms exportGoal_refines
#print axioms exportInputs_refines
end Fang.TptpCandidate.EprBundleTyped
