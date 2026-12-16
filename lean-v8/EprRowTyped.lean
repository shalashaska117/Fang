import EprRowDocuments

namespace Fang.TptpCandidate.EprRowTyped
open Aeneas.Std FullFof Roles.Bundle Roles.Bundle.V3 Roles.Bundle.V3.Depth
open Fang.QuantifiedEqualityTstp
open EprBundleTyped (buildGoal buildInputs buildGoal_refines buildInputs_refines)
open FangQuantifiedEqualityReplay (bind_success mapError_success)

def exportGoal (frame : Frame) (maxDepth : Nat) (files : List (Coverage.Key × List UInt8))
    (maximumBytes index : Nat) (proof : String) (limits : FangOriginalReplay.Limits)
    (threshold maximumPredicates maximumLiterals : Usize) : Except EprBundleTyped.Error String := do
  let output ← (buildGoal frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals).mapError .build
  let read ← (readBundle frame files maximumBytes).mapError .source
  let some source := EprBundleLabelledDocument.goalSource read.bundle read.items output.prepared.item
    | .error .missingGoal
  let formula ← (EprBundleLabelledDocument.goalFormula source.original).mapError .goalFormula
  let values := EprBundleLabelledDocument.labelledEntries read.bundle read.items
  let labels := GoalDocument.NamedDepth.goalLabels (GoalDocument.NamedDepth.atomNames values)
    (Expanded.rows (EprBundleDocument.expandedOutput output)).length
  (EprRowDocuments.goalDocumentOf maxDepth output read source formula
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
      Except.mapError, Bind.bind, Except.bind] using EprRowDocuments.goalDocumentOf_refines (mapError_success rendered)
  · cases success

def exportInputs (frame : Frame) (maxDepth : Nat) (files : List (Coverage.Key × List UInt8))
    (maximumBytes : Nat) (proof : String) (limits : FangOriginalReplay.Limits)
    (threshold maximumPredicates maximumLiterals : Usize) : Except EprBundleTyped.Error String := do
  let output ← (buildInputs frame files maximumBytes proof limits threshold maximumPredicates maximumLiterals).mapError .build
  let read ← (readBundle frame files maximumBytes).mapError .source
  let values := EprBundleLabelledDocument.labelledEntries read.bundle read.items
  let labels := GoalDocument.NamedDepth.goalLabels (GoalDocument.NamedDepth.atomNames values)
    (Expanded.rows (EprBundleDocument.Inputs.expandedOutput output)).length
  (EprRowDocuments.inputsDocumentOf maxDepth output read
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
    using EprRowDocuments.inputsDocumentOf_refines (mapError_success rendered)

#print axioms exportGoal_refines
#print axioms exportInputs_refines
end Fang.TptpCandidate.EprRowTyped