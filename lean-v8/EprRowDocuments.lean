import EprRowResources

namespace Fang.TptpCandidate.EprRowDocuments
open FullFof Roles.Bundle Roles.Bundle.V3 Roles.Bundle.V3.Depth
open Fang.QuantifiedEqualityTstp
open EprBundleDocument (attachNames outputNames expandedOutput)
open EprBundleLabelledDocument (labelledEntries groupParents)
open FangQuantifiedEqualityReplay (bind_success)

def goalDocumentOf (maxDepth : Nat) (output : EprBundleDocument.Output) (read : BundleRead)
    (entry : EprBundleLabels.Source) (formula : Formula) (proposed : Body.Names)
    (negatedLabel groupLabel : String) (labels : List String) : Except String String := do
  let kept := read.items
  let values := labelledEntries read.bundle kept
  let names ← attachNames output.prepared.replay proposed
  if (GoalRows.goalNames (values.map (fun entry => entry.original.name)) negatedLabel groupLabel labels).Nodup then
    let sources ← EprRowResources.sourceRows maxDepth read.bundle kept
    let negated ← EprRowResources.negatedRow maxDepth negatedLabel entry.label formula
    let parents ← (groupParents values negatedLabel).mapM Expanded.parentText
    let group ← Expanded.sapRow names output.prepared.replay.problem groupLabel parents
    let rows ← Rows.render names groupLabel labels (Expanded.rows (expandedOutput output))
    Expanded.capText (String.join (sources.map (fun row => row.2 ++ "\n")) ++ negated ++ "\n" ++ group ++ String.join rows)
  else .error "export-error: document names are not distinct"

def inputsDocumentOf (maxDepth : Nat) (output : EprBundleDocument.Inputs.Output) (read : BundleRead)
    (proposed : Body.Names) (groupLabel : String) (labels : List String) : Except String String := do
  let kept := read.items
  let values := labelledEntries read.bundle kept
  let names ← attachNames output.prepared proposed
  if ((values.map (fun entry => entry.original.name)) ++ .atom groupLabel :: labels.map Name.atom).Nodup then
    let sources ← EprRowResources.sourceRows maxDepth read.bundle kept
    let parents ← (EprBundleLabelledDocument.Inputs.parentsOf values).mapM Expanded.parentText
    let group ← Expanded.sapRow names output.prepared.problem groupLabel parents
    let rows ← Rows.render names groupLabel labels (Expanded.rows (EprBundleDocument.Inputs.expandedOutput output))
    Expanded.capText (String.join (sources.map (fun row => row.2 ++ "\n")) ++ group ++ String.join rows)
  else .error "export-error: document names are not distinct"

theorem goalDocumentOf_refines {maxDepth output read entry formula proposed negatedLabel groupLabel labels text}
    (success : goalDocumentOf maxDepth output read entry formula proposed negatedLabel groupLabel labels = .ok text) :
    EprBundleLabelledDocument.goalDocumentOf maxDepth output read entry formula proposed negatedLabel groupLabel labels = .ok text := by
  unfold goalDocumentOf at success
  obtain ⟨names, named, success⟩ := bind_success success
  split at success
  · rename_i distinct
    obtain ⟨sources, sourcesRun, success⟩ := bind_success success
    obtain ⟨negated, negatedRun, rest⟩ := bind_success success
    have oldSources := EprRowResources.sourceRows_refines sourcesRun
    have oldNegated := EprRowResources.negatedRow_refines negatedRun
    simpa only [EprBundleLabelledDocument.goalDocumentOf, named, distinct, ite_true,
      oldSources, oldNegated, Bind.bind, Except.bind] using rest
  · cases success

theorem inputsDocumentOf_refines {maxDepth output read proposed groupLabel labels text}
    (success : inputsDocumentOf maxDepth output read proposed groupLabel labels = .ok text) :
    EprBundleLabelledDocument.Inputs.documentOf maxDepth output read proposed groupLabel labels = .ok text := by
  unfold inputsDocumentOf at success
  obtain ⟨names, named, success⟩ := bind_success success
  split at success
  · rename_i distinct
    obtain ⟨sources, sourcesRun, rest⟩ := bind_success success
    have oldSources := EprRowResources.sourceRows_refines sourcesRun
    simpa only [EprBundleLabelledDocument.Inputs.documentOf, named, distinct, ite_true,
      oldSources, Bind.bind, Except.bind] using rest
  · cases success

#print axioms goalDocumentOf_refines
#print axioms inputsDocumentOf_refines
end Fang.TptpCandidate.EprRowDocuments