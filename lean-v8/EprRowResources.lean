/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Keep framing resource errors when checking printed source rows. -/
import EprBundleTyped

namespace Fang.TptpCandidate.EprRowResources
open FullFof Roles.Bundle
open Fang.QuantifiedEqualityTstp.Expanded.Bundle (bodyEq)
open FangQuantifiedEqualityReplay (bind_success mapError_success)

def checkedText (maxDepth : Nat) (expected : Roles.Bytes.Entry) (row : String) : Except String String :=
  match CitedDocument.SourceRows.frames maxDepth row with
  | .error error => match error.kind with
    | .resource => .error s!"resource-exhaustion: printed row framing at byte {error.offset}"
    | _ => .error "export-error: source row does not frame as one role declaration"
  | .ok statements => match statements with
    | [.formula actual] =>
      if actual.original.name == expected.original.name && bodyEq actual.original.body expected.original.body &&
          decide (actual.role = expected.role) then .ok row
      else .error "export-error: source row changes its name, body or role"
    | _ => .error "export-error: source row does not frame as one role declaration"

theorem checkedText_refines {maxDepth expected text row}
    (success : checkedText maxDepth expected text = .ok row) :
    CitedDocument.SourceRows.checkedText maxDepth expected text = .ok row := by
  cases framed : CitedDocument.SourceRows.frames maxDepth text with
  | error error =>
    cases kind : error.kind <;> simp [checkedText, framed, kind] at success
  | ok statements =>
    simp only [checkedText, CitedDocument.SourceRows.checkedText, framed] at success ⊢
    convert success using 1
    cases statements with
    | nil => rfl
    | cons first rest =>
      cases rest with
      | nil => cases first <;> rfl
      | cons => cases first <;> rfl

theorem checkedText_preserves {maxDepth expected text row}
    (success : CitedDocument.SourceRows.checkedText maxDepth expected text = .ok row) :
    checkedText maxDepth expected text = .ok row := by
  cases framed : CitedDocument.SourceRows.frames maxDepth text with
  | error error => simp [CitedDocument.SourceRows.checkedText, framed] at success
  | ok statements =>
    simp only [checkedText, CitedDocument.SourceRows.checkedText, framed] at success ⊢
    convert success using 1
    cases statements with
    | nil => rfl
    | cons first rest =>
      cases rest with
      | nil => cases first <;> rfl
      | cons => cases first <;> rfl

theorem checkedText_resource {maxDepth expected text error}
    (framed : CitedDocument.SourceRows.frames maxDepth text = .error error)
    (resource : error.kind = .resource) :
    checkedText maxDepth expected text =
      .error s!"resource-exhaustion: printed row framing at byte {error.offset}" := by
  simp only [checkedText, framed, resource]

def entryRow (maxDepth : Nat) (source : EprBundleLabels.Source) : Except String String :=
  if SourceRow.bodyOk source.original.original.body then
    checkedText maxDepth source.entry (EprBundleLabels.rowText source)
  else .error "export-error: unsupported source body"

theorem entryRow_refines {maxDepth source row} (success : entryRow maxDepth source = .ok row) :
    EprBundleLabels.entryRow maxDepth source = .ok row := by
  unfold entryRow at success
  split at success
  · rename_i supported
    simpa only [EprBundleLabels.entryRow, supported, ite_true] using checkedText_refines success
  · cases success

def labelledRow (maxDepth : Nat) (source : EprBundleLabels.Source) : Except String (String × String) := do
  let label ← SourceRow.label source.label
  let text ← entryRow maxDepth source
  pure (label, text)

theorem labelledRow_refines {maxDepth source row} (success : labelledRow maxDepth source = .ok row) :
    EprBundleLabels.labelledRow maxDepth source = .ok row := by
  obtain ⟨label, labelRun, success⟩ := bind_success success
  obtain ⟨text, textRun, success⟩ := bind_success success
  cases Except.ok.inj success
  simp only [EprBundleLabels.labelledRow, labelRun, entryRow_refines textRun, Bind.bind, Except.bind, pure, Except.pure]

theorem paired_mapM {α β : Type} {f : α → Except String β} {values : List α} {results : List β}
    (paired : GoalRows.Paired (fun value result => f value = .ok result) values results) :
    values.mapM f = .ok results := by
  induction paired with
  | nil => rfl
  | cons head tail ih => simp only [List.mapM_cons, head, ih, Bind.bind, Except.bind, pure, Except.pure]

theorem mapM_refines {α β : Type} {first second : α → Except String β}
    (refines : ∀ value result, first value = .ok result → second value = .ok result)
    {values : List α} {results : List β} (success : values.mapM first = .ok results) :
    values.mapM second = .ok results :=
  paired_mapM ((GoalRows.mapM_paired success).imp refines)

def sourceRows (maxDepth : Nat) (bundle : RoleBundle) (items : List Coverage.Item) : Except String (List (String × String)) :=
  if decide (bundle.map CitedDocument.SourceRows.pathOf).Nodup then
    (EprBundleLabels.sources bundle items).mapM (labelledRow maxDepth)
  else .error "export-error: two bundle files print the same path"

theorem sourceRows_refines {maxDepth bundle items rows}
    (success : sourceRows maxDepth bundle items = .ok rows) :
    EprBundleLabelledDocument.SourceRows.sourceRows maxDepth bundle items = .ok rows := by
  unfold sourceRows at success
  split at success
  · rename_i distinct
    have previous := mapM_refines (fun _ _ => labelledRow_refines) success
    simpa only [EprBundleLabelledDocument.SourceRows.sourceRows, EprBundleLabels.rows, distinct, ite_true] using previous
  · cases success

def negatedRow (maxDepth : Nat) (label : String) (goal : Name) (formula : Formula) : Except String String := do
  let _ ← SourceRow.label (.atom label)
  let _ ← SourceRow.label goal
  checkedText maxDepth (CitedDocument.SourceRows.negatedEntry label formula)
    (CitedDocument.SourceRows.negatedText label goal formula)

theorem negatedRow_refines {maxDepth label goal formula row}
    (success : negatedRow maxDepth label goal formula = .ok row) :
    CitedDocument.SourceRows.negatedRow maxDepth label goal formula = .ok row := by
  obtain ⟨labelText, labelRun, success⟩ := bind_success success
  obtain ⟨goalText, goalRun, checked⟩ := bind_success success
  simpa only [CitedDocument.SourceRows.negatedRow, labelRun, goalRun, Bind.bind, Except.bind] using checkedText_refines checked

#print axioms checkedText_refines
#print axioms checkedText_preserves
#print axioms checkedText_resource
#print axioms entryRow_refines
#print axioms labelledRow_refines
#print axioms paired_mapM
#print axioms mapM_refines
#print axioms sourceRows_refines
#print axioms negatedRow_refines
end Fang.TptpCandidate.EprRowResources
