import EprBundleLabelledSources
import EprBundleGoalSemantics
import EprBundleInputsDocument

namespace Fang.TptpCandidate.EprBundleLabelledDocument
open FullFof Roles.Bundle Roles.Bundle.V3 Roles.Bundle.V3.Depth
open Fang.QuantifiedEqualityTstp

def labelledEntries (bundle : RoleBundle) (items : List Coverage.Item) : List Roles.Bytes.Entry :=
  (EprBundleLabels.sources bundle items).map EprBundleLabels.Source.entry

def goalSource (bundle : RoleBundle) (items : List Coverage.Item) (item : Coverage.Item) :
    Option EprBundleLabels.Source :=
  (EprBundleLabels.sources bundle items).find? (fun source => source.item == item)

theorem sources_entries (bundle : RoleBundle) (items : List Coverage.Item) :
    (EprBundleLabels.sources bundle items).map EprBundleLabels.Source.original = entriesOf bundle items := by
  have origins := congrArg (List.map (fun value : Coverage.Item × (String × Roles.Bytes.Entry) => value.2.2))
    (EprBundleLabels.sources_origins bundle items)
  simp only [List.map_map, Function.comp_def, EprBundleLabels.Source.origin] at origins
  rw [origins, EprBundleLabels.originalSources, List.map_filterMap]
  rw [← CitedDocument.SourceRows.sourceItems_entries bundle items, List.map_filterMap]
  congr 1
  funext item
  cases CitedDocument.SourceRows.sourceItem bundle item <;> simp

theorem goalSource_spec {bundle items item source}
    (found : goalSource bundle items item = some source) :
    source ∈ EprBundleLabels.sources bundle items ∧ source.item = item ∧
      CitedDocument.SourceRows.sourceItem bundle item = some (source.file, source.original) := by
  have member := List.mem_of_find?_eq_some found
  have same : source.item = item := by simpa using List.find?_some found
  have originMember : source.origin ∈ EprBundleLabels.originalSources bundle items := by
    rw [← EprBundleLabels.sources_origins]
    exact List.mem_map_of_mem member
  obtain ⟨other, _, atSource⟩ := List.mem_filterMap.mp originMember
  cases originalAt : CitedDocument.SourceRows.sourceItem bundle other with
  | none => simp [originalAt] at atSource
  | some pair =>
    simp only [originalAt, Option.map_some, Option.some.injEq] at atSource
    have coordinates : other = item := (congrArg Prod.fst atSource).trans same
    have entry : pair = (source.file, source.original) := congrArg Prod.snd atSource
    exact ⟨member, same, coordinates ▸ entry ▸ originalAt⟩

theorem filtered_formulas (values : List EprBundleLabels.Source) (pick : Roles.Role → Bool) :
    ((Roles.Bytes.source (values.map EprBundleLabels.Source.entry)).filter (fun value => pick value.role)).map Roles.Declaration.original =
      ((Roles.Bytes.source (values.map EprBundleLabels.Source.original)).filter (fun value => pick value.role)).map Roles.Declaration.original := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
    by_cases selected : pick value.original.role = true
    · simpa [Roles.Bytes.source, EprBundleLabels.Source.entry, selected] using congrArg (List.cons value.original.original.body.formula) ih
    · simpa [Roles.Bytes.source, EprBundleLabels.Source.entry, selected] using ih

theorem premises_formulas (bundle : RoleBundle) (items : List Coverage.Item) :
    (Roles.premises (Roles.Bytes.source (labelledEntries bundle items))).map Roles.Declaration.original =
      (Roles.premises (Roles.Bytes.source (entriesOf bundle items))).map Roles.Declaration.original := by
  unfold Roles.premises labelledEntries
  have same := filtered_formulas (EprBundleLabels.sources bundle items)
    (fun role => decide (Roles.classify role = .ok .premise))
  rw [sources_entries] at same
  convert same using 1 <;> congr 2

theorem inputs_formulas (bundle : RoleBundle) (items : List Coverage.Item) :
    (Roles.positiveInputs (Roles.Bytes.source (labelledEntries bundle items))).map Roles.Declaration.original =
      (Roles.positiveInputs (Roles.Bytes.source (entriesOf bundle items))).map Roles.Declaration.original := by
  unfold Roles.positiveInputs labelledEntries
  have same := filtered_formulas (EprBundleLabels.sources bundle items)
    (fun role => decide (Roles.classify role = .ok .premise ∨ Roles.classify role = .ok .alreadyNegated))
  rw [sources_entries] at same
  convert same using 1 <;> congr 2

namespace SourceRows
def sourceRows (maxDepth : Nat) (bundle : RoleBundle) (items : List Coverage.Item) : Except String (List (String × String)) :=
  if decide (bundle.map CitedDocument.SourceRows.pathOf).Nodup then
    EprBundleLabels.rows maxDepth (EprBundleLabels.sources bundle items)
  else .error "export-error: two bundle files print the same path"

theorem sourceRows_spec {maxDepth bundle items rows}
    (success : sourceRows maxDepth bundle items = .ok rows) :
    (bundle.map CitedDocument.SourceRows.pathOf).Nodup ∧
      EprBundleLabels.RowsRead maxDepth (EprBundleLabels.sources bundle items) rows := by
  unfold sourceRows at success
  split at success
  · rename_i distinct
    exact ⟨of_decide_eq_true distinct, EprBundleLabels.rows_spec success⟩
  · cases success
end SourceRows

#print axioms sources_entries
#print axioms goalSource_spec
#print axioms filtered_formulas
#print axioms premises_formulas
#print axioms inputs_formulas
#print axioms SourceRows.sourceRows_spec
end Fang.TptpCandidate.EprBundleLabelledDocument
