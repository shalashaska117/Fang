/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Unique document labels with original file/name citations. -/
import CitedSourceRows

namespace Fang.TptpCandidate.EprBundleLabels
open FullFof Roles.Bundle
open Fang.QuantifiedEqualityTstp
open Fang.QuantifiedEqualityTstp.Expanded.Bundle (objectPiece bundleBodyPieces)
open FangQuantifiedEqualityReplay (bind_success)

structure Source where
  item : Coverage.Item
  file : String
  original : Roles.Bytes.Entry
  label : Name

def Source.entry (source : Source) : Roles.Bytes.Entry :=
  { source.original with original := { source.original.original with «name» := source.label } }

def Source.origin (source : Source) : Coverage.Item × (String × Roles.Bytes.Entry) :=
  (source.item, source.file, source.original)

def assign : Nat → List (Coverage.Item × (String × Roles.Bytes.Entry)) → List Source
  | _, [] => []
  | index, (item, file, entry) :: rest =>
    ⟨item, file, entry, .atom ("fs" ++ toString index)⟩ :: assign (index + 1) rest

theorem assign_origins (index : Nat) (values : List (Coverage.Item × (String × Roles.Bytes.Entry))) :
    (assign index values).map Source.origin = values := by
  induction values generalizing index with
  | nil => rfl
  | cons value rest ih =>
    obtain ⟨item, file, entry⟩ := value
    simp only [assign, List.map_cons, Source.origin, ih]

def originalSources (bundle : RoleBundle) (items : List Coverage.Item) :
    List (Coverage.Item × (String × Roles.Bytes.Entry)) :=
  items.filterMap fun item => (CitedDocument.SourceRows.sourceItem bundle item).map fun entry => (item, entry)

def sources (bundle : RoleBundle) (items : List Coverage.Item) : List Source :=
  assign 0 (originalSources bundle items)

theorem sources_origins (bundle : RoleBundle) (items : List Coverage.Item) :
    (sources bundle items).map Source.origin = originalSources bundle items :=
  assign_origins 0 _

theorem entry_body_role (source : Source) :
    source.entry.original.body = source.original.original.body ∧ source.entry.role = source.original.role :=
  ⟨rfl, rfl⟩

def pieces (source : Source) : List SourceRow.Piece :=
  SourceRow.wordPiece (Grammar.BodyKind source.original.original.body) :: SourceRow.punct '(' ::
    SourceRow.namePiece source.label :: SourceRow.punct ',' ::
    SourceRow.wordPiece (GoalRows.roleWord source.original.role) :: SourceRow.punct ',' ::
    bundleBodyPieces source.original.original.body ++
      SourceRow.trailerPieces source.file source.original.original.name

def rowText (source : Source) : String := SourceRow.text ((pieces source).map objectPiece)

def entryRow (maxDepth : Nat) (source : Source) : Except String String :=
  if SourceRow.bodyOk source.original.original.body then
    CitedDocument.SourceRows.checkedText maxDepth source.entry (rowText source)
  else .error "export-error: unsupported source body"

theorem entryRow_spec {maxDepth source row} (success : entryRow maxDepth source = .ok row) :
    row = rowText source ∧ CitedDocument.SourceRows.Reads maxDepth row source.entry := by
  unfold entryRow at success
  split at success
  · exact CitedDocument.SourceRows.checkedText_spec success
  · cases success

/-- The row label changes; the formula and role still belong to the original source. -/
theorem entryRow_original {maxDepth source row} (success : entryRow maxDepth source = .ok row) :
    ∃ actual, CitedDocument.SourceRows.frames maxDepth row = .ok [.formula actual] ∧
      actual.original.name = source.label ∧ actual.original.body = source.original.original.body ∧
      actual.role = source.original.role := by
  obtain ⟨actual, framed, sameName, sameBody, sameRole⟩ := (entryRow_spec success).2
  exact ⟨actual, framed, sameName, sameBody, sameRole⟩

/-- The citation is built from the original file and name, never from the new row label. -/
theorem citation_pieces (source : Source) :
    pieces source =
      SourceRow.wordPiece (Grammar.BodyKind source.original.original.body) :: SourceRow.punct '(' ::
        SourceRow.namePiece source.label :: SourceRow.punct ',' ::
        SourceRow.wordPiece (GoalRows.roleWord source.original.role) :: SourceRow.punct ',' ::
        bundleBodyPieces source.original.original.body ++
          SourceRow.trailerPieces source.file source.original.original.name := rfl

def labelledRow (maxDepth : Nat) (source : Source) : Except String (String × String) := do
  let label ← SourceRow.label source.label
  let text ← entryRow maxDepth source
  pure (label, text)

def rows (maxDepth : Nat) (values : List Source) : Except String (List (String × String)) :=
  values.mapM (labelledRow maxDepth)

def RowsRead (maxDepth : Nat) (values : List Source) (texts : List (String × String)) : Prop :=
  GoalRows.Paired (fun source text =>
    SourceRow.label source.label = .ok text.1 ∧ text.2 = rowText source ∧
      CitedDocument.SourceRows.Reads maxDepth text.2 source.entry) values texts

theorem rows_spec {maxDepth values texts} (success : rows maxDepth values = .ok texts) :
    RowsRead maxDepth values texts := by
  apply (GoalRows.mapM_paired success).imp
  intro source text run
  obtain ⟨label, labelRun, run⟩ := bind_success run
  obtain ⟨row, rowRun, run⟩ := bind_success run
  cases Except.ok.inj run
  exact ⟨labelRun, entryRow_spec rowRun⟩

#print axioms assign_origins
#print axioms sources_origins
#print axioms entry_body_role
#print axioms entryRow_spec
#print axioms entryRow_original
#print axioms citation_pieces
#print axioms rows_spec

end Fang.TptpCandidate.EprBundleLabels
