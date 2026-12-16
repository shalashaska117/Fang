/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Complete TSTP documents for version-9 split certificates on the single-file axiom route (`fang-v8-tstp-named`)
   and the axiom bundle route (`fang-bundle-tstp`). The rows are those of the version-8 documents of each route
   (every declaration, then the group row), then the split rows of `SplitDocumentRows`. Every text whose version
   token is not 9 goes to the version-8 exporter (`exportSingleDocument_not_nine`, `exportBundleDocument_not_nine`).
   `singleDocument_checked` and `bundleDocument_checked` state what a printed document is made of.
   `SplitDocumentSpec`, `SplitDocumentGroup` and `SplitDocumentExtend` give the text, the group row, and the
   soundness of the derivation. -/
import NamedDocumentDepth
import BundleDocumentLimit
import NamedBundleDocument
import SplitCitedDocument
import SplitRoutes

namespace Fang.QuantifiedEqualityTstp.SplitRouteDocument
open Aeneas.Std
open Fang.TptpCandidate Fang.TptpCandidate.FullFof Fang.TptpCandidate.FullFof.Integration TstpText
open FangQuantifiedEqualityReplay (bind_success mapError_success)

/-- A prepared problem and a checked version-9 certificate over it. -/
structure Built where
  prepared : ReplayPrepared
  checked : SplitCitedDocument.Checked

/-- Names over the extended table: the checks of the version-8 documents, and distinct predicate spellings. -/
def attachNames (functions : List (String × Nat)) (prepared : ReplayPrepared) (count : Nat) (proposed : Body.Names) :
    Except String Body.Names := do
  let names ← NamedExport.check functions prepared.original.predicates
    ⟨prepared.problem, prepared.functionArities, prepared.predicateArities ++ List.replicate count 0⟩ proposed
  if (names.predicates.map Frontend.Symbol.name).Nodup then pure names
  else .error "export-error: predicate names are not distinct"

theorem attachNames_spec {functions prepared count proposed names}
    (success : attachNames functions prepared count proposed = .ok names) :
    NamedExport.Checked functions prepared.original.predicates
      ⟨prepared.problem, prepared.functionArities, prepared.predicateArities ++ List.replicate count 0⟩ names ∧
      (names.predicates.map Frontend.Symbol.name).Nodup := by
  unfold attachNames at success
  obtain ⟨checked, checkedRun, success⟩ := bind_success success
  split at success
  · rename_i distinct
    cases success
    exact ⟨NamedExport.check_spec checkedRun, distinct⟩
  · cases success

def exportNames (functions : List (String × Nat)) (prepared : ReplayPrepared) (count : Nat) : Body.Names :=
  NamedExport.exportNames functions prepared.original.predicates prepared.functionArities
    (prepared.predicateArities ++ List.replicate count 0)

/-- The group label, one label per definition and one per step, all after a stem no taken name starts with. -/
def labelsFor (taken : List String) (definitions steps : Nat) : String × List String × List String :=
  let stem := Expanded.freshPrefix taken "f" "n"
  let all := (List.range (definitions + steps)).map fun index => stem ++ toString (index + 1)
  (stem ++ "0", all.take definitions, all.drop definitions)

def atomNames (declarations : List Declaration) : List String :=
  declarations.filterMap fun declaration =>
    match declaration.name with
    | .atom value => some value
    | .integer _ => none

/-- The definition rows and the step rows of a checked certificate. -/
def splitRows (names : Body.Names) (groupLabel : String) (built : Built) (definitionLabels labels : List String) :
    Except String (List String × List String) := do
  let definitions ← SplitRows.renderDefinitions names definitionLabels built.checked.certificate.definitions
  let steps ← SplitRows.renderSteps names groupLabel built.prepared.predicateArities.length definitionLabels labels
    (built.checked.certificate.steps.zip built.checked.clauses)
  pure (definitions, steps)

/-- What the split rows of a printed document state. -/
def SplitRowsRead (names : Body.Names) (groupLabel : String) (built : Built) (definitionLabels labels : List String)
    (definitionRows steps : List String) : Prop :=
  Fang.Equality.Split.denseFrom built.prepared.predicateArities.length built.checked.certificate.definitions = true ∧
    Source.RelatedLists (fun pair row => SplitRows.DefinitionReads names row pair.1 pair.2)
      (definitionLabels.zip built.checked.certificate.definitions) definitionRows ∧
    Fang.Equality.Split.checkSteps built.prepared.problem built.checked.certificate.definitions []
      built.checked.certificate.steps = .ok built.checked.clauses ∧
    Source.RelatedLists (fun pair row => SplitRows.StepCorrespondence names groupLabel
        built.prepared.predicateArities.length definitionLabels labels pair.1 pair.2 row)
      (labels.zip (built.checked.certificate.steps.zip built.checked.clauses)) steps ∧
    built.checked.clauses[built.checked.certificate.final]? = some [] ∧
    Fang.Equality.Split.definitionsFresh built.prepared.problem built.checked.certificate.definitions = true

theorem splitRows_read {names groupLabel built definitionLabels labels definitionRows steps maximum proof}
    (checkedRun : SplitCitedDocument.buildSplit built.prepared.problem built.prepared.functionArities
      built.prepared.predicateArities maximum proof = .ok built.checked)
    (success : splitRows names groupLabel built definitionLabels labels = .ok (definitionRows, steps)) :
    SplitRowsRead names groupLabel built definitionLabels labels definitionRows steps := by
  unfold splitRows at success
  obtain ⟨definitions, definitionsRun, success⟩ := bind_success success
  obtain ⟨stepRows, stepsRun, success⟩ := bind_success success
  cases success
  obtain ⟨_, _, _, dense, checkedSteps, _, empty⟩ := SplitCitedDocument.buildSplit_spec checkedRun
  exact ⟨dense, (SplitRows.renderDefinitions_correspondence definitionsRun).2, checkedSteps,
    (SplitRows.renderSteps_correspondence stepsRun).2, empty, SplitCitedDocument.buildSplit_fresh checkedRun⟩

/-! The single-file axiom route. -/

def buildSingle (limit maxDepth : Nat) (bytes : List UInt8) (maximumBytes : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) :
    Except String Built := do
  let prepared ← (Named.prepareNamedD limit maxDepth bytes maximumBytes limits threshold maximumPredicates
    maximumLiterals).mapError (fun _ => "export-error: the certificate is not accepted for these bytes")
  let checked ← SplitCitedDocument.buildSplit prepared.problem prepared.functionArities prepared.predicateArities
    maximumPredicates.val proof
  pure ⟨prepared, checked⟩

def originals (built : Built) : List Declaration := built.prepared.original.rows.map NumericRow.original

def singleDocumentOf (built : Built) (file : String) (proposed : Body.Names) (groupLabel : String)
    (definitionLabels labels : List String) : Except String String := do
  let names ← attachNames built.prepared.original.functions built.prepared
    built.checked.certificate.definitions.length proposed
  if decide (Expanded.documentNames ((originals built).map Declaration.name) groupLabel
      (definitionLabels ++ labels)).Nodup then
    let sources ← SourceRow.sourceRows (originals built) file
    let parents ← ((originals built).map Declaration.name).mapM Expanded.parentText
    let group ← Expanded.sapRow names built.prepared.problem groupLabel parents
    let (definitions, steps) ← splitRows names groupLabel built definitionLabels labels
    Expanded.capText (String.join (sources.map fun row => row.2 ++ "\n") ++ group ++ String.join definitions ++
      String.join steps)
  else .error "export-error: document names are not distinct"

def singleDocument (limit maxDepth : Nat) (bytes : List UInt8) (maximumBytes : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) (file : String)
    (proposed : Body.Names) (groupLabel : String) (definitionLabels labels : List String) : Except String String := do
  let built ← buildSingle limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates maximumLiterals
  singleDocumentOf built file proposed groupLabel definitionLabels labels

/-- What a printed single-file split document is made of: the original bytes have no model, the source rows
    restate the decoded declarations, the names are checked over the extended table with distinct spellings,
    the split rows read as stated in `SplitRowsRead`, and the text is at most 16 MiB. -/
theorem singleDocument_checked {limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
    maximumLiterals file proposed groupLabel definitionLabels labels text}
    (success : singleDocument limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
      maximumLiterals file proposed groupLabel definitionLabels labels = .ok text) :
    ∃ (built : Built), ∃ names sources definitionRows steps,
      ¬ CnfBoolean.BytesSatisfiable bytes maximumBytes ∧
      decodeBytesUpToD limit maxDepth bytes maximumBytes = .ok (originals built) ∧
      SourceRow.RowsRead "axiom" file (originals built) sources ∧
      NamedExport.Checked built.prepared.original.functions built.prepared.original.predicates
        ⟨built.prepared.problem, built.prepared.functionArities,
          built.prepared.predicateArities ++ List.replicate built.checked.certificate.definitions.length 0⟩ names ∧
      (names.predicates.map Frontend.Symbol.name).Nodup ∧
      SplitRowsRead names groupLabel built definitionLabels labels definitionRows steps ∧
      text.utf8ByteSize ≤ Expanded.maximumDocumentBytes := by
  unfold singleDocument at success
  obtain ⟨built, builtRun, success⟩ := bind_success success
  unfold singleDocumentOf at success
  obtain ⟨names, named, success⟩ := bind_success success
  split at success
  · obtain ⟨sources, sourcesRun, success⟩ := bind_success success
    obtain ⟨parents, _, success⟩ := bind_success success
    obtain ⟨group, _, success⟩ := bind_success success
    obtain ⟨⟨definitionRows, steps⟩, rowsRun, success⟩ := bind_success success
    obtain ⟨same, capped⟩ := Expanded.capText_ok success
    subst same
    unfold buildSingle at builtRun
    obtain ⟨prepared, preparedRun, builtRun⟩ := bind_success builtRun
    obtain ⟨checked, checkedRun, builtRun⟩ := bind_success builtRun
    cases builtRun
    have preparedOk := mapError_success preparedRun
    obtain ⟨accepted, _⟩ := SplitCitedDocument.buildSplit_spec checkedRun
    obtain ⟨values, decoded, numericRun⟩ := Named.prepareNamedD_original preparedOk
    obtain ⟨checkedNames, distinct⟩ := attachNames_spec named
    refine ⟨⟨prepared, checked⟩, names, sources, definitionRows, steps,
      Named.prepareNamedD_original_unsat_of_refuted preparedOk (SplitCertificateInput.checkProblem_unsat accepted),
      ?_, SourceRow.sourceRows_spec sourcesRun, checkedNames, distinct, splitRows_read checkedRun rowsRun, capped⟩
    show decodeBytesUpToD limit maxDepth bytes maximumBytes = .ok (prepared.original.rows.map NumericRow.original)
    rw [NamedExport.readInput_originals numericRun]
    exact decoded
  · cases success

def exportSingleDocument (limit maxDepth : Nat) (bytes : List UInt8) (maximumBytes : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) (file : String) :
    Except String String :=
  if SplitCertificateInput.versionNine proof then do
    let built ← buildSingle limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
      maximumLiterals
    let count := built.checked.certificate.definitions.length
    let labels := labelsFor (atomNames (originals built)) count built.checked.certificate.steps.length
    singleDocument limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates maximumLiterals file
      (exportNames built.prepared.original.functions built.prepared count) labels.1 labels.2.1 labels.2.2
  else
    NamedExport.exportDocumentD limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
      maximumLiterals file

theorem exportSingleDocument_not_nine {limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
    maximumLiterals file} (other : SplitCertificateInput.versionNine proof = false) :
    exportSingleDocument limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates maximumLiterals
        file =
      NamedExport.exportDocumentD limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
        maximumLiterals file := by
  simp [exportSingleDocument, other]

theorem exportSingleDocument_nine {limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
    maximumLiterals file text} (nine : SplitCertificateInput.versionNine proof = true)
    (success : exportSingleDocument limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
      maximumLiterals file = .ok text) :
    ∃ proposed groupLabel definitionLabels labels,
      singleDocument limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates maximumLiterals file
        proposed groupLabel definitionLabels labels = .ok text := by
  simp only [exportSingleDocument, nine, ↓reduceIte] at success
  obtain ⟨built, _, success⟩ := bind_success success
  exact ⟨_, _, _, _, success⟩

/-! The axiom bundle route. -/

open Fang.TptpCandidate.FullFof.Coverage (Key Item Bundle expand declarationsOf)
open Fang.TptpCandidate.FullFof.Coverage.FramerLimit (Frame FrameSound)
open Fang.QuantifiedEqualityTstp.Expanded.Bundle (bundleSourceRows bundleSourceRows_spec RowsFrame sourceItem
  pathOf renameObjects)

def buildBundle (frame : Frame) (files : List (Key × List UInt8)) (maximumBytes : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (maximumPredicates maximumLiterals : Usize) : Except String Built := do
  let prepared ← (Coverage.BundleLimit.prepareBundle frame files maximumBytes limits maximumPredicates
    maximumLiterals).mapError (fun _ => "export-error: the certificate is not accepted for these files")
  let checked ← SplitCitedDocument.buildSplit prepared.problem prepared.functionArities prepared.predicateArities
    maximumPredicates.val proof
  pure ⟨prepared, checked⟩

/-- The stem that renames distinct objects, as in the version-8 bundle document. -/
def objectStem (built : Built) : String :=
  Expanded.freshPrefix (Naming.originalNames built.prepared.original.functions built.prepared.original.predicates)
    "fang_object" "_"

def bundleDocumentOf (frame : Frame) (files : List (Key × List UInt8)) (maximumBytes : Nat) (built : Built)
    (stem : String) (proposed : Body.Names) (groupLabel : String) (definitionLabels labels : List String) :
    Except String String :=
  match frame files maximumBytes with
  | .error _ => .error "export-error: the bundle does not frame"
  | .ok bundle =>
    match expand bundle Coverage.BundleV8.bundleFuel with
    | .error _ => .error "export-error: the bundle does not expand"
    | .ok items =>
      if decide (Expanded.documentNames ((declarationsOf bundle items).map Declaration.name) groupLabel
          (definitionLabels ++ labels)).Nodup then do
        let names ← attachNames (renameObjects stem built.prepared.original.functions) built.prepared
          built.checked.certificate.definitions.length proposed
        let sources ← bundleSourceRows bundle items
        let parents ← ((declarationsOf bundle items).map Declaration.name).mapM Expanded.parentText
        let group ← Expanded.sapRow names built.prepared.problem groupLabel parents
        let (definitions, steps) ← splitRows names groupLabel built definitionLabels labels
        Expanded.capText (String.join (sources.map fun row => row.2 ++ "\n") ++ group ++ String.join definitions ++
          String.join steps)
      else .error "export-error: document names are not distinct"

def bundleDocument (frame : Frame) (files : List (Key × List UInt8)) (maximumBytes : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (maximumPredicates maximumLiterals : Usize) (stem : String)
    (proposed : Body.Names) (groupLabel : String) (definitionLabels labels : List String) : Except String String := do
  let built ← buildBundle frame files maximumBytes proof limits maximumPredicates maximumLiterals
  bundleDocumentOf frame files maximumBytes built stem proposed groupLabel definitionLabels labels

/-- What a printed bundle split document is made of: the bundle is refuted under a sound frame, the source rows
    are framed from the files, the names are checked over the extended table with distinct spellings, the split
    rows read as stated in `SplitRowsRead`, and the text is at most 16 MiB. -/
theorem bundleDocument_checked {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes proof limits maximumPredicates maximumLiterals stem proposed groupLabel definitionLabels
      labels text}
    (success : bundleDocument frame files maximumBytes proof limits maximumPredicates maximumLiterals stem proposed
      groupLabel definitionLabels labels = .ok text) :
    ∃ (built : Built), ∃ bundle items names sources definitionRows steps,
      Coverage.BundleLimit.BundleRefuted frame files maximumBytes Coverage.BundleV8.bundleFuel ∧
      frame files maximumBytes = .ok bundle ∧ expand bundle Coverage.BundleV8.bundleFuel = .ok items ∧
      (bundle.map pathOf).Nodup ∧ RowsFrame (items.filterMap (sourceItem bundle)) sources ∧
      NamedExport.Checked (renameObjects stem built.prepared.original.functions) built.prepared.original.predicates
        ⟨built.prepared.problem, built.prepared.functionArities,
          built.prepared.predicateArities ++ List.replicate built.checked.certificate.definitions.length 0⟩ names ∧
      (names.predicates.map Frontend.Symbol.name).Nodup ∧
      SplitRowsRead names groupLabel built definitionLabels labels definitionRows steps ∧
      text.utf8ByteSize ≤ Expanded.maximumDocumentBytes := by
  unfold bundleDocument at success
  obtain ⟨built, builtRun, success⟩ := bind_success success
  unfold bundleDocumentOf at success
  split at success
  · cases success
  · rename_i bundle framed
    split at success
    · cases success
    · rename_i items expanded
      split at success
      · obtain ⟨names, named, success⟩ := bind_success success
        obtain ⟨sources, sourcesRun, success⟩ := bind_success success
        obtain ⟨parents, _, success⟩ := bind_success success
        obtain ⟨group, _, success⟩ := bind_success success
        obtain ⟨⟨definitionRows, steps⟩, rowsRun, success⟩ := bind_success success
        obtain ⟨same, capped⟩ := Expanded.capText_ok success
        subst same
        unfold buildBundle at builtRun
        obtain ⟨prepared, preparedRun, builtRun⟩ := bind_success builtRun
        obtain ⟨checked, checkedRun, builtRun⟩ := bind_success builtRun
        cases builtRun
        obtain ⟨accepted, _⟩ := SplitCitedDocument.buildSplit_spec checkedRun
        have acceptsRun : Coverage.BundleLimit.acceptsBundleSplit frame files maximumBytes proof limits
            maximumPredicates maximumLiterals = .ok () := by
          simp [Coverage.BundleLimit.acceptsBundleSplit, mapError_success preparedRun, accepted, Except.mapError,
            Bind.bind, Except.bind]
        obtain ⟨distinctPaths, framesRead⟩ := bundleSourceRows_spec sourcesRun
        obtain ⟨checkedNames, distinct⟩ := attachNames_spec named
        exact ⟨⟨prepared, checked⟩, bundle, items, names, sources, definitionRows, steps,
          Coverage.BundleLimit.acceptsBundleSplit_refuted frameSound acceptsRun, framed, expanded, distinctPaths,
          framesRead, checkedNames, distinct, splitRows_read checkedRun rowsRun, capped⟩
      · cases success

def exportBundleDocument (frame : Frame) (files : List (Key × List UInt8)) (maximumBytes : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (maximumPredicates maximumLiterals : Usize) : Except String String :=
  if SplitCertificateInput.versionNine proof then do
    let built ← buildBundle frame files maximumBytes proof limits maximumPredicates maximumLiterals
    let stem := objectStem built
    let count := built.checked.certificate.definitions.length
    let taken := atomNames (built.prepared.original.rows.map NumericRow.original)
    let labels := labelsFor taken count built.checked.certificate.steps.length
    bundleDocument frame files maximumBytes proof limits maximumPredicates maximumLiterals stem
      (exportNames (renameObjects stem built.prepared.original.functions) built.prepared count) labels.1 labels.2.1
      labels.2.2
  else
    Expanded.BundleLimit.exportBundleDocument frame files maximumBytes proof limits maximumPredicates maximumLiterals

theorem exportBundleDocument_not_nine {frame files maximumBytes proof limits maximumPredicates maximumLiterals}
    (other : SplitCertificateInput.versionNine proof = false) :
    exportBundleDocument frame files maximumBytes proof limits maximumPredicates maximumLiterals =
      Expanded.BundleLimit.exportBundleDocument frame files maximumBytes proof limits maximumPredicates
        maximumLiterals := by
  simp [exportBundleDocument, other]

theorem exportBundleDocument_nine {frame files maximumBytes proof limits maximumPredicates maximumLiterals text}
    (nine : SplitCertificateInput.versionNine proof = true)
    (success : exportBundleDocument frame files maximumBytes proof limits maximumPredicates maximumLiterals =
      .ok text) :
    ∃ stem proposed groupLabel definitionLabels labels,
      bundleDocument frame files maximumBytes proof limits maximumPredicates maximumLiterals stem proposed groupLabel
        definitionLabels labels = .ok text := by
  simp only [exportBundleDocument, nine, ↓reduceIte] at success
  obtain ⟨built, _, success⟩ := bind_success success
  exact ⟨_, _, _, _, _, success⟩

end Fang.QuantifiedEqualityTstp.SplitRouteDocument
