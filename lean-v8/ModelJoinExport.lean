/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   What a document printed by an accepted entry of `ModelExportAccepted.lean` is, given that the V3 check of
   `ModelJoinEntries.lean`, the one `fang-model-check` runs, accepted the same certificate and input bytes: the
   conclusions of `ModelExportAcceptedPaths.lean` with the V3 acceptance as hypothesis. The V3 exports below are the V2
   exports of `ModelExportCompact.lean` with the V3 check in front; under acceptance they are the accepted exports
   (`export...V3_of_accepted`). No executable uses them; they carry the theorems. -/
import ModelJoinEntries
import ModelExportAcceptedPaths

namespace Fang.TptpCandidate.FullFof.Model.Fast

open Fang.TptpCandidate.FullFof
open Fang.TptpCandidate.FullFof.Model

/-! The V3 exports. -/

def exportSingleV3 (limits : Limits) (work : Nat) (layout : Layout) (declarationLimit : Nat) (bytes : List UInt8)
    (maximumBytes : Nat) (certificate : String) : Except ExportFailure String :=
  match acceptsSingleV3 limits work declarationLimit bytes maximumBytes certificate with
  | .error problem => .error (.check problem)
  | .ok () =>
    match Integration.decodeBytesLimited declarationLimit bytes maximumBytes with
    | .error _ => .error (.document "export-error: input")
    | .ok values =>
      match readModelC limits certificate (source values) with
      | .error _ => .error (.document "export-error: certificate")
      | .ok model => (documentC limits layout model (source values) [] none).mapError .document

def exportBundleV3 (limits : Limits) (work : Nat) (layout : Layout) (files : List (Coverage.Key × List UInt8))
    (maximumBytes : Nat) (certificate : String) : Except ExportFailure String :=
  match acceptsBundleV3 limits work Coverage.BundleLimit.limited files maximumBytes certificate with
  | .error problem => .error (.check problem)
  | .ok () =>
    match Coverage.BundleLimit.limited files maximumBytes with
    | .error _ => .error (.document "export-error: input")
    | .ok bundle =>
      match Coverage.expand bundle Coverage.BundleV8.bundleFuel with
      | .error _ => .error (.document "export-error: input")
      | .ok items =>
        match readModelC limits certificate (source (Coverage.declarationsOf bundle items)) with
        | .error _ => .error (.document "export-error: certificate")
        | .ok model => (documentC limits layout model (source (Coverage.declarationsOf bundle items))
            (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)) none).mapError .document

def exportInputsV3 (limits : Limits) (work : Nat) (layout : Layout) (files : List (Coverage.Key × List UInt8))
    (maximumBytes : Nat) (certificate : String) : Except ExportFailure String :=
  match acceptsInputsV3 limits work Roles.Bundle.V3.limited files maximumBytes certificate with
  | .error problem => .error (.check problem)
  | .ok () =>
    match readRoles Roles.Bundle.V3.limited files maximumBytes with
    | .error _ => .error (.document "export-error: input")
    | .ok read =>
      match readModelC limits certificate (roleStatements read.1 read.2) with
      | .error _ => .error (.document "export-error: certificate")
      | .ok model => (documentC limits layout model (roleStatements read.1 read.2)
          (Roles.Bundle.V2.objectsOf read.1 read.2) none).mapError .document

def exportGoalV3 (limits : Limits) (work : Nat) (layout : Layout) (files : List (Coverage.Key × List UInt8))
    (maximumBytes index : Nat) (certificate : String) : Except ExportFailure String :=
  match acceptsGoalV3 limits work Roles.Bundle.V3.limited files maximumBytes index certificate with
  | .error problem => .error (.check problem)
  | .ok _ =>
    match readRoles Roles.Bundle.V3.limited files maximumBytes with
    | .error _ => .error (.document "export-error: input")
    | .ok read =>
      match (Roles.Bundle.goalItems read.1 read.2)[index]? with
      | none => .error (.document "export-error: input")
      | some pair =>
        match goalComment pair.2.original.name with
        | .error problem => .error (.document problem)
        | .ok comment =>
          match readModelC limits certificate (roleStatements read.1 read.2) with
          | .error _ => .error (.document "export-error: certificate")
          | .ok model => (documentC limits layout model (roleStatements read.1 read.2)
              (Roles.Bundle.V2.objectsOf read.1 read.2) (some comment)).mapError .document

/-! Under acceptance, the V3 exports are the accepted ones. -/

theorem exportSingleV3_of_accepted {limits : Limits} {work : Nat} {layout : Layout} {declarationLimit : Nat}
    {bytes : List UInt8} {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsSingleV3 limits work declarationLimit bytes maximumBytes certificate = .ok ()) :
    exportSingleV3 limits work layout declarationLimit bytes maximumBytes certificate =
      exportSingleAccepted limits layout declarationLimit bytes maximumBytes certificate := by
  unfold exportSingleV3 exportSingleAccepted
  rw [accepted]
  rfl

theorem exportBundleV3_of_accepted {limits : Limits} {work : Nat} {layout : Layout}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsBundleV3 limits work Coverage.BundleLimit.limited files maximumBytes certificate = .ok ()) :
    exportBundleV3 limits work layout files maximumBytes certificate =
      exportBundleAccepted limits layout files maximumBytes certificate := by
  have shaped : ∀ bundle items, Coverage.BundleLimit.limited files maximumBytes = .ok bundle →
      Coverage.expand bundle Coverage.BundleV8.bundleFuel = .ok items →
      Coverage.FramerV2.wellShaped bundle Coverage.BundleV8.bundleFuel = true := by
    intro bundle items framed expanded
    unfold acceptsBundleV3 at accepted
    simp only [framed, expanded] at accepted
    split at accepted
    · assumption
    · cases accepted
  unfold exportBundleV3 exportBundleAccepted
  rw [accepted]
  dsimp only
  cases framed : Coverage.BundleLimit.limited files maximumBytes with
  | error _ => rfl
  | ok bundle =>
    dsimp only
    cases expanded : Coverage.expand bundle Coverage.BundleV8.bundleFuel with
    | error _ => rfl
    | ok items =>
      dsimp only
      simp only [shaped bundle items framed expanded, ↓reduceIte]
      rfl

theorem exportInputsV3_of_accepted {limits : Limits} {work : Nat} {layout : Layout}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsInputsV3 limits work Roles.Bundle.V3.limited files maximumBytes certificate = .ok ()) :
    exportInputsV3 limits work layout files maximumBytes certificate =
      exportInputsAccepted limits layout files maximumBytes certificate := by
  unfold exportInputsV3 exportInputsAccepted
  rw [accepted]
  rfl

theorem exportGoalV3_of_accepted {limits : Limits} {work : Nat} {layout : Layout}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String}
    {item : Coverage.Item}
    (accepted : acceptsGoalV3 limits work Roles.Bundle.V3.limited files maximumBytes index certificate = .ok item) :
    exportGoalV3 limits work layout files maximumBytes index certificate =
      exportGoalAccepted limits layout files maximumBytes index certificate := by
  unfold exportGoalV3 exportGoalAccepted
  rw [accepted]
  rfl

/-! The four paths. -/

theorem exportSingleV3_fixes {limits : Limits} {work : Nat} {layout : Layout} {declarationLimit : Nat}
    {bytes : List UInt8} {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportSingleV3 limits work layout declarationLimit bytes maximumBytes certificate = .ok text) :
    CnfBoolean.BytesSatisfiable bytes maximumBytes ∧
      ∃ values model, Integration.decodeBytesLimited declarationLimit bytes maximumBytes = .ok values ∧
        readModelC limits certificate (source values) = .ok model ∧
        (∀ formula ∈ source values, ∀ valuation, formula.Holds (expandModel model).interpretation valuation) ∧
        Fixes (expandModel model) (source values) [] none text := by
  unfold exportSingleV3 at exported
  split at exported
  · cases exported
  · rename_i accepted
    split at exported
    · cases exported
    · rename_i values decoded
      split at exported
      · cases exported
      · rename_i model read
        refine ⟨acceptsSingleV3_satisfiable accepted, values, model, decoded, read, ?_,
          documentC_fixes (mapError_ok exported)⟩
        rw [expandModel_interpretation]
        exact acceptsSingleV3_holds accepted decoded (readModelJ_of_C read)

theorem exportBundleV3_fixes {limits : Limits} {work : Nat} {layout : Layout} {files : List
    (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportBundleV3 limits work layout files maximumBytes certificate = .ok text) :
    Coverage.FramerLimit.ByteBundleSatisfiable Coverage.BundleLimit.limitedSpecification files maximumBytes
        Coverage.BundleV8.bundleFuel ∧
      ∃ bundle items model, Coverage.BundleLimit.limitedSpecification files maximumBytes = .ok bundle ∧
        Coverage.expand bundle Coverage.BundleV8.bundleFuel = .ok items ∧
        readModelC limits certificate (source (Coverage.declarationsOf bundle items)) = .ok model ∧
        (∀ formula ∈ source (Coverage.declarationsOf bundle items), ∀ valuation,
          formula.Holds (expandModel model).interpretation valuation) ∧
        Fixes (expandModel model) (source (Coverage.declarationsOf bundle items))
          (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)) none text := by
  unfold exportBundleV3 at exported
  split at exported
  · cases exported
  · rename_i accepted
    split at exported
    · cases exported
    · rename_i bundle framed
      split at exported
      · cases exported
      · rename_i items expanded
        split at exported
        · cases exported
        · rename_i model read
          have specification := framed
          rw [Coverage.BundleLimit.limited_eq] at specification
          refine ⟨acceptsBundleV3_satisfiable accepted, bundle, items, model, specification, expanded, read, ?_,
            documentC_fixes (mapError_ok exported)⟩
          rw [expandModel_interpretation]
          exact (acceptsBundleV3_holds accepted framed expanded (readModelJ_of_C read)).1

theorem exportInputsV3_fixes {limits : Limits} {work : Nat} {layout : Layout} {files : List
    (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportInputsV3 limits work layout files maximumBytes certificate = .ok text) :
    Roles.Bundle.V3.ByteInputsSatisfiable Roles.Bundle.V3.limitedSpecification files maximumBytes
        Roles.Bundle.bundleFuel ∧
      ∃ read model, readRoles Roles.Bundle.V3.limitedSpecification files maximumBytes = .ok read ∧
        readModelC limits certificate (roleStatements read.1 read.2) = .ok model ∧
        (∀ formula ∈ (Roles.positiveInputs (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
          Roles.Declaration.original, ∀ valuation, formula.Holds (expandModel model).interpretation valuation) ∧
        Fixes (expandModel model) (roleStatements read.1 read.2) (Roles.Bundle.V2.objectsOf read.1 read.2) none
          text := by
  unfold exportInputsV3 at exported
  split at exported
  · cases exported
  · rename_i accepted
    split at exported
    · cases exported
    · rename_i read readRun
      split at exported
      · cases exported
      · rename_i model modelRun
        have specification := readRun
        rw [Roles.Bundle.V3.limited_eq] at specification
        refine ⟨acceptsInputsV3_satisfiable accepted, read, model, specification, modelRun, ?_,
          documentC_fixes (mapError_ok exported)⟩
        rw [expandModel_interpretation]
        exact (acceptsInputsV3_holds accepted readRun (readModelJ_of_C modelRun)).1

theorem exportGoalV3_fixes {limits : Limits} {work : Nat} {layout : Layout} {files : List
    (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String} {text : String}
    (exported : exportGoalV3 limits work layout files maximumBytes index certificate = .ok text) :
    Roles.Bundle.V3.ByteCounterSatisfiable Roles.Bundle.V3.limitedSpecification files maximumBytes
        Roles.Bundle.bundleFuel ∧
      ∃ read pair model comment, readRoles Roles.Bundle.V3.limitedSpecification files maximumBytes = .ok read ∧
        (Roles.Bundle.goalItems read.1 read.2)[index]? = some pair ∧
        goalComment pair.2.original.name = .ok comment ∧
        readModelC limits certificate (roleStatements read.1 read.2) = .ok model ∧
        (∀ formula ∈ (Roles.premises (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
          Roles.Declaration.original, ∀ valuation, formula.Holds (expandModel model).interpretation valuation) ∧
        (¬ ∀ valuation, pair.2.original.body.formula.Holds (expandModel model).interpretation valuation) ∧
        Fixes (expandModel model) (roleStatements read.1 read.2) (Roles.Bundle.V2.objectsOf read.1 read.2)
          (some comment) text := by
  unfold exportGoalV3 at exported
  split at exported
  · cases exported
  · rename_i item accepted
    split at exported
    · cases exported
    · rename_i read readRun
      split at exported
      · cases exported
      · rename_i pair selected
        split at exported
        · cases exported
        · rename_i comment commented
          split at exported
          · cases exported
          · rename_i model modelRun
            have specification := readRun
            rw [Roles.Bundle.V3.limited_eq] at specification
            obtain ⟨_, premises, _, refuted⟩ := acceptsGoalV3_holds accepted readRun selected (readModelJ_of_C modelRun)
            refine ⟨acceptsGoalV3_counterSatisfiable accepted, read, pair, model, comment, specification,
              selected, commented, modelRun, ?_, ?_, documentC_fixes (mapError_ok exported)⟩
            · rw [expandModel_interpretation]
              exact premises
            · rw [expandModel_interpretation]
              exact refuted

/-! What each printed text guarantees by itself. -/

/-- Single file: every interpretation that satisfies the printed rows with the element names apart satisfies every
    input statement whose function symbols name no distinct object. -/
theorem exportSingleV3_models {limits : Limits} {work : Nat} {layout : Layout} {declarationLimit : Nat}
    {bytes : List UInt8} {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportSingleV3 limits work layout declarationLimit bytes maximumBytes certificate = .ok text) :
    ∃ values, Integration.decodeBytesLimited declarationLimit bytes maximumBytes = .ok values ∧
      ∃ names rows, documentText false none rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names → ∀ formula ∈ source values,
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation := by
  obtain ⟨_, values, model, decoded, _, holds, fixes⟩ := exportSingleV3_fixes exported
  obtain ⟨names, rows, printed, witness, transported⟩ := fixes.holds_iff
  exact ⟨values, decoded, names, rows, printed, witness, fun D J rowsHold apart formula member plain =>
    (transported D J rowsHold apart formula member plain).mp (holds formula member)⟩

/-- Bundle: the same for every statement of the expanded bundle. -/
theorem exportBundleV3_models {limits : Limits} {work : Nat} {layout : Layout} {files : List
    (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportBundleV3 limits work layout files maximumBytes certificate = .ok text) :
    ∃ bundle items, Coverage.BundleLimit.limitedSpecification files maximumBytes = .ok bundle ∧
      Coverage.expand bundle Coverage.BundleV8.bundleFuel = .ok items ∧
      ∃ names rows, documentText false none rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names → ∀ formula ∈ source (Coverage.declarationsOf bundle items),
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation := by
  obtain ⟨_, bundle, items, model, framed, expanded, _, holds, fixes⟩ := exportBundleV3_fixes exported
  obtain ⟨names, rows, printed, witness, transported⟩ := fixes.holds_iff
  exact ⟨bundle, items, framed, expanded, names, rows, printed, witness, fun D J rowsHold apart formula member plain =>
    (transported D J rowsHold apart formula member plain).mp (holds formula member)⟩

/-- Inputs: the same for every positive input (axioms, hypotheses and the other non-conjecture roles). -/
theorem exportInputsV3_models {limits : Limits} {work : Nat} {layout : Layout} {files : List
    (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportInputsV3 limits work layout files maximumBytes certificate = .ok text) :
    ∃ read, readRoles Roles.Bundle.V3.limitedSpecification files maximumBytes = .ok read ∧
      ∃ names rows, documentText false none rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names →
          ∀ formula ∈ (Roles.positiveInputs (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
            Roles.Declaration.original,
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation := by
  obtain ⟨_, read, model, readRun, _, holds, fixes⟩ := exportInputsV3_fixes exported
  obtain ⟨names, rows, printed, witness, transported⟩ := fixes.holds_iff
  exact ⟨read, readRun, names, rows, printed, witness, fun D J rowsHold apart formula member plain =>
    (transported D J rowsHold apart formula (positiveInputs_statement member) plain).mp (holds formula member)⟩

/-- Goal: every interpretation that satisfies the printed rows with the element names apart satisfies every premise
    whose function symbols name no distinct object, and falsifies the selected conjecture when its function symbols
    name no distinct object. -/
theorem exportGoalV3_models {limits : Limits} {work : Nat} {layout : Layout} {files : List
    (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String} {text : String}
    (exported : exportGoalV3 limits work layout files maximumBytes index certificate = .ok text) :
    ∃ read pair comment, readRoles Roles.Bundle.V3.limitedSpecification files maximumBytes = .ok read ∧
      (Roles.Bundle.goalItems read.1 read.2)[index]? = some pair ∧
      goalComment pair.2.original.name = .ok comment ∧
      ∃ names rows, documentText false (some comment) rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names →
          (∀ formula ∈ (Roles.premises (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
            Roles.Declaration.original,
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation) ∧
          ((∀ symbol ∈ pair.2.original.body.formula.functions, isObjectName symbol.1 = false) →
            ¬ ∀ valuation, pair.2.original.body.formula.Holds J valuation) := by
  obtain ⟨_, read, pair, model, comment, readRun, selected, commented, _, premises, refuted, fixes⟩ :=
    exportGoalV3_fixes exported
  obtain ⟨names, rows, printed, witness, transported⟩ := fixes.holds_iff
  refine ⟨read, pair, comment, readRun, selected, commented, names, rows, printed,
    witness, fun D J rowsHold apart => ⟨fun formula member plain => ?_, fun plain falsified => ?_⟩⟩
  · exact (transported D J rowsHold apart formula (premises_statement member) plain).mp (premises formula member)
  · exact refuted ((transported D J rowsHold apart _ (goal_statement selected) plain).mpr falsified)

/-! Accepted documents. -/

theorem exportSingleAcceptedV3_fixes {limits : Limits} {work : Nat} {layout : Layout} {declarationLimit : Nat}
    {bytes : List UInt8} {maximumBytes : Nat} {certificate : String} {text : String}
    (accepted : acceptsSingleV3 limits work declarationLimit bytes maximumBytes certificate = .ok ())
    (exported : exportSingleAccepted limits layout declarationLimit bytes maximumBytes certificate = .ok text) :
    CnfBoolean.BytesSatisfiable bytes maximumBytes ∧
      ∃ values model, Integration.decodeBytesLimited declarationLimit bytes maximumBytes = .ok values ∧
        readModelC limits certificate (source values) = .ok model ∧
        (∀ formula ∈ source values, ∀ valuation, formula.Holds (expandModel model).interpretation valuation) ∧
        Fixes (expandModel model) (source values) [] none text :=
  exportSingleV3_fixes ((exportSingleV3_of_accepted (layout := layout) accepted).trans exported)

theorem exportBundleAcceptedV3_fixes {limits : Limits} {work : Nat} {layout : Layout}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
    (accepted : acceptsBundleV3 limits work Coverage.BundleLimit.limited files maximumBytes certificate = .ok ())
    (exported : exportBundleAccepted limits layout files maximumBytes certificate = .ok text) :
    Coverage.FramerLimit.ByteBundleSatisfiable Coverage.BundleLimit.limitedSpecification files maximumBytes
        Coverage.BundleV8.bundleFuel ∧
      ∃ bundle items model, Coverage.BundleLimit.limitedSpecification files maximumBytes = .ok bundle ∧
        Coverage.expand bundle Coverage.BundleV8.bundleFuel = .ok items ∧
        readModelC limits certificate (source (Coverage.declarationsOf bundle items)) = .ok model ∧
        (∀ formula ∈ source (Coverage.declarationsOf bundle items), ∀ valuation,
          formula.Holds (expandModel model).interpretation valuation) ∧
        Fixes (expandModel model) (source (Coverage.declarationsOf bundle items))
          (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)) none text :=
  exportBundleV3_fixes ((exportBundleV3_of_accepted (layout := layout) accepted).trans exported)

theorem exportInputsAcceptedV3_fixes {limits : Limits} {work : Nat} {layout : Layout}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
    (accepted : acceptsInputsV3 limits work Roles.Bundle.V3.limited files maximumBytes certificate = .ok ())
    (exported : exportInputsAccepted limits layout files maximumBytes certificate = .ok text) :
    Roles.Bundle.V3.ByteInputsSatisfiable Roles.Bundle.V3.limitedSpecification files maximumBytes
        Roles.Bundle.bundleFuel ∧
      ∃ read model, readRoles Roles.Bundle.V3.limitedSpecification files maximumBytes = .ok read ∧
        readModelC limits certificate (roleStatements read.1 read.2) = .ok model ∧
        (∀ formula ∈ (Roles.positiveInputs (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
          Roles.Declaration.original, ∀ valuation, formula.Holds (expandModel model).interpretation valuation) ∧
        Fixes (expandModel model) (roleStatements read.1 read.2) (Roles.Bundle.V2.objectsOf read.1 read.2) none
          text :=
  exportInputsV3_fixes ((exportInputsV3_of_accepted (layout := layout) accepted).trans exported)

theorem exportGoalAcceptedV3_fixes {limits : Limits} {work : Nat} {layout : Layout}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String} {text : String}
    {item : Coverage.Item}
    (accepted : acceptsGoalV3 limits work Roles.Bundle.V3.limited files maximumBytes index certificate = .ok item)
    (exported : exportGoalAccepted limits layout files maximumBytes index certificate = .ok text) :
    Roles.Bundle.V3.ByteCounterSatisfiable Roles.Bundle.V3.limitedSpecification files maximumBytes
        Roles.Bundle.bundleFuel ∧
      ∃ read pair model comment, readRoles Roles.Bundle.V3.limitedSpecification files maximumBytes = .ok read ∧
        (Roles.Bundle.goalItems read.1 read.2)[index]? = some pair ∧
        goalComment pair.2.original.name = .ok comment ∧
        readModelC limits certificate (roleStatements read.1 read.2) = .ok model ∧
        (∀ formula ∈ (Roles.premises (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
          Roles.Declaration.original, ∀ valuation, formula.Holds (expandModel model).interpretation valuation) ∧
        (¬ ∀ valuation, pair.2.original.body.formula.Holds (expandModel model).interpretation valuation) ∧
        Fixes (expandModel model) (roleStatements read.1 read.2) (Roles.Bundle.V2.objectsOf read.1 read.2)
          (some comment) text :=
  exportGoalV3_fixes ((exportGoalV3_of_accepted (layout := layout) accepted).trans exported)

/-- Single file: every interpretation that satisfies the printed rows with the element names apart satisfies every
    input statement whose function symbols name no distinct object; such an interpretation exists. -/
theorem exportSingleAcceptedV3_models {limits : Limits} {work : Nat} {layout : Layout} {declarationLimit : Nat}
    {bytes : List UInt8} {maximumBytes : Nat} {certificate : String} {text : String}
    (accepted : acceptsSingleV3 limits work declarationLimit bytes maximumBytes certificate = .ok ())
    (exported : exportSingleAccepted limits layout declarationLimit bytes maximumBytes certificate = .ok text) :
    ∃ values, Integration.decodeBytesLimited declarationLimit bytes maximumBytes = .ok values ∧
      ∃ names rows, documentText false none rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names → ∀ formula ∈ source values,
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation :=
  exportSingleV3_models ((exportSingleV3_of_accepted (layout := layout) accepted).trans exported)

/-- Bundle: the same for every statement of the expanded bundle. -/
theorem exportBundleAcceptedV3_models {limits : Limits} {work : Nat} {layout : Layout}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
    (accepted : acceptsBundleV3 limits work Coverage.BundleLimit.limited files maximumBytes certificate = .ok ())
    (exported : exportBundleAccepted limits layout files maximumBytes certificate = .ok text) :
    ∃ bundle items, Coverage.BundleLimit.limitedSpecification files maximumBytes = .ok bundle ∧
      Coverage.expand bundle Coverage.BundleV8.bundleFuel = .ok items ∧
      ∃ names rows, documentText false none rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names → ∀ formula ∈ source (Coverage.declarationsOf bundle items),
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation :=
  exportBundleV3_models ((exportBundleV3_of_accepted (layout := layout) accepted).trans exported)

/-- Inputs: the same for every positive input. -/
theorem exportInputsAcceptedV3_models {limits : Limits} {work : Nat} {layout : Layout}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
    (accepted : acceptsInputsV3 limits work Roles.Bundle.V3.limited files maximumBytes certificate = .ok ())
    (exported : exportInputsAccepted limits layout files maximumBytes certificate = .ok text) :
    ∃ read, readRoles Roles.Bundle.V3.limitedSpecification files maximumBytes = .ok read ∧
      ∃ names rows, documentText false none rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names →
          ∀ formula ∈ (Roles.positiveInputs (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
            Roles.Declaration.original,
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation :=
  exportInputsV3_models ((exportInputsV3_of_accepted (layout := layout) accepted).trans exported)

/-- Goal: every premise of that kind holds and the selected conjecture, when it names no distinct object, fails. -/
theorem exportGoalAcceptedV3_models {limits : Limits} {work : Nat} {layout : Layout}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String} {text : String}
    {item : Coverage.Item}
    (accepted : acceptsGoalV3 limits work Roles.Bundle.V3.limited files maximumBytes index certificate = .ok item)
    (exported : exportGoalAccepted limits layout files maximumBytes index certificate = .ok text) :
    ∃ read pair comment, readRoles Roles.Bundle.V3.limitedSpecification files maximumBytes = .ok read ∧
      (Roles.Bundle.goalItems read.1 read.2)[index]? = some pair ∧
      goalComment pair.2.original.name = .ok comment ∧
      ∃ names rows, documentText false (some comment) rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names →
          (∀ formula ∈ (Roles.premises (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
            Roles.Declaration.original,
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation) ∧
          ((∀ symbol ∈ pair.2.original.body.formula.functions, isObjectName symbol.1 = false) →
            ¬ ∀ valuation, pair.2.original.body.formula.Holds J valuation) :=
  exportGoalV3_models ((exportGoalV3_of_accepted (layout := layout) accepted).trans exported)

end Fang.TptpCandidate.FullFof.Model.Fast
