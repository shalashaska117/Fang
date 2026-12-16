/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The native exporter reads the same bytes at the same formula depth as the
   model checker. The acceptance record can replace a second check. Both paths
   use the same document function once the checker has accepted the model.
   At depth 64 the entries agree with the original V3 entries. -/
import ModelDepthEntries
import ModelJoinExport
import NativeLimits

namespace Fang.TptpCandidate.FullFof.Model.Fast

open Fang.TptpCandidate.FullFof
open Fang.TptpCandidate.FullFof.Model
open Fang.NativeLimits (declarationLimit)

/-! Single files. -/

def exportSingleAcceptedD (limits : Limits) (layout : Layout) (declarationLimit maxDepth : Nat) (bytes : List UInt8)
    (maximumBytes : Nat) (certificate : String) :
    Except ExportFailure String :=
  match Integration.decodeBytesLimitedD declarationLimit maxDepth bytes maximumBytes with
  | .error _ => .error (.document "export-error: input")
  | .ok values =>
    match readModelC limits certificate (source values) with
    | .error _ => .error (.document "export-error: certificate")
    | .ok model => (documentC limits layout model (source values) [] none).mapError .document

def exportSingleD (limits : Limits) (work : Nat) (layout : Layout) (declarationLimit maxDepth : Nat)
    (bytes : List UInt8) (maximumBytes : Nat) (certificate : String) :
    Except ExportFailure String :=
  match acceptsSingleD limits work declarationLimit maxDepth bytes maximumBytes certificate with
  | .error problem => .error (.check problem)
  | .ok () => exportSingleAcceptedD limits layout declarationLimit maxDepth bytes maximumBytes certificate

theorem exportSingleAcceptedD_at_64 (limits : Limits) (layout : Layout) (declarationLimit : Nat) :
    exportSingleAcceptedD limits layout declarationLimit 64 = exportSingleAccepted limits layout declarationLimit := by
  funext bytes maximumBytes certificate
  simp only [exportSingleAcceptedD, exportSingleAccepted,
    decodeBytesLimitedD_at_64]
  rfl

theorem exportSingleD_at_64 (limits : Limits) (work : Nat) (layout : Layout) (declarationLimit : Nat) :
    exportSingleD limits work layout declarationLimit 64 = exportSingleV3 limits work layout declarationLimit := by
  funext bytes maximumBytes certificate
  simp only [exportSingleD, exportSingleAcceptedD, exportSingleV3,
    acceptsSingleD_accepted, decodeBytesLimitedD_at_64]
  rfl

theorem exportSingleD_of_accepted {limits : Limits} {work : Nat} {layout : Layout} {declarationLimit maxDepth : Nat}
    {bytes : List UInt8} {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsSingleD limits work declarationLimit maxDepth bytes maximumBytes certificate = .ok ()) :
    exportSingleD limits work layout declarationLimit maxDepth bytes maximumBytes certificate =
      exportSingleAcceptedD limits layout declarationLimit maxDepth bytes maximumBytes certificate := by
  simp only [exportSingleD, accepted]

theorem exportSingleD_fixes {limits : Limits} {work : Nat} {layout : Layout} {declarationLimit maxDepth : Nat}
    {bytes : List UInt8} {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportSingleD limits work layout declarationLimit maxDepth bytes maximumBytes certificate = .ok text) :
    CnfBoolean.BytesSatisfiable bytes maximumBytes ∧
      ∃ values model, Integration.decodeBytesLimitedD declarationLimit maxDepth bytes maximumBytes = .ok values ∧
        readModelC limits certificate (source values) = .ok model ∧
        (∀ formula ∈ source values, ∀ valuation, formula.Holds (expandModel model).interpretation valuation) ∧
        Fixes (expandModel model) (source values) [] none text := by
  unfold exportSingleD exportSingleAcceptedD at exported
  split at exported
  · cases exported
  · rename_i accepted
    split at exported
    · cases exported
    · rename_i values decoded
      split at exported
      · cases exported
      · rename_i model read
        refine ⟨acceptsSingleD_satisfiable accepted, values, model, decoded, read, ?_,
          documentC_fixes (mapError_ok exported)⟩
        rw [expandModel_interpretation]
        exact acceptsSingleD_holds accepted decoded (readModelJ_of_C read)

theorem exportSingleD_models {limits : Limits} {work : Nat} {layout : Layout} {declarationLimit maxDepth : Nat}
    {bytes : List UInt8} {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportSingleD limits work layout declarationLimit maxDepth bytes maximumBytes certificate = .ok text) :
    ∃ values, Integration.decodeBytesLimitedD declarationLimit maxDepth bytes maximumBytes = .ok values ∧
      ∃ names rows, documentText false none rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names → ∀ formula ∈ source values,
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation := by
  obtain ⟨_, values, model, decoded, _, holds, fixes⟩ := exportSingleD_fixes exported
  obtain ⟨names, rows, printed, witness, transported⟩ := fixes.holds_iff
  exact ⟨values, decoded, names, rows, printed, witness, fun D J rowsHold apart formula member plain =>
    (transported D J rowsHold apart formula member plain).mp (holds formula member)⟩

theorem exportSingleAcceptedD_models {limits : Limits} {work : Nat} {layout : Layout} {declarationLimit maxDepth : Nat}
    {bytes : List UInt8} {maximumBytes : Nat} {certificate : String} {text : String}
    (accepted : acceptsSingleD limits work declarationLimit maxDepth bytes maximumBytes certificate = .ok ())
    (exported : exportSingleAcceptedD limits layout declarationLimit maxDepth bytes maximumBytes
      certificate = .ok text) :
    ∃ values, Integration.decodeBytesLimitedD declarationLimit maxDepth bytes maximumBytes = .ok values ∧
      ∃ names rows, documentText false none rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names → ∀ formula ∈ source values,
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation :=
  exportSingleD_models ((exportSingleD_of_accepted (layout := layout) accepted).trans exported)

/-! Inputs without conjectures. -/

def exportInputsAcceptedD (limits : Limits) (layout : Layout) (maxDepth : Nat)
    (files : List (Coverage.Key × List UInt8)) (maximumBytes : Nat) (certificate : String) :
    Except ExportFailure String :=
  match readRoles (depthFrame declarationLimit maxDepth) files maximumBytes with
  | .error _ => .error (.document "export-error: input")
  | .ok read =>
    match readModelC limits certificate (roleStatements read.1 read.2) with
    | .error _ => .error (.document "export-error: certificate")
    | .ok model => (documentC limits layout model (roleStatements read.1 read.2)
        (Roles.Bundle.V2.objectsOf read.1 read.2) none).mapError .document

def exportInputsD (limits : Limits) (work : Nat) (layout : Layout) (maxDepth : Nat)
    (files : List (Coverage.Key × List UInt8)) (maximumBytes : Nat) (certificate : String) :
    Except ExportFailure String :=
  match acceptsInputsV3 limits work (depthFrame declarationLimit maxDepth) files maximumBytes certificate with
  | .error problem => .error (.check problem)
  | .ok () => exportInputsAcceptedD limits layout maxDepth files maximumBytes certificate

theorem exportInputsAcceptedD_at_64 (limits : Limits) (layout : Layout) :
    exportInputsAcceptedD limits layout 64 = exportInputsAccepted limits layout := by
  funext files maximumBytes certificate
  simp only [exportInputsAcceptedD, exportInputsAccepted,
    depthFrame_accepted, Roles.Bundle.V3.limited]
  rfl

theorem exportInputsD_at_64 (limits : Limits) (work : Nat) (layout : Layout) :
    exportInputsD limits work layout 64 = exportInputsV3 limits work layout := by
  funext files maximumBytes certificate
  simp only [exportInputsD, exportInputsAcceptedD, exportInputsV3,
    depthFrame_accepted, Roles.Bundle.V3.limited]
  rfl

theorem exportInputsD_of_accepted {limits : Limits} {work : Nat} {layout : Layout} {maxDepth : Nat}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsInputsV3 limits work (depthFrame declarationLimit maxDepth) files maximumBytes
      certificate = .ok ()) :
    exportInputsD limits work layout maxDepth files maximumBytes certificate =
      exportInputsAcceptedD limits layout maxDepth files maximumBytes certificate := by
  simp only [exportInputsD, accepted]

theorem exportInputsD_fixes {limits : Limits} {work : Nat} {layout : Layout} {maxDepth : Nat}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportInputsD limits work layout maxDepth files maximumBytes certificate = .ok text) :
    Roles.Bundle.V3.ByteInputsSatisfiable (depthSpecification declarationLimit maxDepth) files maximumBytes
        Roles.Bundle.bundleFuel ∧
      ∃ read model, readRoles (depthSpecification declarationLimit maxDepth) files maximumBytes = .ok read ∧
        readModelC limits certificate (roleStatements read.1 read.2) = .ok model ∧
        (∀ formula ∈ (Roles.positiveInputs (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
          Roles.Declaration.original, ∀ valuation, formula.Holds (expandModel model).interpretation valuation) ∧
        Fixes (expandModel model) (roleStatements read.1 read.2) (Roles.Bundle.V2.objectsOf read.1 read.2) none
          text := by
  unfold exportInputsD exportInputsAcceptedD at exported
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
        rw [depthFrame_eq] at specification
        refine ⟨acceptsInputsD_satisfiable accepted, read, model, specification, modelRun, ?_,
          documentC_fixes (mapError_ok exported)⟩
        rw [expandModel_interpretation]
        exact (acceptsInputsV3_holds accepted readRun (readModelJ_of_C modelRun)).1

theorem exportInputsD_models {limits : Limits} {work : Nat} {layout : Layout} {maxDepth : Nat}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportInputsD limits work layout maxDepth files maximumBytes certificate = .ok text) :
    ∃ read, readRoles (depthSpecification declarationLimit maxDepth) files maximumBytes = .ok read ∧
      ∃ names rows, documentText false none rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names →
          ∀ formula ∈ (Roles.positiveInputs (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
            Roles.Declaration.original,
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation := by
  obtain ⟨_, read, model, readRun, _, holds, fixes⟩ := exportInputsD_fixes exported
  obtain ⟨names, rows, printed, witness, transported⟩ := fixes.holds_iff
  exact ⟨read, readRun, names, rows, printed, witness, fun D J rowsHold apart formula member plain =>
    (transported D J rowsHold apart formula (positiveInputs_statement member) plain).mp (holds formula member)⟩

theorem exportInputsAcceptedD_models {limits : Limits} {work : Nat} {layout : Layout} {maxDepth : Nat}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
    (accepted : acceptsInputsV3 limits work (depthFrame declarationLimit maxDepth) files maximumBytes
      certificate = .ok ())
    (exported : exportInputsAcceptedD limits layout maxDepth files maximumBytes certificate = .ok text) :
    ∃ read, readRoles (depthSpecification declarationLimit maxDepth) files maximumBytes = .ok read ∧
      ∃ names rows, documentText false none rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names →
          ∀ formula ∈ (Roles.positiveInputs (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
            Roles.Declaration.original,
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation :=
  exportInputsD_models ((exportInputsD_of_accepted (layout := layout) accepted).trans exported)

/-! Countermodels. -/

def exportGoalAcceptedD (limits : Limits) (layout : Layout) (maxDepth : Nat)
    (files : List (Coverage.Key × List UInt8)) (maximumBytes index : Nat) (certificate : String) :
    Except ExportFailure String :=
  match readRoles (depthFrame declarationLimit maxDepth) files maximumBytes with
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

def exportGoalD (limits : Limits) (work : Nat) (layout : Layout) (maxDepth : Nat)
    (files : List (Coverage.Key × List UInt8)) (maximumBytes index : Nat) (certificate : String) :
    Except ExportFailure String :=
  match acceptsGoalV3 limits work (depthFrame declarationLimit maxDepth) files maximumBytes index certificate with
  | .error problem => .error (.check problem)
  | .ok _ => exportGoalAcceptedD limits layout maxDepth files maximumBytes index certificate

theorem exportGoalAcceptedD_at_64 (limits : Limits) (layout : Layout) :
    exportGoalAcceptedD limits layout 64 = exportGoalAccepted limits layout := by
  funext files maximumBytes index certificate
  simp only [exportGoalAcceptedD, exportGoalAccepted,
    depthFrame_accepted, Roles.Bundle.V3.limited]
  rfl

theorem exportGoalD_at_64 (limits : Limits) (work : Nat) (layout : Layout) :
    exportGoalD limits work layout 64 = exportGoalV3 limits work layout := by
  funext files maximumBytes index certificate
  simp only [exportGoalD, exportGoalAcceptedD, exportGoalV3,
    depthFrame_accepted, Roles.Bundle.V3.limited]
  rfl

theorem exportGoalD_of_accepted {limits : Limits} {work : Nat} {layout : Layout} {maxDepth : Nat}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String}
    {item : Coverage.Item}
    (accepted : acceptsGoalV3 limits work (depthFrame declarationLimit maxDepth) files maximumBytes
      index certificate = .ok item) :
    exportGoalD limits work layout maxDepth files maximumBytes index certificate =
      exportGoalAcceptedD limits layout maxDepth files maximumBytes index certificate := by
  simp only [exportGoalD, accepted]

theorem exportGoalD_fixes {limits : Limits} {work : Nat} {layout : Layout} {maxDepth : Nat}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String} {text : String}
    (exported : exportGoalD limits work layout maxDepth files maximumBytes index certificate = .ok text) :
    Roles.Bundle.V3.ByteCounterSatisfiable (depthSpecification declarationLimit maxDepth) files maximumBytes
        Roles.Bundle.bundleFuel ∧
      ∃ read pair model comment, readRoles (depthSpecification declarationLimit maxDepth) files maximumBytes = .ok read ∧
        (Roles.Bundle.goalItems read.1 read.2)[index]? = some pair ∧
        goalComment pair.2.original.name = .ok comment ∧
        readModelC limits certificate (roleStatements read.1 read.2) = .ok model ∧
        (∀ formula ∈ (Roles.premises (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
          Roles.Declaration.original, ∀ valuation, formula.Holds (expandModel model).interpretation valuation) ∧
        (¬ ∀ valuation, pair.2.original.body.formula.Holds (expandModel model).interpretation valuation) ∧
        Fixes (expandModel model) (roleStatements read.1 read.2) (Roles.Bundle.V2.objectsOf read.1 read.2)
          (some comment) text := by
  unfold exportGoalD exportGoalAcceptedD at exported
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
            rw [depthFrame_eq] at specification
            obtain ⟨_, premises, _, refuted⟩ := acceptsGoalV3_holds accepted readRun selected (readModelJ_of_C modelRun)
            refine ⟨acceptsGoalD_counterSatisfiable accepted, read, pair, model, comment, specification,
              selected, commented, modelRun, ?_, ?_, documentC_fixes (mapError_ok exported)⟩
            · rw [expandModel_interpretation]
              exact premises
            · rw [expandModel_interpretation]
              exact refuted

theorem exportGoalD_models {limits : Limits} {work : Nat} {layout : Layout} {maxDepth : Nat}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String} {text : String}
    (exported : exportGoalD limits work layout maxDepth files maximumBytes index certificate = .ok text) :
    ∃ read pair comment, readRoles (depthSpecification declarationLimit maxDepth) files maximumBytes = .ok read ∧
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
    exportGoalD_fixes exported
  obtain ⟨names, rows, printed, witness, transported⟩ := fixes.holds_iff
  refine ⟨read, pair, comment, readRun, selected, commented, names, rows, printed,
    witness, fun D J rowsHold apart => ⟨fun formula member plain => ?_, fun plain falsified => ?_⟩⟩
  · exact (transported D J rowsHold apart formula (premises_statement member) plain).mp (premises formula member)
  · exact refuted ((transported D J rowsHold apart _ (goal_statement selected) plain).mpr falsified)

theorem exportGoalAcceptedD_models {limits : Limits} {work : Nat} {layout : Layout} {maxDepth : Nat}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String} {text : String}
    {item : Coverage.Item}
    (accepted : acceptsGoalV3 limits work (depthFrame declarationLimit maxDepth) files maximumBytes
      index certificate = .ok item)
    (exported : exportGoalAcceptedD limits layout maxDepth files maximumBytes index certificate = .ok text) :
    ∃ read pair comment, readRoles (depthSpecification declarationLimit maxDepth) files maximumBytes = .ok read ∧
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
  exportGoalD_models ((exportGoalD_of_accepted (layout := layout) accepted).trans exported)

end Fang.TptpCandidate.FullFof.Model.Fast
