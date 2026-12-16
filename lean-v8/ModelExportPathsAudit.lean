/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The path corollaries of `ModelExportPaths.lean` restated with their exact types, and the axioms of every theorem of
   that module. Each must use only `propext`, `Classical.choice` and `Quot.sound`. The `_models` restatements include
   the witness conjunct, so a vacuous version of a theorem would not match its restated type. -/
import ModelExportPaths

namespace Fang.TptpCandidate.FullFof.Model.Fast.PathsAudit

open Fang.TptpCandidate.FullFof
open Fang.TptpCandidate.FullFof.Model
open Fang.TptpCandidate.FullFof.Model.Fast

/-! What each printed text guarantees by itself. -/

example {limits : Limits} {work : Nat} {layout : Layout} {declarationLimit : Nat} {bytes : List UInt8}
    {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportSingleV2 limits work layout declarationLimit bytes maximumBytes certificate = .ok text) :
    ∃ values, Integration.decodeBytesLimited declarationLimit bytes maximumBytes = .ok values ∧
      ∃ names rows, documentText false none rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names → ∀ formula ∈ source values,
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation :=
  exportSingleV2_models exported

example {limits : Limits} {work : Nat} {layout : Layout} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportBundleV2 limits work layout files maximumBytes certificate = .ok text) :
    ∃ bundle items, Coverage.BundleLimit.limitedSpecification files maximumBytes = .ok bundle ∧
      Coverage.expand bundle Coverage.BundleV8.bundleFuel = .ok items ∧
      ∃ names rows, documentText false none rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names → ∀ formula ∈ source (Coverage.declarationsOf bundle items),
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation :=
  exportBundleV2_models exported

example {limits : Limits} {work : Nat} {layout : Layout} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportInputsV2 limits work layout files maximumBytes certificate = .ok text) :
    ∃ read, readRoles Roles.Bundle.V3.limitedSpecification files maximumBytes = .ok read ∧
      ∃ names rows, documentText false none rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names →
          ∀ formula ∈ (Roles.positiveInputs (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
            Roles.Declaration.original,
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation :=
  exportInputsV2_models exported

example {limits : Limits} {work : Nat} {layout : Layout} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes index : Nat} {certificate : String} {text : String}
    (exported : exportGoalV2 limits work layout files maximumBytes index certificate = .ok text) :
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
  exportGoalV2_models exported

/-! The production budget. -/

example : fastWork + (defaultLimits.maximumWork - fastWork) = defaultLimits.maximumWork := fastWork_total

example : fastWork = 153589175 ∧ defaultLimits.maximumWork = 375324866 := ⟨rfl, rfl⟩

/-! Truth along a bijection. -/

example {D E : Type} {source : Source.Interpretation D} {target : Source.Interpretation E} {map : D → E}
    (injective : Function.Injective map) (surjective : Function.Surjective map) (formula : Formula)
    (functions : ∀ symbol ∈ formula.functions, ∀ arguments : List D, arguments.length = symbol.2 →
      target.function symbol.1 (arguments.map map) = map (source.function symbol.1 arguments))
    (predicates : ∀ symbol ∈ formula.predicates, ∀ arguments : List D, arguments.length = symbol.2 →
      (target.predicate symbol.1 (arguments.map map) ↔ source.predicate symbol.1 arguments))
    (valuation : String → D) :
    formula.Holds target (fun key => map (valuation key)) ↔ formula.Holds source valuation :=
  holds_map injective surjective formula functions predicates valuation

end Fang.TptpCandidate.FullFof.Model.Fast.PathsAudit

#print axioms Fang.TptpCandidate.FullFof.Model.Fast.fastWork_le_maximumWork
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.fastWork_total
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.eval_map
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.update_map
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.holds_map
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.valuation_image
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.named_apart
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportDocument_fixes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.documentC_fixes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.witnessed
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Fixes.holds_iff
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Fixes.holds_iff_of
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.positiveInputs_statement
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.premises_statement
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.goalItems_entry
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.goal_statement
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportSingleV2_fixes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportBundleV2_fixes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportInputsV2_fixes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportGoalV2_fixes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportSingleV2_models
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportBundleV2_models
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportInputsV2_models
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportGoalV2_models
