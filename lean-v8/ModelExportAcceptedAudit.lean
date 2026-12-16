/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The theorems of `ModelExportAccepted.lean` and `ModelExportAcceptedPaths.lean`: the `_models` corollaries restated
   with their exact types, each with the acceptance of the same bytes as a hypothesis, and the axioms of every theorem.
   Each must use only `propext`, `Classical.choice` and `Quot.sound`. -/
import ModelExportAcceptedPaths

namespace Fang.TptpCandidate.FullFof.Model.Fast.AcceptedAudit

open Fang.TptpCandidate.FullFof
open Fang.TptpCandidate.FullFof.Model
open Fang.TptpCandidate.FullFof.Model.Fast

example {limits : Limits} {work : Nat} {layout : Layout} {declarationLimit : Nat} {bytes : List UInt8}
    {maximumBytes : Nat} {certificate : String} {text : String}
    (accepted : acceptsSingleV2 limits work declarationLimit bytes maximumBytes certificate = .ok ())
    (exported : exportSingleAccepted limits layout declarationLimit bytes maximumBytes certificate = .ok text) :
    ∃ values, Integration.decodeBytesLimited declarationLimit bytes maximumBytes = .ok values ∧
      ∃ names rows, documentText false none rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names → ∀ formula ∈ source values,
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation :=
  exportSingleAccepted_models accepted exported

example {limits : Limits} {work : Nat} {layout : Layout} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes : Nat} {certificate : String} {text : String}
    (accepted : acceptsBundleV2 limits work Coverage.BundleLimit.limited files maximumBytes certificate = .ok ())
    (exported : exportBundleAccepted limits layout files maximumBytes certificate = .ok text) :
    ∃ bundle items, Coverage.BundleLimit.limitedSpecification files maximumBytes = .ok bundle ∧
      Coverage.expand bundle Coverage.BundleV8.bundleFuel = .ok items ∧
      ∃ names rows, documentText false none rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names → ∀ formula ∈ source (Coverage.declarationsOf bundle items),
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation :=
  exportBundleAccepted_models accepted exported

example {limits : Limits} {work : Nat} {layout : Layout} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes : Nat} {certificate : String} {text : String}
    (accepted : acceptsInputsV2 limits work Roles.Bundle.V3.limited files maximumBytes certificate = .ok ())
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
  exportInputsAccepted_models accepted exported

example {limits : Limits} {work : Nat} {layout : Layout} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes index : Nat} {certificate : String} {text : String} {item : Coverage.Item}
    (accepted : acceptsGoalV2 limits work Roles.Bundle.V3.limited files maximumBytes index certificate = .ok item)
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
  exportGoalAccepted_models accepted exported

end Fang.TptpCandidate.FullFof.Model.Fast.AcceptedAudit

#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportSingleV2_of_accepted
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportBundleV2_of_accepted
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportInputsV2_of_accepted
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportGoalV2_of_accepted
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.guarded_ok
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportSingleAccepted_fixes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportBundleAccepted_fixes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportInputsAccepted_fixes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportGoalAccepted_fixes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportSingleAccepted_models
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportBundleAccepted_models
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportInputsAccepted_models
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportGoalAccepted_models
