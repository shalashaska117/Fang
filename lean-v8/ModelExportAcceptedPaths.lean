/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   What a document printed by an accepted entry of `ModelExportAccepted.lean` is, given that the check of
   `ModelFastEntries.lean` accepted the same certificate and input bytes: the conclusions of the V2 path theorems of
   `ModelExportPaths.lean`, through `export...V2_of_accepted`. The acceptance is a hypothesis of every theorem here;
   the exporter's acceptance record binds it to the bytes and arguments the exporter reads (`recordAgrees`,
   `guarded_ok`). -/
import ModelExportAccepted
import ModelExportPaths

namespace Fang.TptpCandidate.FullFof.Model.Fast

open Fang.TptpCandidate.FullFof
open Fang.TptpCandidate.FullFof.Model

theorem exportSingleAccepted_fixes {limits : Limits} {work : Nat} {layout : Layout} {declarationLimit : Nat}
    {bytes : List UInt8} {maximumBytes : Nat} {certificate : String} {text : String}
    (accepted : acceptsSingleV2 limits work declarationLimit bytes maximumBytes certificate = .ok ())
    (exported : exportSingleAccepted limits layout declarationLimit bytes maximumBytes certificate = .ok text) :
    CnfBoolean.BytesSatisfiable bytes maximumBytes ∧
      ∃ values model, Integration.decodeBytesLimited declarationLimit bytes maximumBytes = .ok values ∧
        readModelC limits certificate (source values) = .ok model ∧
        (∀ formula ∈ source values, ∀ valuation, formula.Holds (expandModel model).interpretation valuation) ∧
        Fixes (expandModel model) (source values) [] none text :=
  exportSingleV2_fixes ((exportSingleV2_of_accepted (layout := layout) accepted).trans exported)

theorem exportBundleAccepted_fixes {limits : Limits} {work : Nat} {layout : Layout}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
    (accepted : acceptsBundleV2 limits work Coverage.BundleLimit.limited files maximumBytes certificate = .ok ())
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
  exportBundleV2_fixes ((exportBundleV2_of_accepted (layout := layout) accepted).trans exported)

theorem exportInputsAccepted_fixes {limits : Limits} {work : Nat} {layout : Layout}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
    (accepted : acceptsInputsV2 limits work Roles.Bundle.V3.limited files maximumBytes certificate = .ok ())
    (exported : exportInputsAccepted limits layout files maximumBytes certificate = .ok text) :
    Roles.Bundle.V3.ByteInputsSatisfiable Roles.Bundle.V3.limitedSpecification files maximumBytes
        Roles.Bundle.bundleFuel ∧
      ∃ read model, readRoles Roles.Bundle.V3.limitedSpecification files maximumBytes = .ok read ∧
        readModelC limits certificate (roleStatements read.1 read.2) = .ok model ∧
        (∀ formula ∈ (Roles.positiveInputs (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
          Roles.Declaration.original, ∀ valuation, formula.Holds (expandModel model).interpretation valuation) ∧
        Fixes (expandModel model) (roleStatements read.1 read.2) (Roles.Bundle.V2.objectsOf read.1 read.2) none
          text :=
  exportInputsV2_fixes ((exportInputsV2_of_accepted (layout := layout) accepted).trans exported)

theorem exportGoalAccepted_fixes {limits : Limits} {work : Nat} {layout : Layout}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String} {text : String}
    {item : Coverage.Item}
    (accepted : acceptsGoalV2 limits work Roles.Bundle.V3.limited files maximumBytes index certificate = .ok item)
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
  exportGoalV2_fixes ((exportGoalV2_of_accepted (layout := layout) accepted).trans exported)

/-- Single file: every interpretation that satisfies the printed rows with the element names apart satisfies every
    input statement whose function symbols name no distinct object; such an interpretation exists. -/
theorem exportSingleAccepted_models {limits : Limits} {work : Nat} {layout : Layout} {declarationLimit : Nat}
    {bytes : List UInt8} {maximumBytes : Nat} {certificate : String} {text : String}
    (accepted : acceptsSingleV2 limits work declarationLimit bytes maximumBytes certificate = .ok ())
    (exported : exportSingleAccepted limits layout declarationLimit bytes maximumBytes certificate = .ok text) :
    ∃ values, Integration.decodeBytesLimited declarationLimit bytes maximumBytes = .ok values ∧
      ∃ names rows, documentText false none rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names → ∀ formula ∈ source values,
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation :=
  exportSingleV2_models ((exportSingleV2_of_accepted (layout := layout) accepted).trans exported)

/-- Bundle: the same for every statement of the expanded bundle. -/
theorem exportBundleAccepted_models {limits : Limits} {work : Nat} {layout : Layout}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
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
  exportBundleV2_models ((exportBundleV2_of_accepted (layout := layout) accepted).trans exported)

/-- Inputs: the same for every positive input. -/
theorem exportInputsAccepted_models {limits : Limits} {work : Nat} {layout : Layout}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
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
  exportInputsV2_models ((exportInputsV2_of_accepted (layout := layout) accepted).trans exported)

/-- Goal: every premise of that kind holds and the selected conjecture, when it names no distinct object, fails. -/
theorem exportGoalAccepted_models {limits : Limits} {work : Nat} {layout : Layout}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String} {text : String}
    {item : Coverage.Item}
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
  exportGoalV2_models ((exportGoalV2_of_accepted (layout := layout) accepted).trans exported)

end Fang.TptpCandidate.FullFof.Model.Fast
