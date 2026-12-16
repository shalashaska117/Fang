/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The endpoints and the equality theorems restated with their exact types, and the axioms of every theorem of the
   overlay. Each must use only `propext`, `Classical.choice` and `Quot.sound`. -/
import ModelExportCompact

namespace Fang.TptpCandidate.FullFof.Model.Fast.Audit

open Fang.TptpCandidate.FullFof
open Fang.TptpCandidate.FullFof.Model
open Fang.TptpCandidate.FullFof.Model.Fast

/-! What acceptance proves, on each path. -/

example {limits : Limits} {work : Nat} {declarationLimit : Nat} {bytes : List UInt8} {maximumBytes : Nat}
    {certificate : String}
    (accepted : acceptsSingleV2 limits work declarationLimit bytes maximumBytes certificate = .ok ()) :
    CnfBoolean.BytesSatisfiable bytes maximumBytes :=
  acceptsSingleV2_satisfiable accepted

example {limits : Limits} {work : Nat} {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat}
    {certificate : String}
    (accepted : acceptsBundleV2 limits work Coverage.BundleLimit.limited files maximumBytes certificate = .ok ()) :
    Coverage.FramerLimit.ByteBundleSatisfiable Coverage.BundleLimit.limitedSpecification files maximumBytes
      Coverage.BundleV8.bundleFuel :=
  acceptsBundleV2_satisfiable accepted

example {limits : Limits} {work : Nat} {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat}
    {certificate : String}
    (accepted : acceptsInputsV2 limits work Roles.Bundle.V3.limited files maximumBytes certificate = .ok ()) :
    Roles.Bundle.V3.ByteInputsSatisfiable Roles.Bundle.V3.limitedSpecification files maximumBytes
      Roles.Bundle.bundleFuel :=
  acceptsInputsV2_satisfiable accepted

example {limits : Limits} {work : Nat} {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat}
    {certificate : String} {item : Coverage.Item}
    (accepted : acceptsGoalV2 limits work Roles.Bundle.V3.limited files maximumBytes index certificate = .ok item) :
    Roles.Bundle.V3.GoalCountermodel Roles.Bundle.V3.limitedSpecification files maximumBytes
      Roles.Bundle.bundleFuel item :=
  acceptsGoalV2_countermodel accepted

/-! Without folded tables, the new entries return the old results, errors included, whenever the old entries finish
within the steps the new check leaves, and otherwise the old result or a resource refusal. -/

example {limits : Limits} {work : Nat} {declarationLimit : Nat} {bytes : List UInt8} {maximumBytes : Nat}
    {certificate : String} (old : oldFormat certificate = true)
    (finished : acceptsSingle { limits with maximumWork := limits.maximumWork - work }
      declarationLimit bytes maximumBytes certificate ≠ .error .work) :
    acceptsSingleV2 limits work declarationLimit bytes maximumBytes certificate =
      acceptsSingle limits declarationLimit bytes maximumBytes certificate :=
  acceptsSingleV2_eq old finished

example {limits : Limits} {work : Nat} {frame : Coverage.FramerLimit.Frame} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes : Nat} {certificate : String} (old : oldFormat certificate = true)
    (finished : acceptsBundle { limits with maximumWork := limits.maximumWork - work }
      frame files maximumBytes certificate ≠ .error .work) :
    acceptsBundleV2 limits work frame files maximumBytes certificate =
      acceptsBundle limits frame files maximumBytes certificate :=
  acceptsBundleV2_eq old finished

example {limits : Limits} {work : Nat} {frame : Roles.Bundle.V3.Frame} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes : Nat} {certificate : String} (old : oldFormat certificate = true)
    (finished : acceptsInputs { limits with maximumWork := limits.maximumWork - work }
      frame files maximumBytes certificate ≠ .error .work) :
    acceptsInputsV2 limits work frame files maximumBytes certificate =
      acceptsInputs limits frame files maximumBytes certificate :=
  acceptsInputsV2_eq old finished

example {limits : Limits} {work : Nat} {frame : Roles.Bundle.V3.Frame} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes index : Nat} {certificate : String} (old : oldFormat certificate = true)
    (finished : acceptsGoal { limits with maximumWork := limits.maximumWork - work }
      frame files maximumBytes index certificate ≠ .error .work) :
    acceptsGoalV2 limits work frame files maximumBytes index certificate =
      acceptsGoal limits frame files maximumBytes index certificate :=
  acceptsGoalV2_eq old finished

/-! A folded table means its expansion. -/

example (folded : Folded) (base : Nat) (values : List Nat) (small : ∀ value ∈ values, value < base) :
    (folded.expand base values.length).read (cellIndex base values) = folded.read values :=
  Folded.expand_read folded base values small

example (model : CModel) (symbol : String) (arguments : List model.base.Element) (folded : Folded)
    (found : model.functions[(symbol, arguments.length)]? = some folded) :
    model.function symbol arguments =
      (model.base.withFunction (symbol, arguments.length)
        (folded.expand (model.base.size + 1) arguments.length)).function symbol arguments :=
  CModel.function_expand model symbol arguments folded found

example (model : CModel) (symbol : String) (arguments : List model.base.Element) (folded : Folded)
    (found : model.predicates[(symbol, arguments.length)]? = some folded) :
    model.predicate symbol arguments =
      (model.base.withPredicate (symbol, arguments.length)
        (folded.expand (model.base.size + 1) arguments.length)).predicate symbol arguments :=
  CModel.predicate_expand model symbol arguments folded found

/-! The parser of `ModelCompact` reads a certificate without folded tables as `ModelCertificate` does, without the
recursion as deep as an arity. -/

example (base bound exponent : Nat) : boundedPowerT base bound exponent = boundedPower base bound exponent :=
  boundedPowerT_eq base bound exponent

example (limits : Limits) (text : String) (statements : List Formula) :
    readCertificateT limits text statements = readCertificate limits text statements :=
  readCertificateT_eq limits text statements

/-! A variable whose occurrences are all at folded positions with bound at most K takes the truth value of element 0
at or above K. -/

example (model : CModel) (label : String) (formula : Formula) (valuation : String → model.lookup.Element)
    (value : model.lookup.Element) (large : formulaBound model label formula ≤ value.val) :
    formula.Holds model.lookup.interpretation (NamedQuantified.update valuation label value) ↔
      formula.Holds model.lookup.interpretation
        (NamedQuantified.update valuation label (model.lookup.element 0)) :=
  formula_copy model label formula valuation value large

/-! The document of a certificate with folded tables states its dense expansion, which is the accepted model's
interpretation; without folded tables it is the old document. -/

example (model : CModel) : (expandModel model).interpretation = model.lookup.interpretation :=
  expandModel_interpretation model

example (model : FiniteModel) : expandModel (embed model) = model := expandModel_embed model

example {limits : Limits} {work : Nat} {layout : Layout} {declarationLimit : Nat} {bytes : List UInt8}
    {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportSingleV2 limits work layout declarationLimit bytes maximumBytes certificate = .ok text) :
    CnfBoolean.BytesSatisfiable bytes maximumBytes ∧
      ∃ values model, Integration.decodeBytesLimited declarationLimit bytes maximumBytes = .ok values ∧
        readModelC limits certificate (source values) = .ok model ∧
        (expandModel model).interpretation = model.lookup.interpretation ∧
        (∀ formula ∈ source values, ∀ valuation, formula.Holds (expandModel model).interpretation valuation) ∧
        Describes layout (expandModel model) (source values) none text :=
  exportSingleV2_describes exported

example {limits : Limits} {work : Nat} {layout : Layout} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes index : Nat} {certificate : String} (old : oldFormat certificate = true)
    (finished : acceptsGoal { limits with maximumWork := limits.maximumWork - work }
      Roles.Bundle.V3.limited files maximumBytes index certificate ≠ .error .work) :
    exportGoalV2 limits work layout files maximumBytes index certificate =
      exportGoal limits layout files maximumBytes index certificate :=
  exportGoalV2_eq old finished

example {limits : Limits} {work : Nat} {declarationLimit : Nat} {bytes : List UInt8} {maximumBytes : Nat}
    {certificate : String} (old : oldFormat certificate = true)
    (finished : acceptsSingle limits declarationLimit bytes maximumBytes certificate ≠ .error .work) :
    acceptsSingleV2 limits work declarationLimit bytes maximumBytes certificate =
        acceptsSingle limits declarationLimit bytes maximumBytes certificate ∨
      acceptsSingleV2 limits work declarationLimit bytes maximumBytes certificate = .error .work :=
  acceptsSingleV2_settle old finished

/-! The exporter refuses an expansion larger than one enumerated table before building it, and without folded
tables prints the old document. -/

example (limits : Limits) (layout : Layout) (model : FiniteModel) (statements : List Formula) (objects : List String)
    (comment : Option String) :
    documentC limits layout (embed model) statements objects comment =
      exportDocument limits layout model statements objects comment :=
  documentC_embed limits layout model statements objects comment

end Fang.TptpCandidate.FullFof.Model.Fast.Audit

#print axioms Fang.TptpCandidate.FullFof.Model.Fast.ofModel_interpretation
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.evalFormula_iff
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.evalSteps_value
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.closeAll_holds
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.sentenceSteps_iff
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.sentenceSteps_scope
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.old_sentenceSteps_scope
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.checkSteps_sound
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.sentence_agree
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.checkSteps_agree
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.foldedAt_eq
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.embed_lookup
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.separatedL_ofModel
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.separatedL_iff
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.cellIndex_append
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.digits_cellIndex
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.cellIndex_lt
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Folded.expand_read
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.CModel.function_expand
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.CModel.predicate_expand
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.boundedPower_closed
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.boundedPower_zero
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.boundedPowerT_eq
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.parseTableT_eq
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.addTablesT_eq
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.parseModelT_eq
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.readCertificateT_eq
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.readCertificateC_old
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.clamp_cons
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.element_zero
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.term_copy
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.terms_copy
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.folded_copy
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.formula_copy
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.below_all
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.below_any
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.eval_copy
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.evalStepsR_value
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.limitOf_ge_from
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.limitOf_mem
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.covered_of
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.covered_limitOf
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.sentenceStepsC_iff
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.sentenceStepsC_scope
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.checkStepsC_sound
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.sentence_agreeC
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.checkStepsC_agree
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.allSteps_more
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.anySteps_more
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.evalSteps_more
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.assignSteps_more
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.sentenceSteps_more
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.checkSteps_more
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.parseTable_work
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.addTables_work
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.readCertificate_work
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.readModelC_old
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.readModel_work
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.checkAllF_sound
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.checkAllO_sound
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.checkAllO_more
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.fallback_ok
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Settle.refl
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Settle.bind
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.fallback_eq
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.checkAll_settle
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.plain_lookup
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.plain_interpretation
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.embed_plain
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.plan_sound
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.plan_embed
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.plan_settle
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.singleFast_holds
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.singleOld_holds
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.namedFast_holds
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.namedOld_holds
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.goalFast_holds
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.goalOld_holds
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.single_settle
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.named_settle
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.goal_tail_settle
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.goal_settle
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.singleOld_more
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.namedOld_more
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.goalOld_more
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsSingleV2_holds
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsSingleV2_satisfiable
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsSingleV2_eq
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsSingleV2_settle
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsBundleV2_holds
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsBundleV2_satisfiable
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsBundleV2_eq
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsBundleV2_settle
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsInputsV2_holds
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsInputsV2_satisfiable
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsInputsV2_eq
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsInputsV2_settle
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsGoalV2_holds
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsGoalV2_countermodel
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsGoalV2_counterSatisfiable
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsGoalV2_eq
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsGoalV2_settle
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.foldl_insert_absent
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.foldl_insert_present
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.expandTables_get
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.expandModel_function
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.expandModel_predicate
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.expandModel_interpretation
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.expandTables_empty
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.expandModel_embed
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.documentC_ok
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.documentC_embed
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.embed_interpretation
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportSingleV2_describes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportBundleV2_describes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportInputsV2_describes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportGoalV2_describes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.readExpanded_old
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportSingleV2_eq
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportBundleV2_eq
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportInputsV2_eq
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportGoalV2_eq
