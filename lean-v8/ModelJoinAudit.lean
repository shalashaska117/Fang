/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The endpoints of `ModelJoinEntries`, the agreement theorems of `ModelJoin` and the bounds of `ModelJoinTables`
   restated with their exact types, and the axioms of every theorem of the three modules. Each must use only
   `propext`, `Classical.choice` and `Quot.sound`. -/
import ModelJoinEntries
import ModelJoinExport

namespace Fang.TptpCandidate.FullFof.Model.Fast.JoinAudit

open Fang.TptpCandidate.FullFof
open Fang.TptpCandidate.FullFof.Model
open Fang.TptpCandidate.FullFof.Model.Fast

/-! What acceptance proves, on each path. -/

example {limits : Limits} {work : Nat} {declarationLimit : Nat} {bytes : List UInt8} {maximumBytes : Nat}
    {certificate : String}
    (accepted : acceptsSingleV3 limits work declarationLimit bytes maximumBytes certificate = .ok ()) :
    CnfBoolean.BytesSatisfiable bytes maximumBytes :=
  acceptsSingleV3_satisfiable accepted

example {limits : Limits} {work : Nat} {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat}
    {certificate : String}
    (accepted : acceptsBundleV3 limits work Coverage.BundleLimit.limited files maximumBytes certificate = .ok ()) :
    Coverage.FramerLimit.ByteBundleSatisfiable Coverage.BundleLimit.limitedSpecification files maximumBytes
      Coverage.BundleV8.bundleFuel :=
  acceptsBundleV3_satisfiable accepted

example {limits : Limits} {work : Nat} {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat}
    {certificate : String}
    (accepted : acceptsInputsV3 limits work Roles.Bundle.V3.limited files maximumBytes certificate = .ok ()) :
    Roles.Bundle.V3.ByteInputsSatisfiable Roles.Bundle.V3.limitedSpecification files maximumBytes
      Roles.Bundle.bundleFuel :=
  acceptsInputsV3_satisfiable accepted

example {limits : Limits} {work : Nat} {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat}
    {certificate : String} {item : Coverage.Item}
    (accepted : acceptsGoalV3 limits work Roles.Bundle.V3.limited files maximumBytes index certificate = .ok item) :
    Roles.Bundle.V3.GoalCountermodel Roles.Bundle.V3.limitedSpecification files maximumBytes
      Roles.Bundle.bundleFuel item :=
  acceptsGoalV3_countermodel accepted

/-! Without folded tables, the new entries return the old results, errors included, whenever the old entries finish
within the steps the new check leaves, and otherwise the old result or a resource refusal. -/

example {limits : Limits} {work : Nat} {declarationLimit : Nat} {bytes : List UInt8} {maximumBytes : Nat}
    {certificate : String} (old : oldFormatJ certificate = true)
    (finished : acceptsSingle { limits with maximumWork := limits.maximumWork - work }
      declarationLimit bytes maximumBytes certificate ≠ .error .work) :
    acceptsSingleV3 limits work declarationLimit bytes maximumBytes certificate =
      acceptsSingle limits declarationLimit bytes maximumBytes certificate :=
  acceptsSingleV3_eq old finished

example {limits : Limits} {work : Nat} {frame : Coverage.FramerLimit.Frame} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes : Nat} {certificate : String} (old : oldFormatJ certificate = true)
    (finished : acceptsBundle { limits with maximumWork := limits.maximumWork - work }
      frame files maximumBytes certificate ≠ .error .work) :
    acceptsBundleV3 limits work frame files maximumBytes certificate =
      acceptsBundle limits frame files maximumBytes certificate :=
  acceptsBundleV3_eq old finished

example {limits : Limits} {work : Nat} {frame : Roles.Bundle.V3.Frame} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes : Nat} {certificate : String} (old : oldFormatJ certificate = true)
    (finished : acceptsInputs { limits with maximumWork := limits.maximumWork - work }
      frame files maximumBytes certificate ≠ .error .work) :
    acceptsInputsV3 limits work frame files maximumBytes certificate =
      acceptsInputs limits frame files maximumBytes certificate :=
  acceptsInputsV3_eq old finished

example {limits : Limits} {work : Nat} {frame : Roles.Bundle.V3.Frame} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes index : Nat} {certificate : String} (old : oldFormatJ certificate = true)
    (finished : acceptsGoal { limits with maximumWork := limits.maximumWork - work }
      frame files maximumBytes index certificate ≠ .error .work) :
    acceptsGoalV3 limits work frame files maximumBytes index certificate =
      acceptsGoal limits frame files maximumBytes index certificate :=
  acceptsGoalV3_eq old finished

example {limits : Limits} {work : Nat} {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat}
    {certificate : String} {item : Coverage.Item}
    (accepted : acceptsGoalV3 limits work Roles.Bundle.V3.limited files maximumBytes index certificate = .ok item) :
    Roles.Bundle.V3.ByteCounterSatisfiable Roles.Bundle.V3.limitedSpecification files maximumBytes
      Roles.Bundle.bundleFuel :=
  acceptsGoalV3_counterSatisfiable accepted

example {limits : Limits} {work : Nat} {declarationLimit : Nat} {bytes : List UInt8} {maximumBytes : Nat}
    {certificate : String} (old : oldFormatJ certificate = true)
    (finished : acceptsSingle limits declarationLimit bytes maximumBytes certificate ≠ .error .work) :
    acceptsSingleV3 limits work declarationLimit bytes maximumBytes certificate =
        acceptsSingle limits declarationLimit bytes maximumBytes certificate ∨
      acceptsSingleV3 limits work declarationLimit bytes maximumBytes certificate = .error .work :=
  acceptsSingleV3_settle old finished

/-! The join decides a statement as its semantics, and agrees with the evaluation of every assignment. -/

example {model : CModel} {formula : Formula} {fuel : Nat} {result : Bool} {rest : Nat}
    (decided : sentenceStepsJ model formula fuel = .value result rest) :
    result = true ↔ ∀ valuation, formula.Holds model.lookup.interpretation valuation :=
  sentenceStepsJ_iff decided

example (model : CModel) (formula : Formula) (fuel : Nat) :
    sentenceStepsJ model formula fuel = .scope ↔ formulaWithin (freeVariables formula) formula = false :=
  sentenceStepsJ_scope model formula fuel

example (model : FiniteModel) (formulas : List Formula) (index fuel fuel' : Nat) :
    Agree (Model.checkSteps model index formulas fuel) (checkStepsJ (embed model) index formulas fuel') :=
  checkStepsJ_agree model formulas index fuel fuel'

/-! A predicate read true has a fitting entry, so the join meets every assignment that makes its guards true. -/

example (model : CModel) (label : String) (arguments : List model.lookup.Element) {entries : List Pattern}
    (found : entriesOf model (label, arguments.length) = some entries)
    (reads : model.predicate label arguments = true) :
    ∃ pattern ∈ entries, Fits pattern (arguments.map Fin.val) :=
  entriesOf_complete model label arguments found reads

/-! Entries tables: both bounds refuse with the cell error before any tuple is read, and a certificate without folded or
entries tables is read as by `ModelCertificate`. -/

example (base line arity : Nat) (tokens : List String) (large : maximumEntryArity < arity) :
    parseEntries base line arity tokens = .error (.cells line) :=
  parseEntries_arity base line arity tokens large

example (base line arity : Nat) (countToken : String) (groups : List String) (count : Nat) (positive : arity ≠ 0)
    (small : arity ≤ maximumEntryArity) (parsed : parseNumber countToken = some count) (large : maximumEntries < count) :
    parseEntries base line arity (countToken :: groups) = .error (.cells line) :=
  parseEntries_count base line arity countToken groups count positive small parsed large

example : maximumEntries = 65536 ∧ maximumEntryArity = 12 := ⟨rfl, rfl⟩

example {limits : Limits} {text : String} {statements : List Formula} (old : oldFormatJ text = true) :
    readCertificateJ limits text statements = (readCertificate limits text statements).map embed :=
  readCertificateJ_old old

/-! Axioms. -/

#print axioms Fang.TptpCandidate.FullFof.Model.Fast.sides_spec
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.strip_closeAll
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.closed_iff
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.fits_some
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.nonzero_listed
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.plainEntries_complete
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.below_length
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.below_nil
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.below_snoc
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.mixedIndex_snoc
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.mixedDigits_mixedIndex
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.clamp_below
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.foldPattern_fits
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.foldedEntries_complete
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.entriesOf_complete
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.contains_false
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.known_iff
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.term_agree
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.terms_agree
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Extends.refl
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.Extends.trans
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.inverse_spec
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.bind_extends
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.matchTerm_extends
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.matchTerms_extends
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.matchArgument_extends
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.matchArguments_extends
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.known_eval
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.matchTerm_complete
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.matchTerms_complete
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.matchArgument_complete
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.matchArguments_complete
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.allSteps_iff
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.leaf_value
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.joinSteps_value
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.lookup_map_some
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.joinedOf_valid
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.sentenceStepsJ_iff
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.sentenceStepsJ_scope
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.checkStepsJ_sound
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.sentence_agreeJC
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.sentence_agreeJ
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.checkStepsJ_agree
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.checkAllJ_sound
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.checkAll_settleJ
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.singleJoin_holds
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.namedJoin_holds
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.goalJoin_holds
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.single_settleJ
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.named_settleJ
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.goal_tail_settleJ
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.goal_settleJ
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsSingleV3_holds
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsSingleV3_satisfiable
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsSingleV3_eq
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsSingleV3_settle
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsBundleV3_holds
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsBundleV3_satisfiable
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsBundleV3_eq
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsBundleV3_settle
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsInputsV3_holds
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsInputsV3_satisfiable
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsInputsV3_eq
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsInputsV3_settle
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsGoalV3_holds
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsGoalV3_countermodel
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsGoalV3_counterSatisfiable
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsGoalV3_eq
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.acceptsGoalV3_settle

#print axioms Fang.TptpCandidate.FullFof.Model.Fast.parseEntries_arity
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.parseEntries_count
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.parseEntries_shape
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.readCertificateJ_old
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.oldFormatJ_old
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.readModelJ_old
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.readModelJ_of_C
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.readCertificateJ_of_C
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.readCertificateJ_noEntries
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.oldFormatJ_noEntries

#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportSingleV3_of_accepted
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportBundleV3_of_accepted
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportInputsV3_of_accepted
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportGoalV3_of_accepted
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportSingleV3_fixes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportBundleV3_fixes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportInputsV3_fixes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportGoalV3_fixes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportSingleV3_models
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportBundleV3_models
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportInputsV3_models
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportGoalV3_models
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportSingleAcceptedV3_fixes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportBundleAcceptedV3_fixes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportInputsAcceptedV3_fixes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportGoalAcceptedV3_fixes
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportSingleAcceptedV3_models
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportBundleAcceptedV3_models
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportInputsAcceptedV3_models
#print axioms Fang.TptpCandidate.FullFof.Model.Fast.exportGoalAcceptedV3_models
end Fang.TptpCandidate.FullFof.Model.Fast.JoinAudit
