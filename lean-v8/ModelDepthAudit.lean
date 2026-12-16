/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The endpoints of `ModelDepthEntries` restated with their exact types at the native formula height, and the axioms of
   every theorem of the module. Each must use only `propext`, `Classical.choice` and `Quot.sound`. -/
import ModelDepthEntries
import NativeLimits

namespace Fang.TptpCandidate.FullFof.Model.Fast.DepthAudit

open Fang.TptpCandidate.FullFof
open Fang.TptpCandidate.FullFof.Model
open Fang.TptpCandidate.FullFof.Model.Fast

/-! What acceptance proves, on each path the native checker reads at `formulaDepthLimit`. -/

example {limits : Limits} {work : Nat} {bytes : List UInt8} {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsSingleD limits work Fang.NativeLimits.declarationLimit Fang.NativeLimits.formulaDepthLimit
      bytes maximumBytes certificate = .ok ()) :
    CnfBoolean.BytesSatisfiable bytes maximumBytes :=
  acceptsSingleD_satisfiable accepted

example {limits : Limits} {work : Nat} {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat}
    {certificate : String}
    (accepted : acceptsInputsV3 limits work
      (depthFrame Fang.NativeLimits.declarationLimit Fang.NativeLimits.formulaDepthLimit) files maximumBytes
      certificate = .ok ()) :
    Roles.Bundle.V3.ByteInputsSatisfiable
      (depthSpecification Fang.NativeLimits.declarationLimit Fang.NativeLimits.formulaDepthLimit) files maximumBytes
      Roles.Bundle.bundleFuel :=
  acceptsInputsD_satisfiable accepted

example {limits : Limits} {work : Nat} {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat}
    {certificate : String} {item : Coverage.Item}
    (accepted : acceptsGoalV3 limits work
      (depthFrame Fang.NativeLimits.declarationLimit Fang.NativeLimits.formulaDepthLimit) files maximumBytes index
      certificate = .ok item) :
    Roles.Bundle.V3.GoalCountermodel
      (depthSpecification Fang.NativeLimits.declarationLimit Fang.NativeLimits.formulaDepthLimit) files maximumBytes
      Roles.Bundle.bundleFuel item :=
  acceptsGoalD_countermodel accepted

/-! At height 64 the entries and the frame are the V3 ones. -/

example (limits : Limits) (work declarationLimit : Nat) :
    acceptsSingleD limits work declarationLimit 64 = acceptsSingleV3 limits work declarationLimit :=
  acceptsSingleD_accepted limits work declarationLimit

example (declarationLimit : Nat) :
    depthFrame declarationLimit 64 = Roles.Bundle.V3.frameBundleHashed declarationLimit :=
  depthFrame_accepted declarationLimit

#print axioms acceptsSingleD_holds
#print axioms acceptsSingleD_satisfiable
#print axioms decodeBytesLimitedD_at_64
#print axioms acceptsSingleD_accepted
#print axioms depthFrame_eq
#print axioms depthSpecification_sound
#print axioms depthFrame_accepted
#print axioms acceptsInputsD_satisfiable
#print axioms acceptsGoalD_countermodel
#print axioms acceptsGoalD_counterSatisfiable

end Fang.TptpCandidate.FullFof.Model.Fast.DepthAudit
