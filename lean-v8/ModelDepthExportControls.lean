/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   A depth-65 input separates the old frame from the native one. A true
   conjecture, a missing goal or a mismatched receipt must produce no text. -/
import ModelDepthExport

namespace Fang.TptpCandidate.FullFof.Model.Fast.ExportDepthControls
open Fang.TptpCandidate.FullFof.Model
open Fang.NativeLimits (declarationLimit formulaDepthLimit byteLimit)

def negations (count : Nat) : String := String.join (List.replicate count "~")

def exampleBytes (role : String) (count : Nat := 64) : List UInt8 :=
  ("fof(g," ++ role ++ "," ++ negations count ++ "p).").toUTF8.toList

def files (role : String) (count : Nat := 64) : List (Coverage.Key × List UInt8) :=
  [(⟨.base, ["depth.p"]⟩, exampleBytes role count)]

def certificate (value : Bool) : String :=
  "fang-model 1\ndomain 1\npredicate 70 0 dense " ++ (if value then "1" else "0") ++ "\nend\n"

def document (countermodel : Bool) : String :=
  (if countermodel then "% The conjecture g is false in this model.\n" else "") ++
  "fof(fang_domain,fi_domain,\n    ! [X] : X = \"e0\" ).\n" ++
  "fof(fang_predicate_1,fi_predicates,\n    " ++ (if countermodel then "~ p" else "p") ++ " ).\n"

def prints (result : Except ExportFailure String) (countermodel : Bool) : Bool :=
  match result with
  | .ok text => text == document countermodel
  | .error _ => false

def inputRefusal : Except ExportFailure String → Bool
  | .error (.document message) => message == "export-error: input"
  | _ => false

#guard inputRefusal (exportSingleAccepted defaultLimits defaultLayout declarationLimit
  (exampleBytes "axiom") byteLimit (certificate true))
#guard inputRefusal (exportInputsAccepted defaultLimits defaultLayout
  (files "axiom") byteLimit (certificate true))
#guard inputRefusal (exportGoalAccepted defaultLimits defaultLayout
  (files "conjecture") byteLimit 0 (certificate false))

#guard prints (exportSingleAcceptedD defaultLimits defaultLayout declarationLimit formulaDepthLimit
  (exampleBytes "axiom") byteLimit (certificate true)) false
#guard prints (exportSingleD defaultLimits fastWork defaultLayout declarationLimit formulaDepthLimit
  (exampleBytes "axiom") byteLimit (certificate true)) false
#guard prints (exportInputsAcceptedD defaultLimits defaultLayout formulaDepthLimit
  (files "axiom") byteLimit (certificate true)) false
#guard prints (exportInputsD defaultLimits fastWork defaultLayout formulaDepthLimit
  (files "axiom") byteLimit (certificate true)) false
#guard prints (exportGoalAcceptedD defaultLimits defaultLayout formulaDepthLimit
  (files "conjecture") byteLimit 0 (certificate false)) true
#guard prints (exportGoalD defaultLimits fastWork defaultLayout formulaDepthLimit
  (files "conjecture") byteLimit 0 (certificate false)) true

#guard inputRefusal (exportGoalAcceptedD defaultLimits defaultLayout formulaDepthLimit
  (files "conjecture") byteLimit 1 (certificate false))
#guard inputRefusal (exportInputsAcceptedD defaultLimits defaultLayout 65
  (files "axiom" 65) byteLimit (certificate true))
#guard match exportGoalD defaultLimits fastWork defaultLayout formulaDepthLimit
    (files "conjecture") byteLimit 0 (certificate true) with
  | .error (.check .goalHolds) => true
  | _ => false

def guardedGoal (hash : String) (goal : Nat) : Except ExportFailure String :=
  let inputHash := Fang.Sha256.hex (ByteArray.mk (exampleBytes "conjecture").toArray) ++ " base depth.p"
  let record : AcceptanceRecord := {
    checker := String.ofList (List.replicate 64 '0')
    task := "goal 0"
    verdict := "accepted-countermodel-goal 0 item 0 0" ++ trustedSuffix
    certificate := Fang.Sha256.hex (certificate false).toUTF8
    inputs := [inputHash] }
  guarded (recordAgrees record ("goal " ++ toString goal) (some goal) hash [inputHash]) fun _ =>
    exportGoalAcceptedD defaultLimits defaultLayout formulaDepthLimit
      (files "conjecture") byteLimit goal (certificate false)

def recordRefusal : Except ExportFailure String → Bool
  | .error (.document message) => message == "export-error: acceptance record"
  | _ => false

#guard prints (guardedGoal (Fang.Sha256.hex (certificate false).toUTF8) 0) true
#guard recordRefusal (guardedGoal (Fang.Sha256.hex (certificate true).toUTF8) 0)
#guard recordRefusal (guardedGoal (Fang.Sha256.hex (certificate false).toUTF8) 1)

end Fang.TptpCandidate.FullFof.Model.Fast.ExportDepthControls
