/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The EPR check entry in the launcher's checker protocol. An acceptance line is produced only from a
   successful `EprBundleTyped.buildGoal` or `buildInputs`, and each line implies its meaning on the
   original bytes: `GoalEntailed` for the printed item, `ByteUnsatisfiable` for the inputs task. -/
import EprBundleTyped
import NativeLimits

namespace Fang.TptpCandidate.EprCheck
open Aeneas.Std FullFof Roles.Bundle Roles.Bundle.V3 Roles.Bundle.V3.Depth

/-- The suffix every accepted line of the installed checkers carries. -/
def trust : String := " (native checker; compiler/runtime trusted)"

def goalLine (index : Nat) (item : Coverage.Item) : String :=
  s!"accepted-goal {index} item {item.1} {item.2}" ++ trust

def inputsLine : String := "accepted-inputs-unsatisfiable" ++ trust

def checkGoal (frame : Frame) (files : List (Coverage.Key × List UInt8)) (maximumBytes index : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) :
    Except EprBundleDocument.BuildError String :=
  (EprBundleTyped.buildGoal frame files maximumBytes index proof limits threshold maximumPredicates
    maximumLiterals).map fun output => goalLine index output.prepared.item

def checkInputs (frame : Frame) (files : List (Coverage.Key × List UInt8)) (maximumBytes : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) :
    Except EprBundleDocument.BuildError String :=
  (EprBundleTyped.buildInputs frame files maximumBytes proof limits threshold maximumPredicates
    maximumLiterals).map fun _ => inputsLine

theorem checkGoal_sound {frame : Frame} (frameSound : Roles.Bundle.V3.Depth.FrameSound frame)
    {files maximumBytes index proof limits threshold maximumPredicates maximumLiterals line}
    (success : checkGoal frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals =
      .ok line) :
    ∃ item, line = goalLine index item ∧ GoalEntailed frame files maximumBytes bundleFuel item := by
  cases built : EprBundleTyped.buildGoal frame files maximumBytes index proof limits threshold maximumPredicates
      maximumLiterals with
  | error reason => simp [checkGoal, built, Except.map] at success
  | ok output =>
    simp only [checkGoal, built, Except.map, Except.ok.injEq] at success
    exact ⟨output.prepared.item, success.symm,
      EprBundleDocument.build_entails frameSound (EprBundleTyped.buildGoal_refines built)⟩

theorem checkInputs_sound {frame : Frame} (frameSound : Roles.Bundle.V3.Depth.FrameSound frame)
    {files maximumBytes proof limits threshold maximumPredicates maximumLiterals line}
    (success : checkInputs frame files maximumBytes proof limits threshold maximumPredicates maximumLiterals =
      .ok line) :
    line = inputsLine ∧ ByteUnsatisfiable frame files maximumBytes bundleFuel := by
  cases built : EprBundleTyped.buildInputs frame files maximumBytes proof limits threshold maximumPredicates
      maximumLiterals with
  | error reason => simp [checkInputs, built, Except.map] at success
  | ok output =>
    simp only [checkInputs, built, Except.map, Except.ok.injEq] at success
    exact ⟨success.symm,
      EprBundleDocument.Inputs.build_unsat frameSound (EprBundleTyped.buildInputs_refines built)⟩

/-- The product frame, naming threshold and limits the native entry uses. -/
def nativeFrame : Frame :=
  frameBundleHashed Fang.NativeLimits.declarationLimit Fang.NativeLimits.formulaDepthLimit

def nativeThreshold : Usize := { bv := BitVec.ofNat _ Fang.NativeLimits.namingThreshold }

def nativeGoal (files : List (Coverage.Key × List UInt8)) (index : Nat) (proof : String) :
    Except EprBundleDocument.BuildError String :=
  checkGoal nativeFrame files Fang.NativeLimits.byteLimit index proof Fang.NativeLimits.replayLimits nativeThreshold
    Fang.NativeLimits.maximumPredicates Fang.NativeLimits.maximumLiterals

def nativeInputs (files : List (Coverage.Key × List UInt8)) (proof : String) :
    Except EprBundleDocument.BuildError String :=
  checkInputs nativeFrame files Fang.NativeLimits.byteLimit proof Fang.NativeLimits.replayLimits nativeThreshold
    Fang.NativeLimits.maximumPredicates Fang.NativeLimits.maximumLiterals

/-- A goal line printed by the native entry states entailment of that item on the original bytes. -/
theorem nativeGoal_sound {files index proof line} (success : nativeGoal files index proof = .ok line) :
    ∃ item, line = goalLine index item ∧
      GoalEntailed nativeFrame files Fang.NativeLimits.byteLimit bundleFuel item :=
  checkGoal_sound (frameBundleHashed_sound _ _) success

/-- The inputs line printed by the native entry states unsatisfiability of the original bytes. -/
theorem nativeInputs_sound {files proof line} (success : nativeInputs files proof = .ok line) :
    line = inputsLine ∧ ByteUnsatisfiable nativeFrame files Fang.NativeLimits.byteLimit bundleFuel :=
  checkInputs_sound (frameBundleHashed_sound _ _) success

#print axioms checkGoal_sound
#print axioms checkInputs_sound
#print axioms nativeGoal_sound
#print axioms nativeInputs_sound
end Fang.TptpCandidate.EprCheck
