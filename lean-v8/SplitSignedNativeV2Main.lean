/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Native signed bundle checker that accepts version-9 split certificates on every task: tasks without cited
   premises through `acceptsGoalSplit` and `acceptsInputsSplit`, cited tasks through `acceptsGoalCitedSplit` and
   `acceptsInputsCitedSplit`. Messages and exit codes are those of `SignedBundleNativeV6Core.check`, with one more
   logical rejection for split steps; `check_not_nine` states that every certificate whose version token is not 9
   gets exactly that function's outcome. -/
import SignedBundleNativeV6Core
import SplitRoutes
import NativeLimits

open Aeneas Aeneas.Std

namespace FangSplitSignedNativeV2
open FangSignedBundleNativeV6
open Fang.TptpCandidate.FullFof.Integration
open Fang.TptpCandidate.Roles.Signed
open Fang.TptpCandidate.Roles.Bundle
open Fang.TptpCandidate.Roles.Bundle.V2

def splitErrorText : Fang.Equality.Split.Error → String
  | .trace error => reprStr error
  | .definitions => "definitions"
  | .undefined symbol => "undefined-name:" ++ toString symbol
  | .component => "component"
  | .split => "split"

def certificateMessage : Fang.SplitCertificateInput.CertificateError → UInt32 × String
  | .legacy error => errorMessage (.certificate error)
  | .certificate message => parserMessage "certificate" 3 message
  | .signature => (6, "signature-rejection")
  | .split error => (1, "logical-rejection: " ++ splitErrorText error)

def splitMessage : V3.Depth.Named.SplitAcceptError → UInt32 × String
  | .task error => bundleMessage error
  | .certificate error => certificateMessage error

def citedSplitMessage : V3.Depth.Named.CitedSplitAcceptError → UInt32 × String
  | .task (.task error) => bundleMessage error
  | .task (.citation item) => (3, s!"certificate.premises.citation:{item.1}:{item.2}")
  | .certificate error => certificateMessage error

theorem splitMessage_legacy (error : V3.Depth.Named.AcceptError) :
    splitMessage (V3.Depth.Named.legacyError error) = errorMessage error := by
  cases error <;> rfl

theorem citedSplitMessage_legacy (error : V3.Depth.Named.CitedAcceptError) :
    citedSplitMessage (V3.Depth.Named.citedLegacyError error) = citedMessage error := by
  cases error with
  | task error => cases error <;> rfl
  | certificate error => rfl

def goalLine (index : Nat) (item : Fang.TptpCandidate.FullFof.Coverage.Item) : String :=
  s!"accepted-goal {index} item {item.1} {item.2} (native checker; compiler/runtime trusted)"

def inputsLine : String := "accepted-inputs-unsatisfiable (native checker; compiler/runtime trusted)"

def check (maxDepth threshold : Nat) (task : Task)
    (files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)) (proof : String) :
    Except (UInt32 × String) String :=
  match task, splitPremises proof with
  | .goals, _ => pure ""
  | _, some (.error ()) => .error (3, "certificate.premises")
  | .goal index, none =>
    match V3.Depth.Named.acceptsGoalSplit (V3.Depth.frameBundleHashed Fang.NativeLimits.declarationLimit maxDepth)
        files byteLimit index proof limits { bv := BitVec.ofNat _ threshold } maximumPredicates maximumLiterals with
    | .ok item => pure (goalLine index item)
    | .error error => .error (splitMessage error)
  | .goal index, some (.ok (cited, rest)) =>
    match V3.Depth.Named.acceptsGoalCitedSplit
        (V3.Depth.frameBundleHashed Fang.NativeLimits.declarationLimit maxDepth)
        files byteLimit index cited rest limits { bv := BitVec.ofNat _ threshold } maximumPredicates
        maximumLiterals with
    | .ok item => pure (goalLine index item)
    | .error error => .error (citedSplitMessage error)
  | .inputs, none =>
    match V3.Depth.Named.acceptsInputsSplit (V3.Depth.frameBundleHashed Fang.NativeLimits.declarationLimit maxDepth)
        files byteLimit proof limits { bv := BitVec.ofNat _ threshold } maximumPredicates maximumLiterals with
    | .ok () => pure inputsLine
    | .error error => .error (splitMessage error)
  | .inputs, some (.ok (cited, rest)) =>
    match V3.Depth.Named.acceptsInputsCitedSplit
        (V3.Depth.frameBundleHashed Fang.NativeLimits.declarationLimit maxDepth)
        files byteLimit cited rest limits { bv := BitVec.ofNat _ threshold } maximumPredicates maximumLiterals with
    | .ok () => pure inputsLine
    | .error error => .error (citedSplitMessage error)

/-- The certificate a task checks: the text after the premise line when there is one, else the whole text. -/
def certificateText (proof : String) : String :=
  match splitPremises proof with
  | some (.ok (_, rest)) => rest
  | _ => proof

/-- Every certificate whose version token is not 9 gets the outcome of the version-8 signed checker. -/
theorem check_not_nine {maxDepth threshold : Nat} {task : Task}
    {files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)} {proof : String}
    (other : Fang.SplitCertificateInput.versionNine (certificateText proof) = false) :
    check maxDepth threshold task files proof = FangSignedBundleNativeV6.check maxDepth threshold task files proof := by
  unfold certificateText at other
  unfold check FangSignedBundleNativeV6.check
  cases task with
  | goals => rfl
  | goal index =>
    cases premises : splitPremises proof with
    | none =>
      simp only [premises] at other
      simp only [V3.Depth.Named.acceptsGoalSplit_not_nine other]
      cases V3.Depth.Named.acceptsGoal (V3.Depth.frameBundleHashed Fang.NativeLimits.declarationLimit maxDepth)
          files byteLimit index proof limits { bv := BitVec.ofNat _ threshold } maximumPredicates maximumLiterals with
      | error error => simp only [Except.mapError, splitMessage_legacy]
      | ok item => rfl
    | some parsed =>
      cases parsed with
      | error failure => rfl
      | ok pair =>
        obtain ⟨cited, rest⟩ := pair
        simp only [premises] at other
        simp only [V3.Depth.Named.acceptsGoalCitedSplit_not_nine other]
        cases V3.Depth.Named.acceptsGoalCited
            (V3.Depth.frameBundleHashed Fang.NativeLimits.declarationLimit maxDepth)
            files byteLimit index cited rest limits { bv := BitVec.ofNat _ threshold } maximumPredicates
            maximumLiterals with
        | error error => simp only [Except.mapError, citedSplitMessage_legacy]
        | ok item => rfl
  | inputs =>
    cases premises : splitPremises proof with
    | none =>
      simp only [premises] at other
      simp only [V3.Depth.Named.acceptsInputsSplit_not_nine other]
      cases V3.Depth.Named.acceptsInputs (V3.Depth.frameBundleHashed Fang.NativeLimits.declarationLimit maxDepth)
          files byteLimit proof limits { bv := BitVec.ofNat _ threshold } maximumPredicates maximumLiterals with
      | error error => simp only [Except.mapError, splitMessage_legacy]
      | ok value => rfl
    | some parsed =>
      cases parsed with
      | error failure => rfl
      | ok pair =>
        obtain ⟨cited, rest⟩ := pair
        simp only [premises] at other
        simp only [V3.Depth.Named.acceptsInputsCitedSplit_not_nine other]
        cases V3.Depth.Named.acceptsInputsCited
            (V3.Depth.frameBundleHashed Fang.NativeLimits.declarationLimit maxDepth)
            files byteLimit cited rest limits { bv := BitVec.ofNat _ threshold } maximumPredicates
            maximumLiterals with
        | error error => simp only [Except.mapError, citedSplitMessage_legacy]
        | ok value => rfl

def run (maxDepth threshold certificateBytes : Nat) (task : Task) (proofPath : String)
    (fileArguments : List String) : IO UInt32 := do
  if let .goals := task then
    match ← readFiles fileArguments 0 with
    | .error outcome => return ← reject outcome
    | .ok files =>
      match goals maxDepth files with
      | .error error => return ← reject (readErrorMessage error)
      | .ok text =>
        IO.print text
        return 0
  match ← readText certificateBytes proofPath with
  | .error error => reject (readMessage "certificate" error)
  | .ok proof =>
    match ← readFiles fileArguments 0 with
    | .error outcome => reject outcome
    | .ok files =>
      match check maxDepth threshold task files proof with
      | .error outcome => reject outcome
      | .ok line =>
        IO.println line
        return 0

def usage : UInt32 × String :=
  (64, "usage: fang-split-signed-native-v2 (--goal N CERTIFICATE | --inputs CERTIFICATE | --goals) ROOT PATH FILE [ROOT PATH FILE]...")

def mainWithLimits (maxDepth threshold certificateBytes : Nat) (args : List String) : IO UInt32 := do
  let parsed : Option (Task × String × List String) := match args with
    | "--goal" :: index :: proofPath :: rest => index.toNat?.map fun value => (.goal value, proofPath, rest)
    | "--inputs" :: proofPath :: rest => some (.inputs, proofPath, rest)
    | "--goals" :: rest => some (.goals, "", rest)
    | _ => none
  let some (task, proofPath, fileArguments@(_ :: _)) := parsed | reject usage
  try
    run maxDepth threshold certificateBytes task proofPath fileArguments
  catch error =>
    reject (74, "io-error: " ++ error.toString)

end FangSplitSignedNativeV2

def main (args : List String) : IO UInt32 :=
  FangSplitSignedNativeV2.mainWithLimits Fang.NativeLimits.formulaDepthLimit Fang.NativeLimits.namingThreshold
    Fang.NativeLimits.certificateLimit args
