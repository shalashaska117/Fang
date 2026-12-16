/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Native signed bundle checker that also accepts version-9 split certificates.
   Tasks without cited premises go through the split entries, which return the
   version-8 result on every text whose version token is not 9; cited tasks use
   the version-8 entries unchanged. Messages and exit codes are those of the
   version-8 checker, with one more logical rejection for split steps. -/
import SignedBundleNativeV6Core
import SplitAccept
import NativeLimits

open Aeneas Aeneas.Std

namespace FangSplitSignedNative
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

def check (maxDepth threshold : Nat) (task : Task)
    (files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)) (proof : String) :
    Except (UInt32 × String) String :=
  match task, splitPremises proof with
  | .goals, _ => pure ""
  | _, some (.error ()) => .error (3, "certificate.premises")
  | .goal index, none =>
    match V3.Depth.Named.acceptsGoalSplit (V3.Depth.frameBundleHashed Fang.NativeLimits.declarationLimit maxDepth)
        files byteLimit index proof limits { bv := BitVec.ofNat _ threshold } maximumPredicates maximumLiterals with
    | .ok item => pure s!"accepted-goal {index} item {item.1} {item.2} (native checker; compiler/runtime trusted)"
    | .error error => .error (splitMessage error)
  | .goal index, some (.ok (cited, rest)) =>
    match V3.Depth.Named.acceptsGoalCited (V3.Depth.frameBundleHashed Fang.NativeLimits.declarationLimit maxDepth)
        files byteLimit index cited rest limits { bv := BitVec.ofNat _ threshold } maximumPredicates maximumLiterals with
    | .ok item => pure s!"accepted-goal {index} item {item.1} {item.2} (native checker; compiler/runtime trusted)"
    | .error error => .error (citedMessage error)
  | .inputs, none =>
    match V3.Depth.Named.acceptsInputsSplit (V3.Depth.frameBundleHashed Fang.NativeLimits.declarationLimit maxDepth)
        files byteLimit proof limits { bv := BitVec.ofNat _ threshold } maximumPredicates maximumLiterals with
    | .ok () => pure "accepted-inputs-unsatisfiable (native checker; compiler/runtime trusted)"
    | .error error => .error (splitMessage error)
  | .inputs, some (.ok (cited, rest)) =>
    match V3.Depth.Named.acceptsInputsCited (V3.Depth.frameBundleHashed Fang.NativeLimits.declarationLimit maxDepth)
        files byteLimit cited rest limits { bv := BitVec.ofNat _ threshold } maximumPredicates maximumLiterals with
    | .ok () => pure "accepted-inputs-unsatisfiable (native checker; compiler/runtime trusted)"
    | .error error => .error (citedMessage error)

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
  (64, "usage: fang-split-signed-native (--goal N CERTIFICATE | --inputs CERTIFICATE | --goals) ROOT PATH FILE [ROOT PATH FILE]...")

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

end FangSplitSignedNative

def main (args : List String) : IO UInt32 :=
  FangSplitSignedNative.mainWithLimits Fang.NativeLimits.formulaDepthLimit Fang.NativeLimits.namingThreshold
    Fang.NativeLimits.certificateLimit args
