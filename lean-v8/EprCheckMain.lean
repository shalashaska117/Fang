/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Native EPR checker with the signed checker's command line and protocol: `--goals` lists the selected
   conjectures as the signed checker does; `--goal N CERTIFICATE` and `--inputs CERTIFICATE` print an
   acceptance line only from `EprCheck.nativeGoal` or `nativeInputs`, whose results `nativeGoal_sound` and
   `nativeInputs_sound` state on the original bytes. Rejections print one stderr line and exit nonzero. -/
import EprCheckEntry
import SignedBundleNativeV6Core

namespace FangEprCheckNative
open FangSignedBundleNativeV6
open Fang.TptpCandidate

def buildMessage : EprBundleDocument.BuildError → UInt32 × String
  | .task error => bundleMessage error
  | .certificate message => parserMessage "certificate" 3 message
  | .signature => (6, "signature-rejection")
  | .inference error => (1, "logical-rejection: " ++ reprStr error)

def check (goal : Option Nat) (files : List (FullFof.Coverage.Key × List UInt8)) (proof : String) :
    Except EprBundleDocument.BuildError String :=
  match goal with
  | none => EprCheck.nativeInputs files proof
  | some index => EprCheck.nativeGoal files index proof

def run (goal : Option Nat) (proofPath : String) (arguments : List String) : IO UInt32 := do
  match ← readText Fang.NativeLimits.certificateLimit proofPath with
  | .error error => reject (readMessage "certificate" error)
  | .ok proof =>
    match ← readFiles arguments 0 with
    | .error outcome => reject outcome
    | .ok files =>
      match check goal files proof with
      | .error error => reject (buildMessage error)
      | .ok line =>
        IO.println line
        return 0

def usage : UInt32 × String :=
  (64, "usage: fang-epr-check (--goal N CERTIFICATE | --inputs CERTIFICATE | --goals) ROOT PATH FILE [ROOT PATH FILE]...")
end FangEprCheckNative

def main (args : List String) : IO UInt32 := do
  let parsed : Option (Option Nat × String × List String) := match args with
    | "--goal" :: index :: proofPath :: rest => index.toNat?.map fun value => (some value, proofPath, rest)
    | "--inputs" :: proofPath :: rest => some (none, proofPath, rest)
    | _ => none
  match args, parsed with
  | "--goals" :: _ :: _, _ =>
    mainWithLimits Fang.NativeLimits.formulaDepthLimit Fang.NativeLimits.namingThreshold
      Fang.NativeLimits.certificateLimit args
  | _, some (goal, proofPath, files@(_ :: _)) =>
    if files.length % 3 != 0 then
      FangSignedBundleNativeV6.reject FangEprCheckNative.usage
    else
      try FangEprCheckNative.run goal proofPath files
      catch error => FangSignedBundleNativeV6.reject (74, "io-error: " ++ error.toString)
  | _, _ => FangSignedBundleNativeV6.reject FangEprCheckNative.usage
