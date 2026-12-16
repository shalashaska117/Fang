import EprRowTyped
import SignedBundleNativeV6Core
import NativeLimits

namespace FangEprRowNative
open FangSignedBundleNativeV6
open Fang.TptpCandidate

def buildMessage : EprBundleDocument.BuildError → UInt32 × String
  | .task error => bundleMessage error
  | .certificate message => parserMessage "certificate" 3 message
  | .signature => (6, "signature-rejection")
  | .inference error => (1, "logical-rejection: " ++ reprStr error)

def errorMessage : EprBundleTyped.Error → UInt32 × String
  | .build error => buildMessage error
  | .source error => readErrorMessage error
  | .missingGoal => (5, "internal-export: prepared goal has no source row")
  | .goalFormula message => (5, "internal-export: " ++ message)
  | .document message => (if message.startsWith "resource-exhaustion" then 4 else 7, message)

def document (goal : Option Nat)
    (files : List (FullFof.Coverage.Key × List UInt8)) (proof : String) : Except EprBundleTyped.Error String :=
  let frame := Roles.Bundle.V3.Depth.frameBundleHashed Fang.NativeLimits.declarationLimit Fang.NativeLimits.formulaDepthLimit
  let threshold : Aeneas.Std.Usize := { bv := BitVec.ofNat _ Fang.NativeLimits.namingThreshold }
  match goal with
  | none => EprRowTyped.exportInputs frame Fang.NativeLimits.formulaDepthLimit
      files byteLimit proof limits threshold maximumPredicates maximumLiterals
  | some index => EprRowTyped.exportGoal frame Fang.NativeLimits.formulaDepthLimit
      files byteLimit index proof limits threshold maximumPredicates maximumLiterals

def run (goal : Option Nat) (proofPath : String) (arguments : List String) : IO UInt32 := do
  if arguments.isEmpty || arguments.length % 3 != 0 then
    return ← reject (64, "usage: expected ROOT PATH FILE triples")
  if arguments.length / 3 > 4096 then return ← reject (4, "resource.bundle.files")
  match ← readText Fang.NativeLimits.certificateLimit proofPath with
  | .error error => reject (readMessage "certificate" error)
  | .ok proof =>
    match ← readFiles arguments 0 with
    | .error error => reject error
    | .ok files =>
      match document goal files proof with
      | .error error => reject (errorMessage error)
      | .ok text =>
        (← IO.getStdout).putStr text
        return 0
end FangEprRowNative

def main (args : List String) : IO UInt32 := do
  let parsed := match args with
    | "--inputs" :: proof :: rest => some (none, proof, rest)
    | "--goal" :: index :: proof :: rest => index.toNat?.map fun value => (some value, proof, rest)
    | _ => none
  let some (goal, proof, files) := parsed |
    FangSignedBundleNativeV6.reject (64, "usage: fang-epr-bundle-tstp (--inputs | --goal N) CERTIFICATE ROOT PATH FILE...")
  try FangEprRowNative.run goal proof files
  catch error => FangSignedBundleNativeV6.reject (74, "io-error: " ++ error.toString)
