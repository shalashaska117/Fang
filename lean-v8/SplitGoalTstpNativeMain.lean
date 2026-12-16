/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The TSTP exporter of `GoalDocumentNamedNativeMain.lean` with version-9 split certificates in every mode. The
   cited modes `--bundle-goal` and `--bundle-inputs` print the split document of `SplitCitedDocument` when the
   certificate after the premise line has version token 9, and the version-8 cited document otherwise
   (`render_not_nine`). The single-file modes print the split documents of `SplitSingleDocument` for version-9 texts
   and the version-8 documents otherwise. Exit codes: 0 document, 2 invalid file,
   4 resource limit, 7 export error, 64 usage, 74 I/O error. -/
import NamedGoalDocumentDepth
import NamedInputsDocument
import NativeLimits
import Fang.BoundedInput
import CitedDocumentNativeCore
import SplitCitedDocument
import SplitSingleDocument

open Aeneas Aeneas.Std

namespace FangSplitGoalTstpNative
open Fang.TptpCandidate Roles.Bundle Roles.Bundle.V3 Roles.Bundle.V3.Depth

def byteLimit : Nat := Fang.NativeLimits.byteLimit

def namingThreshold : Usize := { bv := BitVec.ofNat _ Fang.NativeLimits.namingThreshold }

def usage : String :=
  "usage: fang-split-goal-tstp-v2 INPUT CERTIFICATE GOAL FILE-NAME | --inputs INPUT CERTIFICATE FILE-NAME | --bundle-goal GOAL CERTIFICATE ROOT PATH FILE [ROOT PATH FILE]... | --bundle-inputs CERTIFICATE ROOT PATH FILE [ROOT PATH FILE]..."

def reject (code : UInt32) (message : String) : IO UInt32 := do
  (← IO.getStderr).putStrLn message
  return code

def readBytes (path label : String) (limit : Nat) : IO (Except (UInt32 × String) ByteArray) := do
  let bytes ← IO.FS.withFile path .read fun handle =>
    Fang.Runtime.readAtMost handle (limit + 1)
  if bytes.size > limit then return .error (4, s!"resource.bytes.{label}")
  return .ok bytes

def readText (path label : String) (limit : Nat) : IO (Except (UInt32 × String) String) := do
  match ← readBytes path label limit with
  | .error error => return .error error
  | .ok bytes =>
    let some text := String.fromUTF8? bytes | return .error (2, s!"invalid-utf8.{label}")
    if bytes.data.any (fun byte => byte == 0 || byte.toNat > 127) then
      return .error (2, s!"unsupported-byte.{label}")
    return .ok text

def parseGoal (text : String) : Option Nat :=
  if text.isEmpty || !text.all Char.isDigit || (text.length > 1 && text.front == '0') then none
  else text.toNat?

/-- The cited modes: the split document for a version-9 certificate, the version-8 document otherwise. -/
def render (task : FangCitedDocumentNative.Task) (files : List (FullFof.Coverage.Key × List UInt8))
    (envelope : String) : Except String String := do
  let some parsed := FangSignedBundleNativeV6.splitPremises envelope
    | .error "export-error: cited certificate envelope is required"
  let (cited, proof) ← parsed.mapError (fun _ => "export-error: invalid cited certificate envelope")
  let frame := frameBundleHashed Fang.NativeLimits.declarationLimit Fang.NativeLimits.formulaDepthLimit
  let threshold : Usize := { bv := BitVec.ofNat _ Fang.NativeLimits.namingThreshold }
  match task with
  | .goal index =>
    SplitCitedDocument.exportGoalDocument frame Fang.NativeLimits.formulaDepthLimit files
      Fang.NativeLimits.byteLimit index cited proof Fang.NativeLimits.replayLimits threshold
      Fang.NativeLimits.maximumPredicates Fang.NativeLimits.maximumLiterals
  | .inputs =>
    SplitCitedDocument.exportInputsDocument frame Fang.NativeLimits.formulaDepthLimit files
      Fang.NativeLimits.byteLimit cited proof Fang.NativeLimits.replayLimits threshold
      Fang.NativeLimits.maximumPredicates Fang.NativeLimits.maximumLiterals

/-- Every envelope whose certificate does not have version token 9 gets the version-8 exporter's result. -/
theorem render_not_nine {task files envelope}
    (other : ∀ cited proof, FangSignedBundleNativeV6.splitPremises envelope = some (.ok (cited, proof)) →
      Fang.SplitCertificateInput.versionNine proof = false) :
    render task files envelope = FangCitedDocumentNative.render task files envelope := by
  unfold render FangCitedDocumentNative.render
  cases premises : FangSignedBundleNativeV6.splitPremises envelope with
  | none => rfl
  | some parsed =>
    cases parsed with
    | error failure => rfl
    | ok pair =>
      obtain ⟨cited, proof⟩ := pair
      have version := other cited proof premises
      cases task with
      | goal index =>
        simp only [Except.mapError, Bind.bind, Except.bind]
        exact SplitCitedDocument.exportGoalDocument_not_nine version
      | inputs =>
        simp only [Except.mapError, Bind.bind, Except.bind]
        exact SplitCitedDocument.exportInputsDocument_not_nine version

def runCited (task : FangCitedDocumentNative.Task) (proofPath : String) (fileArguments : List String) :
    IO UInt32 := do
  match ← FangSignedBundleNativeV6.readText Fang.NativeLimits.certificateLimit proofPath with
  | .error error =>
    let outcome := FangSignedBundleNativeV6.readMessage "certificate" error
    reject outcome.1 outcome.2
  | .ok envelope =>
    match ← FangSignedBundleNativeV6.readFiles fileArguments 0 with
    | .error error => reject error.1 error.2
    | .ok files =>
      match render task files envelope with
      | .error message => reject (if message.startsWith "resource-exhaustion" then 4 else 7) message
      | .ok document =>
        IO.print document
        return 0

def run (inputPath proofPath : String) (goal : Nat) (file : String) : IO UInt32 := do
  match ← readBytes inputPath "input" byteLimit with
  | .error (code, message) => reject code message
  | .ok input =>
    match ← readText proofPath "certificate" Fang.NativeLimits.certificateLimit with
    | .error (code, message) => reject code message
    | .ok proof =>
      match Fang.TptpCandidate.SplitSingleDocument.exportGoalDocument Fang.NativeLimits.declarationLimit
          Fang.NativeLimits.formulaDepthLimit input.data.toList byteLimit goal proof Fang.NativeLimits.replayLimits
          namingThreshold Fang.NativeLimits.maximumPredicates Fang.NativeLimits.maximumLiterals file with
      | .error message => reject (if message.startsWith "resource-exhaustion" then 4 else 7) message
      | .ok text =>
        IO.print text
        return 0

def runInputs (inputPath proofPath : String) (file : String) : IO UInt32 := do
  match ← readBytes inputPath "input" byteLimit with
  | .error (code, message) => reject code message
  | .ok input =>
    match ← readText proofPath "certificate" Fang.NativeLimits.certificateLimit with
    | .error (code, message) => reject code message
    | .ok proof =>
      match Fang.TptpCandidate.SplitSingleDocument.exportInputsDocument Fang.NativeLimits.declarationLimit
          Fang.NativeLimits.formulaDepthLimit input.data.toList byteLimit proof Fang.NativeLimits.replayLimits
          namingThreshold Fang.NativeLimits.maximumPredicates Fang.NativeLimits.maximumLiterals file with
      | .error message => reject (if message.startsWith "resource-exhaustion" then 4 else 7) message
      | .ok text =>
        IO.print text
        return 0

end FangSplitGoalTstpNative

def main (args : List String) : IO UInt32 := do
  if let "--bundle-goal" :: goalText :: proofPath :: fileArguments@(_ :: _) := args then
    let some goal := FangSplitGoalTstpNative.parseGoal goalText
      | return ← FangSplitGoalTstpNative.reject 64 FangSplitGoalTstpNative.usage
    try
      return ← FangSplitGoalTstpNative.runCited (.goal goal) proofPath fileArguments
    catch error =>
      return ← FangSplitGoalTstpNative.reject 74 ("io-error: " ++ error.toString)
  if let "--bundle-inputs" :: proofPath :: fileArguments@(_ :: _) := args then
    try
      return ← FangSplitGoalTstpNative.runCited .inputs proofPath fileArguments
    catch error =>
      return ← FangSplitGoalTstpNative.reject 74 ("io-error: " ++ error.toString)
  if let ["--inputs", inputPath, proofPath, file] := args then
    try
      return ← FangSplitGoalTstpNative.runInputs inputPath proofPath file
    catch error =>
      return ← FangSplitGoalTstpNative.reject 74 ("io-error: " ++ error.toString)
  let [inputPath, proofPath, goalText, file] := args | do
    return ← FangSplitGoalTstpNative.reject 64 FangSplitGoalTstpNative.usage
  let some goal := FangSplitGoalTstpNative.parseGoal goalText | do
    return ← FangSplitGoalTstpNative.reject 64 FangSplitGoalTstpNative.usage
  try
    FangSplitGoalTstpNative.run inputPath proofPath goal file
  catch error =>
    FangSplitGoalTstpNative.reject 74 ("io-error: " ++ error.toString)
