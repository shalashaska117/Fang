/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The axiom bundle TSTP exporter of `BundleTstpLimitNativeMain.lean` with version-9 split certificates: the split document of `SplitRouteDocument.exportBundleDocument` for a text whose version token is 9, the version-8 document otherwise (`exportBundleDocument_not_nine`). Frame, readers, limits and exit codes are those of the version-8 exporter. -/
import SplitRouteDocument
import Fang.BoundedInput

open Aeneas Aeneas.Std

namespace FangSplitBundleTstpNative

open Fang.TptpCandidate.FullFof.Coverage (Key Root)

/-- The limits of the native bundle checker. -/
def limits : FangOriginalReplay.Limits := Fang.NativeLimits.replayLimits
def maximumPredicates : Usize := Fang.NativeLimits.maximumPredicates
def maximumLiterals : Usize := Fang.NativeLimits.maximumLiterals
def byteLimit : Nat := Fang.NativeLimits.byteLimit

def certificateLimit : Nat := Fang.NativeLimits.certificateLimit

/-- Total bytes over all bundle files, as in the bundle checker. -/
def bundleLimit : Nat := 4 * byteLimit

def reject (code : UInt32) (message : String) : IO UInt32 := do
  (← IO.getStderr).putStrLn message
  return code

def readBytes (path label : String) (limit : Nat := byteLimit) :
    IO (Except (UInt32 × String) ByteArray) := do
  let bytes ← IO.FS.withFile path .read fun handle =>
    Fang.Runtime.readAtMost handle (limit + 1)
  if bytes.size > limit then return .error (4, s!"resource.bytes.{label}")
  return .ok bytes

def readText (path label : String) (limit : Nat := certificateLimit) : IO (Except (UInt32 × String) String) := do
  match ← readBytes path label limit with
  | .error error => return .error error
  | .ok bytes =>
    let some text := String.fromUTF8? bytes | return .error (2, s!"invalid-utf8.{label}")
    if bytes.data.any (fun byte => byte == 0 || byte.toNat > 127) then
      return .error (2, s!"unsupported-byte.{label}")
    return .ok text

def parseRoot : String → Option Root
  | "base" => some .base
  | "tptp" => some .tptp
  | _ => none

/-- Arguments after the certificate: ROOT PATH FILE triples, top-level first. -/
def readFiles : List String → Nat → IO (Except (UInt32 × String) (List (Key × List UInt8)))
  | [], _ => return .ok []
  | rootText :: pathText :: filePath :: rest, total => do
    let some root := parseRoot rootText | return .error (64, "usage: unknown root " ++ rootText)
    match ← readBytes filePath ("bundle-file " ++ pathText) with
    | .error outcome => return .error outcome
    | .ok bytes =>
      if total + bytes.size > bundleLimit then return .error (4, "resource.bytes.bundle")
      match ← readFiles rest (total + bytes.size) with
      | .error outcome => return .error outcome
      | .ok others => return .ok ((⟨root, pathText.splitOn "/"⟩, bytes.data.toList) :: others)
  | _, _ => return .error (64, "usage: bundle files come as ROOT PATH FILE triples")

def run (proofPath : String) (fileArguments : List String) : IO UInt32 := do
  match ← readText proofPath "certificate" with
  | .error (code, message) => reject code message
  | .ok proof =>
    match ← readFiles fileArguments 0 with
    | .error (code, message) => reject code message
    | .ok files =>
      match Fang.QuantifiedEqualityTstp.SplitRouteDocument.exportBundleDocument
          Fang.TptpCandidate.FullFof.Coverage.BundleLimit.limited files byteLimit proof limits
          maximumPredicates maximumLiterals with
      | .error message => reject (if message.startsWith "resource-exhaustion" then 4 else 7) message
      | .ok text =>
        IO.print text
        return 0

end FangSplitBundleTstpNative

def main (args : List String) : IO UInt32 := do
  let proofPath :: fileArguments@(_ :: _) := args | do
    return ← FangSplitBundleTstpNative.reject 64 "usage: fang-split-bundle-tstp CERTIFICATE ROOT PATH FILE [ROOT PATH FILE]..."
  try
    FangSplitBundleTstpNative.run proofPath fileArguments
  catch error =>
    FangSplitBundleTstpNative.reject 74 ("io-error: " ++ error.toString)
