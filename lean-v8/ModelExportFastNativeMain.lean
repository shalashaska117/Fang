/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Compiled finite model document exporter for certificates with folded tables. It takes the arguments of
   `fang-model-check` (`ModelFastNativeMain.lean`), reads them under the same limits, runs the same entry, and prints
   the document of `ModelExport.lean` for the dense expansion of the accepted model, with the layout `defaultLayout`.
   `ModelDepthExport.lean` connects these documents to the depth-aware checker.
   Exit code 0 denotes a printed document. Codes 1 through 5 come from the checker.
   Code 4 also covers the document bounds. Codes 7, 64 and 74 mark export, usage
   and I/O errors. An accepted model keeps its status when no document is printed.

   Internal to the launcher, not part of the usage text: with `--accepted RECORD` before the task, the exporter does not
   run the check again. It reads the acceptance record the launcher wrote after the checker accepted
   (`ModelExportAccepted.lean`), computes the SHA-256 of the certificate bytes and of each input file in the one read
   it parses, and runs the accepted entry only when the record names the task, these hashes and, for bundle files,
   their ROOT and PATH arguments; otherwise it exits 7 with `export-error: acceptance record`. -/
import ModelDepthExport
import NativeLimits
import Fang.BoundedInput

namespace FangModelExportFastNative
open Fang.TptpCandidate.FullFof
open Fang.TptpCandidate.FullFof.Model
open Fang.TptpCandidate.FullFof.Model.Fast

def byteLimit : Nat := Fang.NativeLimits.byteLimit

def exportDepth : Nat := Fang.NativeLimits.formulaDepthLimit

/-- Total bytes over all bundle files. -/
def bundleLimit : Nat := 4 * byteLimit

inductive ReadError where
  | limit
  | invalidUtf8
  | nul : Nat → ReadError
  | nonAscii : Nat → ReadError
  | roundtrip

def readBytes (path : String) : IO (Except ReadError ByteArray) := do
  let bytes ← IO.FS.withFile path .read fun handle =>
    Fang.Runtime.readAtMost handle (byteLimit + 1)
  if bytes.size > byteLimit then return .error .limit
  return .ok bytes

def readText (path : String) : IO (Except ReadError String) := do
  match ← readBytes path with
  | .error error => return .error error
  | .ok bytes =>
    let some text := String.fromUTF8? bytes | return .error .invalidUtf8
    if let some offset := bytes.data.findIdx? (fun byte => byte == 0) then
      return .error (.nul offset)
    if let some offset := bytes.data.findIdx? (fun byte => byte.toNat > 127) then
      return .error (.nonAscii offset)
    if text.toUTF8 != bytes then return .error .roundtrip
    return .ok text

/-- `readText` with the SHA-256 of the bytes read. -/
def readTextHashed (path : String) : IO (Except ReadError (String × String)) := do
  match ← readBytes path with
  | .error error => return .error error
  | .ok bytes =>
    let some text := String.fromUTF8? bytes | return .error .invalidUtf8
    if let some offset := bytes.data.findIdx? (fun byte => byte == 0) then
      return .error (.nul offset)
    if let some offset := bytes.data.findIdx? (fun byte => byte.toNat > 127) then
      return .error (.nonAscii offset)
    if text.toUTF8 != bytes then return .error .roundtrip
    return .ok (text, Fang.Sha256.hex bytes)

def readMessage (label : String) : ReadError → UInt32 × String
  | .limit => (4, s!"resource.bytes.{label}")
  | .invalidUtf8 => (2, s!"invalid-utf8.{label}")
  | .nul offset => (2, s!"invalid-nul.{label}:{offset}")
  | .nonAscii offset => (2, s!"unsupported-non-ascii.{label}:{offset}")
  | .roundtrip => (5, s!"internal-byte-roundtrip.{label}")

def inputMessage (label : String) (error : Fang.TptpCandidate.Error) : UInt32 × String :=
  match error.kind with
  | .invalid => (2, s!"{label}.invalid:{error.offset}")
  | .unsupported => (2, s!"{label}.unsupported:{error.offset}")
  | .resource => (4, s!"resource.{label}:{error.offset}")
  | .internal => (5, s!"{label}.internal:{error.offset}")

def hexName (label : String) : String :=
  String.join (label.toList.map fun character =>
    let code := character.toNat
    let digit (value : Nat) : Char := if value < 10 then Char.ofNat (48 + value) else Char.ofNat (87 + value)
    String.singleton (digit (code / 16)) ++ String.singleton (digit (code % 16)))

def certificateMessage : CertificateError → UInt32 × String
  | .syntax line what => (3, s!"certificate: invalid-syntax at line {line}: expected {what}")
  | .domain size => (4, s!"resource.model.domain: {size}")
  | .cells line => (4, s!"resource.model.cells: line {line}")
  | .duplicate line => (3, s!"certificate: duplicate at line {line}")
  | .missing predicate label arity =>
    let kind := if predicate then "predicate" else "function"
    (3, s!"certificate: missing {kind} {hexName label} {arity}")
  | .unused line => (3, s!"certificate: unused table at line {line}")

def errorMessage (inputLabel : String) : ModelError → UInt32 × String
  | .input error => inputMessage inputLabel error
  | .expand .missing => (2, "bundle.include.missing")
  | .expand .cycle => (2, "bundle.include.cycle")
  | .expand .selectionMissing => (2, "bundle.selection.missing")
  | .expand .selectionAmbiguous => (2, "bundle.selection.ambiguous")
  | .expand .fuel => (4, "resource.bundle.include-depth")
  | .shape => (2, "bundle.shape")
  | .modes => (2, "bundle.mixed-goal-modes")
  | .noGoal => (2, "task.no-such-goal")
  | .goalsPresent => (2, "task.goals-present")
  | .certificate error => certificateMessage error
  | .work => (4, "resource.model.evaluation")
  | .rejected (.statement index) => (1, s!"model-rejection: statement {index}")
  | .rejected (.scope index) => (5, s!"model.internal-scope: statement {index}")
  | .goalHolds => (1, "model-rejection: goal-holds")
  | .goalScope => (5, "model.internal-scope: goal")
  | .objects => (1, "model-rejection: objects")

def failureMessage (inputLabel : String) : ExportFailure → UInt32 × String
  | .check error => errorMessage inputLabel error
  | .document message => (if message.startsWith "resource" then 4 else 7, message)

def reject (outcome : UInt32 × String) : IO UInt32 := do
  (← IO.getStderr).putStrLn outcome.2
  return outcome.1

def parseRoot : String → Option Coverage.Root
  | "base" => some .base
  | "tptp" => some .tptp
  | _ => none

/-- ROOT PATH FILE triples, top-level first. -/
def readFiles : List String → Nat → IO (Except (UInt32 × String) (List (Coverage.Key × List UInt8)))
  | [], _ => return .ok []
  | rootText :: pathText :: filePath :: rest, total => do
    let some root := parseRoot rootText | return .error (64, "usage: unknown root " ++ rootText)
    let path := pathText.splitOn "/"
    match ← readBytes filePath with
    | .error error => return .error (readMessage ("bundle-file " ++ pathText) error)
    | .ok bytes =>
      if total + bytes.size > bundleLimit then return .error (4, "resource.bytes.bundle")
      match ← readFiles rest (total + bytes.size) with
      | .error outcome => return .error outcome
      | .ok others => return .ok ((⟨root, path⟩, bytes.data.toList) :: others)
  | _, _ => return .error (64, "usage: bundle files come as ROOT PATH FILE triples")

/-- `readFiles` with the description of each file, in order: its SHA-256, ROOT and PATH, as the record states them. -/
def readFilesHashed : List String → Nat →
    IO (Except (UInt32 × String) (List (Coverage.Key × List UInt8) × List String))
  | [], _ => return .ok ([], [])
  | rootText :: pathText :: filePath :: rest, total => do
    let some root := parseRoot rootText | return .error (64, "usage: unknown root " ++ rootText)
    let path := pathText.splitOn "/"
    match ← readBytes filePath with
    | .error error => return .error (readMessage ("bundle-file " ++ pathText) error)
    | .ok bytes =>
      if total + bytes.size > bundleLimit then return .error (4, "resource.bytes.bundle")
      match ← readFilesHashed rest (total + bytes.size) with
      | .error outcome => return .error outcome
      | .ok (others, hashes) =>
        return .ok ((⟨root, path⟩, bytes.data.toList) :: others,
          (Fang.Sha256.hex bytes ++ " " ++ rootText ++ " " ++ pathText) :: hashes)
  | _, _ => return .error (64, "usage: bundle files come as ROOT PATH FILE triples")

inductive Task where
  | single
  | bundle
  | inputs
  | goal : Nat → Task

def exportFiles (task : Task) (files : List (Coverage.Key × List UInt8)) (certificate : String) :
    Except (UInt32 × String) String :=
  let outcome : Except ExportFailure String := match task with
    | .single => .error (.document "usage: --single takes one input file")
    | .bundle => exportBundleV3 defaultLimits fastWork defaultLayout files byteLimit certificate
    | .inputs => exportInputsD defaultLimits fastWork defaultLayout exportDepth
        files byteLimit certificate
    | .goal index => exportGoalD defaultLimits fastWork defaultLayout exportDepth
        files byteLimit index certificate
  match task, outcome with
  | .single, _ => .error (64, "usage: --single takes one input file")
  | _, .ok text => .ok text
  | _, .error problem => .error (failureMessage "bundle.frame" problem)

def run (task : Task) (certificatePath : String) (arguments : List String) : IO UInt32 := do
  match ← readText certificatePath with
  | .error error => reject (readMessage "certificate" error)
  | .ok certificate =>
    match task, arguments with
    | .single, [inputPath] =>
      match ← readBytes inputPath with
      | .error error => reject (readMessage "input" error)
      | .ok input =>
        match exportSingleD defaultLimits fastWork defaultLayout Fang.NativeLimits.declarationLimit
            exportDepth input.data.toList byteLimit certificate with
        | .ok text =>
          IO.print text
          return 0
        | .error problem => reject (failureMessage "input" problem)
    | .single, _ => reject (64, "usage: --single takes one input file")
    | _, _ =>
      match ← readFiles arguments 0 with
      | .error outcome => reject outcome
      | .ok files =>
        match exportFiles task files certificate with
        | .ok text =>
          IO.print text
          return 0
        | .error outcome => reject outcome

/-- The task as the acceptance record names it, and the listed goal of a countermodel. -/
def recordTask : Task → String × Option Nat
  | .single => ("single", none)
  | .bundle => ("bundle", none)
  | .inputs => ("inputs", none)
  | .goal index => ("goal " ++ toString index, some index)

def acceptedFiles (task : Task) (files : List (Coverage.Key × List UInt8)) (certificate : String) :
    Except ExportFailure String :=
  match task with
  | .single => .error (.document "usage: --single takes one input file")
  | .bundle => exportBundleAccepted defaultLimits defaultLayout files byteLimit certificate
  | .inputs => exportInputsAcceptedD defaultLimits defaultLayout exportDepth
      files byteLimit certificate
  | .goal index => exportGoalAcceptedD defaultLimits defaultLayout exportDepth
      files byteLimit index certificate

/-- The document of a certificate the checker accepted, as the record states; see the module comment. -/
def runAccepted (recordPath : String) (task : Task) (certificatePath : String) (arguments : List String) :
    IO UInt32 := do
  match ← readText recordPath with
  | .error error => reject (readMessage "record" error)
  | .ok recordText =>
    let some record := parseRecord recordText | reject (7, "export-error: acceptance record")
    let (taskName, goal) := recordTask task
    match ← readTextHashed certificatePath with
    | .error error => reject (readMessage "certificate" error)
    | .ok (certificate, certificateHash) =>
      match task, arguments with
      | .single, [inputPath] =>
        match ← readBytes inputPath with
        | .error error => reject (readMessage "input" error)
        | .ok input =>
          let agrees := recordAgrees record taskName goal certificateHash [Fang.Sha256.hex input]
          match guarded agrees (fun _ => exportSingleAcceptedD defaultLimits defaultLayout
              Fang.NativeLimits.declarationLimit exportDepth input.data.toList byteLimit certificate) with
          | .ok text =>
            IO.print text
            return 0
          | .error problem => reject (failureMessage "input" problem)
      | .single, _ => reject (64, "usage: --single takes one input file")
      | _, _ =>
        match ← readFilesHashed arguments 0 with
        | .error outcome => reject outcome
        | .ok (files, hashes) =>
          match guarded (recordAgrees record taskName goal certificateHash hashes)
              (fun _ => acceptedFiles task files certificate) with
          | .ok text =>
            IO.print text
            return 0
          | .error problem => reject (failureMessage "bundle.frame" problem)

def usage : UInt32 × String :=
  (64, "usage: fang-model-tstp (--single CERTIFICATE INPUT | (--bundle | --inputs | --goal N) CERTIFICATE ROOT PATH FILE [ROOT PATH FILE]...)")

end FangModelExportFastNative

def main (args : List String) : IO UInt32 := do
  let (record, rest) : Option String × List String := match args with
    | "--accepted" :: path :: rest => (some path, rest)
    | _ => (none, args)
  let parsed : Option (FangModelExportFastNative.Task × String × List String) := match rest with
    | "--single" :: certificate :: rest => some (.single, certificate, rest)
    | "--bundle" :: certificate :: rest => some (.bundle, certificate, rest)
    | "--inputs" :: certificate :: rest => some (.inputs, certificate, rest)
    | "--goal" :: index :: certificate :: rest => index.toNat?.map fun value => (.goal value, certificate, rest)
    | _ => none
  let some (task, certificate, arguments@(_ :: _)) := parsed
    | FangModelExportFastNative.reject FangModelExportFastNative.usage
  try
    match record with
    | none => FangModelExportFastNative.run task certificate arguments
    | some path => FangModelExportFastNative.runAccepted path task certificate arguments
  catch error =>
    FangModelExportFastNative.reject (74, "io-error: " ++ error.toString)
