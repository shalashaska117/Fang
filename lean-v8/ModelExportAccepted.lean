/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The model document of a certificate the model checker has already accepted, without running the check again.
   Each `export...Accepted` entry is the continuation of `export...V2` (`ModelExportCompact.lean`) after its acceptance
   call: decode the input, read the certificate, build and print the document; the bundle entry also keeps the shape
   test of `acceptsBundleV2`. `export...V2_of_accepted` states that whenever the check of `ModelFastEntries.lean`
   accepts the same arguments, the V2 entry returns exactly what the accepted entry returns, so every statement about a
   printed V2 document holds for the accepted entry's text under that hypothesis (`ModelExportAcceptedPaths.lean`).

   The exporter runs an accepted entry only with an acceptance record, and `--accepted` is internal to the launcher:
   the launcher writes the record after the checker accepted and passes the exporter the checker's own arguments. The
   exporter refuses unless the record names the task it runs and the SHA-256 of the certificate bytes, and, for each
   input file in argument order, the SHA-256 of its bytes and, on the bundle paths, its ROOT and PATH arguments. The
   exporter checks the `checker` and `verdict` lines for form only: that the verdict was printed by the pinned checker
   for these arguments rests on the launcher, as the printed status does. Format, one item per line, the text ending
   with a newline:
     fang-model-accepted 1
     checker HEX            (SHA-256 of the checker binary that accepted, as the launcher pinned it)
     task single | bundle | inputs | goal N
     verdict LINE           (the checker's output line)
     certificate HEX
     input HEX              (single file), or input HEX ROOT PATH (each bundle file, in argument order)
     end
   HEX is 64 lowercase hexadecimal digits. -/
import ModelExportCompact
import Sha256

namespace Fang.TptpCandidate.FullFof.Model.Fast

open Fang.TptpCandidate.FullFof.Model

/-! The entries. -/

def exportSingleAccepted (limits : Limits) (layout : Layout) (declarationLimit : Nat) (bytes : List UInt8)
    (maximumBytes : Nat) (certificate : String) : Except ExportFailure String :=
  match Integration.decodeBytesLimited declarationLimit bytes maximumBytes with
  | .error _ => .error (.document "export-error: input")
  | .ok values =>
    match readModelC limits certificate (source values) with
    | .error _ => .error (.document "export-error: certificate")
    | .ok model => (documentC limits layout model (source values) [] none).mapError .document

def exportBundleAccepted (limits : Limits) (layout : Layout) (files : List (Coverage.Key × List UInt8))
    (maximumBytes : Nat) (certificate : String) : Except ExportFailure String :=
  match Coverage.BundleLimit.limited files maximumBytes with
  | .error _ => .error (.document "export-error: input")
  | .ok bundle =>
    match Coverage.expand bundle Coverage.BundleV8.bundleFuel with
    | .error _ => .error (.document "export-error: input")
    | .ok items =>
      if Coverage.FramerV2.wellShaped bundle Coverage.BundleV8.bundleFuel then
        match readModelC limits certificate (source (Coverage.declarationsOf bundle items)) with
        | .error _ => .error (.document "export-error: certificate")
        | .ok model => (documentC limits layout model (source (Coverage.declarationsOf bundle items))
            (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)) none).mapError .document
      else .error (.document "export-error: input")

def exportInputsAccepted (limits : Limits) (layout : Layout) (files : List (Coverage.Key × List UInt8))
    (maximumBytes : Nat) (certificate : String) : Except ExportFailure String :=
  match readRoles Roles.Bundle.V3.limited files maximumBytes with
  | .error _ => .error (.document "export-error: input")
  | .ok read =>
    match readModelC limits certificate (roleStatements read.1 read.2) with
    | .error _ => .error (.document "export-error: certificate")
    | .ok model => (documentC limits layout model (roleStatements read.1 read.2)
        (Roles.Bundle.V2.objectsOf read.1 read.2) none).mapError .document

def exportGoalAccepted (limits : Limits) (layout : Layout) (files : List (Coverage.Key × List UInt8))
    (maximumBytes index : Nat) (certificate : String) : Except ExportFailure String :=
  match readRoles Roles.Bundle.V3.limited files maximumBytes with
  | .error _ => .error (.document "export-error: input")
  | .ok read =>
    match (Roles.Bundle.goalItems read.1 read.2)[index]? with
    | none => .error (.document "export-error: input")
    | some pair =>
      match goalComment pair.2.original.name with
      | .error problem => .error (.document problem)
      | .ok comment =>
        match readModelC limits certificate (roleStatements read.1 read.2) with
        | .error _ => .error (.document "export-error: certificate")
        | .ok model => (documentC limits layout model (roleStatements read.1 read.2)
            (Roles.Bundle.V2.objectsOf read.1 read.2) (some comment)).mapError .document

/-! Under acceptance, the V2 entries are the accepted ones. -/

theorem exportSingleV2_of_accepted {limits : Limits} {work : Nat} {layout : Layout} {declarationLimit : Nat}
    {bytes : List UInt8} {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsSingleV2 limits work declarationLimit bytes maximumBytes certificate = .ok ()) :
    exportSingleV2 limits work layout declarationLimit bytes maximumBytes certificate =
      exportSingleAccepted limits layout declarationLimit bytes maximumBytes certificate := by
  unfold exportSingleV2 exportSingleAccepted
  rw [accepted]
  rfl

theorem exportBundleV2_of_accepted {limits : Limits} {work : Nat} {layout : Layout}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsBundleV2 limits work Coverage.BundleLimit.limited files maximumBytes certificate = .ok ()) :
    exportBundleV2 limits work layout files maximumBytes certificate =
      exportBundleAccepted limits layout files maximumBytes certificate := by
  have shaped : ∀ bundle items, Coverage.BundleLimit.limited files maximumBytes = .ok bundle →
      Coverage.expand bundle Coverage.BundleV8.bundleFuel = .ok items →
      Coverage.FramerV2.wellShaped bundle Coverage.BundleV8.bundleFuel = true := by
    intro bundle items framed expanded
    unfold acceptsBundleV2 at accepted
    simp only [framed, expanded] at accepted
    split at accepted
    · assumption
    · cases accepted
  unfold exportBundleV2 exportBundleAccepted
  rw [accepted]
  dsimp only
  cases framed : Coverage.BundleLimit.limited files maximumBytes with
  | error _ => rfl
  | ok bundle =>
    dsimp only
    cases expanded : Coverage.expand bundle Coverage.BundleV8.bundleFuel with
    | error _ => rfl
    | ok items =>
      dsimp only
      simp only [shaped bundle items framed expanded, ↓reduceIte]
      rfl

theorem exportInputsV2_of_accepted {limits : Limits} {work : Nat} {layout : Layout}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsInputsV2 limits work Roles.Bundle.V3.limited files maximumBytes certificate = .ok ()) :
    exportInputsV2 limits work layout files maximumBytes certificate =
      exportInputsAccepted limits layout files maximumBytes certificate := by
  unfold exportInputsV2 exportInputsAccepted
  rw [accepted]
  rfl

theorem exportGoalV2_of_accepted {limits : Limits} {work : Nat} {layout : Layout}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String}
    {item : Coverage.Item}
    (accepted : acceptsGoalV2 limits work Roles.Bundle.V3.limited files maximumBytes index certificate = .ok item) :
    exportGoalV2 limits work layout files maximumBytes index certificate =
      exportGoalAccepted limits layout files maximumBytes index certificate := by
  unfold exportGoalV2 exportGoalAccepted
  rw [accepted]
  rfl

/-! The acceptance record. -/

/-- What the launcher records when the model checker accepts. -/
structure AcceptanceRecord where
  checker : String
  task : String
  verdict : String
  certificate : String
  inputs : List String

def isHex64 (text : String) : Bool :=
  text.length == 64 && text.all fun character =>
    ('0' ≤ character && character ≤ '9') || ('a' ≤ character && character ≤ 'f')

/-- The `input` lines, each `HEX` or `HEX ROOT PATH` after the keyword, then `end` and the final newline. -/
def recordInputs : List String → Option (List String)
  | ["end", ""] => some []
  | line :: rest =>
    if line.startsWith "input " then
      let value := String.ofList (line.toList.drop 6)
      match value.splitOn " " with
      | hash :: _ => if isHex64 hash then (recordInputs rest).map (value :: ·) else none
      | [] => none
    else none
  | [] => none

def parseRecord (text : String) : Option AcceptanceRecord :=
  match text.splitOn "\n" with
  | header :: checkerLine :: taskLine :: verdictLine :: certificateLine :: rest =>
    match checkerLine.splitOn " ", certificateLine.splitOn " " with
    | ["checker", checker], ["certificate", certificate] =>
      if header == "fang-model-accepted 1" && isHex64 checker && isHex64 certificate &&
          taskLine.startsWith "task " && verdictLine.startsWith "verdict " then
        match recordInputs rest with
        | some (first :: more) =>
          some ⟨checker, String.ofList (taskLine.toList.drop 5), String.ofList (verdictLine.toList.drop 8),
            certificate, first :: more⟩
        | _ => none
      else none
    | _, _ => none
  | _ => none

def trustedSuffix : String := " (native checker; compiler/runtime trusted)"

/-- The record names `task` (`goal N` for a countermodel of listed goal N), a line of the form of the checker's
    acceptance for it, the given hash of the certificate, and the given input descriptions, in order: the hash of a
    single file, or the hash, ROOT and PATH of each bundle file, separated by single spaces. -/
def recordAgrees (record : AcceptanceRecord) (task : String) (goal : Option Nat) (certificateHash : String)
    (inputs : List String) : Bool :=
  let verdictFits := match goal with
    | none => record.verdict == "accepted-model-" ++ task ++ trustedSuffix
    | some index => task == "goal " ++ toString index &&
        record.verdict.startsWith ("accepted-countermodel-goal " ++ toString index ++ " item ") &&
        record.verdict.endsWith trustedSuffix
  record.task == task && verdictFits && record.certificate == certificateHash && record.inputs == inputs

/-- An accepted entry, run only when the record agrees. -/
def guarded (agrees : Bool) (continuation : Unit → Except ExportFailure String) : Except ExportFailure String :=
  if agrees then continuation () else .error (.document "export-error: acceptance record")

theorem guarded_ok {agrees : Bool} {continuation : Unit → Except ExportFailure String} {text : String}
    (printed : guarded agrees continuation = .ok text) : agrees = true ∧ continuation () = .ok text := by
  unfold guarded at printed
  split at printed
  · rename_i yes
    exact ⟨yes, printed⟩
  · cases printed

end Fang.TptpCandidate.FullFof.Model.Fast
