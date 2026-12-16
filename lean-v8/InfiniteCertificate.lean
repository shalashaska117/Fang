/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license. -/
import InfiniteFormula
import ModelCertificate

namespace Fang.TptpCandidate.FullFof.Infinite

inductive Task where
  | single | bundle | inputs
  | goal : Nat → Nat → Task
  deriving Repr, DecidableEq

structure Certificate where
  task : Task
  model : Model
  deriving Repr

abbrev CertificateError := FullFof.Model.CertificateError

def maximumCertificateBytes : Nat := 65536
def maximumSymbols : Nat := 128
def maximumArity : Nat := 64
def maximumOffset : Nat := 2147483647

def number (token : String) : Option Nat :=
  if token.length ≤ 10 then FullFof.Model.parseNumber token else none

def name (token : String) : Option String :=
  if token.length ≤ 2048 then FullFof.Model.parseName token else none

def parseTask : List String → Option Task
  | ["task", "single"] => some .single
  | ["task", "bundle"] => some .bundle
  | ["task", "inputs"] => some .inputs
  | ["task", "goal", first, second] => do
    let file ← number first
    let statement ← number second
    pure (.goal file statement)
  | _ => none

def keys (functions : Bool) (formulas : List Formula) : List (String × Nat) :=
  (formulas.flatMap (if functions then Formula.functions else Formula.predicates)).eraseDups

def parseRows (functions predicates : List (String × Nat)) :
    Nat → List String → Model → Except CertificateError Model
  | _, ["end", ""], model =>
    if functions.all (fun key => model.functions.any (fun row => row.1 == key)) &&
       predicates.all (fun key => model.predicates.any (fun row => row.1 == key)) then .ok model
    else .error (.syntax 0 "a definition for every source symbol")
  | line, text :: rest, model =>
    if model.functions.length + model.predicates.length ≥ maximumSymbols then .error (.cells line)
    else
      match text.splitOn " " with
      | ["function", label, count, "constant", value] =>
        match name label, number count, number value with
        | some label, some arity, some offset =>
          if arity > maximumArity ∨ offset > maximumOffset then .error (.cells line)
          else if !functions.contains (label, arity) then .error (.unused line)
          else if model.functions.any (fun row => row.1 == (label, arity)) then .error (.duplicate line)
          else parseRows functions predicates (line + 1) rest
            {model with functions := model.functions ++ [((label, arity), .constant offset)]}
        | _, _, _ => .error (.syntax line "hex name, arity and offset")
      | ["function", label, count, "projection", selected, value] =>
        match name label, number count, number selected, number value with
        | some label, some arity, some index, some offset =>
          if arity > maximumArity ∨ offset > maximumOffset then .error (.cells line)
          else if index ≥ arity then .error (.syntax line "argument index below arity")
          else if !functions.contains (label, arity) then .error (.unused line)
          else if model.functions.any (fun row => row.1 == (label, arity)) then .error (.duplicate line)
          else parseRows functions predicates (line + 1) rest
            {model with functions := model.functions ++ [((label, arity), .projection index offset)]}
        | _, _, _, _ => .error (.syntax line "hex name, arity, index and offset")
      | ["predicate", label, count, "constant", value] =>
        match name label, number count, number value with
        | some label, some arity, some bit =>
          if arity > maximumArity then .error (.cells line)
          else if bit > 1 then .error (.syntax line "predicate bit")
          else if !predicates.contains (label, arity) then .error (.unused line)
          else if model.predicates.any (fun row => row.1 == (label, arity)) then .error (.duplicate line)
          else parseRows functions predicates (line + 1) rest
            {model with predicates := model.predicates ++ [((label, arity), bit == 1)]}
        | _, _, _ => .error (.syntax line "hex name, arity and bit")
      | _ => .error (.syntax line "function, predicate or final end")
  | line, [], _ => .error (.syntax line "final end and newline")

/-- Parsing constructs a total interpretation on Nat. Soundness never trusts these table checks. -/
def readCertificate (expected : Task) (text : String) (formulas : List Formula) :
    Except CertificateError Model :=
  if text.utf8ByteSize > maximumCertificateBytes then .error (.cells 0)
  else match text.splitOn "\n" with
    | "fang-infinite-model 1" :: "domain nat" :: taskLine :: rest =>
      match parseTask (taskLine.splitOn " ") with
      | some task =>
        if task = expected then
          parseRows (keys true formulas) (keys false formulas) 4 rest ⟨[], []⟩
        else .error (.syntax 3 "the requested task and exact goal item")
      | none => .error (.syntax 3 "task")
    | _ => .error (.syntax 1 "fang-infinite-model 1 and domain nat")

end Fang.TptpCandidate.FullFof.Infinite
