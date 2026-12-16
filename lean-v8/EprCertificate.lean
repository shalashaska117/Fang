/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Isolated EPR envelope. Theory clauses are computed from proved witnesses. -/
import EprTheory
import NamedDocumentDepth

namespace Fang.Equality.Epr.Certificate
open Fang.Frontend
open Fang.TptpCandidate.FullFof.Integration
open FangQuantifiedEqualityReplay (bind_success mapError_success)

def links : Nat → Parser (List Link)
  | 0 => do
    if (← peek) == some ")" then pure [] else fail "resource-exhaustion: equality chain length"
  | fuel + 1 => do
    if (← peek) == some ")" then pure []
    else
      expect "("
      let direction ← consume
      if direction != "forward" && direction != "reverse" then fail "invalid-certificate: equality chain direction"
      let next ← Fang.CertificateInput.term 64
      expect ")"
      pure (⟨direction == "reverse", next⟩ :: (← links fuel))

def chain : Parser Chain := do
  expect "("
  expect "chain"
  let start ← Fang.CertificateInput.term 64
  let links ← links 64
  expect ")"
  pure ⟨start, links⟩

def chains : Nat → Parser (List Chain)
  | 0 => do
    if (← peek) == some ")" then pure [] else fail "resource-exhaustion: predicate congruence arity"
  | fuel + 1 => do
    if (← peek) == some ")" then pure []
    else pure ((← chain) :: (← chains fuel))

def witnesses : Nat → Parser (List Witness)
  | 0 => do
    if (← peek) == some ")" then pure [] else fail "resource-exhaustion: equality theory lemmas"
  | fuel + 1 => do
    if (← peek) == some ")" then pure []
    else
      expect "("
      let kind ← consume
      let witness ← if kind == "equality" then pure (Witness.equality (← chain))
        else if kind == "predicate" then do
          let symbol ← natural
          pure (Witness.predicate symbol (← chains 256))
        else fail "invalid-certificate: equality theory witness"
      expect ")"
      pure (witness :: (← witnesses fuel))

structure Parsed where
  theory : List Witness
  proof : Ordered.Certificate
  deriving Repr

def envelope (fuel : Nat) : Parser Parsed := do
  expect "("
  expect "fang-epr-proof"
  let version ← natural
  if version != 1 then fail "unsupported: EPR certificate version"
  expect "("
  expect "theory"
  let theory ← witnesses 1024
  expect ")"
  let (steps, finalId) ← Fang.EqualityOrderedCertificateInput.nodes fuel 0
  expect ")"
  if (← peek).isSome then fail "invalid-certificate: trailing tokens"
  pure ⟨theory, ⟨steps, finalId⟩⟩

def decode (text : String) : Except String Parsed := do
  let tokens ← tokenize text
  let (parsed, _) ← envelope (tokens.length + 1) { tokens, endOffset := text.utf8ByteSize }
  pure parsed

def checkProblem (problem : Problem) (functions predicates : List Nat) (text : String) :
    Except CertificateError Unit := do
  let parsed ← (decode text).mapError .certificate
  let augmented := augment problem parsed.theory
  if !(augmented.all (Fang.EqualityCertificateInput.clauseWellFormed functions predicates)) ||
      !(Fang.EqualityOrderedCertificateInput.certificateWellFormed functions predicates parsed.proof) then
    .error .signature
  else (Ordered.check augmented parsed.proof).mapError .inference

theorem checkProblem_unsat {problem functions predicates text}
    (accepted : checkProblem problem functions predicates text = .ok ()) : ¬ Satisfiable problem := by
  unfold checkProblem at accepted
  obtain ⟨parsed, _, checked⟩ := bind_success accepted
  dsimp only at checked
  split at checked
  · cases checked
  · exact check_original_unsat problem parsed.theory parsed.proof (mapError_success checked)

def acceptsNamed (limit maxDepth : Nat) (bytes : List UInt8) (maximumBytes : Nat) (text : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Aeneas.Std.Usize) :
    Except Named.AcceptNamedError Unit := do
  let prepared ← (Named.prepareNamedD limit maxDepth bytes maximumBytes limits threshold maximumPredicates
    maximumLiterals).mapError .replay
  (checkProblem prepared.problem prepared.functionArities prepared.predicateArities text).mapError .certificate

theorem acceptsNamed_original_unsat {limit maxDepth bytes maximumBytes text limits threshold maximumPredicates
    maximumLiterals}
    (accepted : acceptsNamed limit maxDepth bytes maximumBytes text limits threshold maximumPredicates
      maximumLiterals = .ok ()) : ¬ Fang.TptpCandidate.FullFof.CnfBoolean.BytesSatisfiable bytes maximumBytes := by
  obtain ⟨prepared, replay, checked⟩ := bind_success accepted
  intro original
  exact checkProblem_unsat (mapError_success checked)
    (Named.prepareNamedD_models (mapError_success replay) original)

def a : Term := .app 0 []
def b : Term := .app 1 []
def c : Term := .app 2 []
def transitiveProblem : Problem :=
  [[⟨true, .equal a b⟩], [⟨true, .equal b c⟩], [⟨false, .equal a c⟩]]
def transitiveProof : String :=
  "(fang-epr-proof 1 (theory (equality (chain (f 0) (forward (f 1)) (forward (f 2))))) " ++
  "(input 0 0) (input 1 1) (input 2 2) (input 3 3) " ++
  "(resolve 4 0 0 3 0 (subst) (clause (neg (eq (f 1) (f 2))) (pos (eq (f 0) (f 2))))) " ++
  "(resolve 5 1 0 4 0 (subst) (clause (pos (eq (f 0) (f 2))))) " ++
  "(resolve 6 5 0 2 0 (subst) (clause)) (final 6))"

#eval do
  let results := [
    (checkProblem transitiveProblem [0, 0, 0] [] transitiveProof).isOk,
    !(checkProblem [[⟨true, .equal a b⟩], [⟨true, .equal b b⟩], [⟨false, .equal a c⟩]]
      [0, 0, 0] [] transitiveProof).isOk,
    !(checkProblem transitiveProblem [0, 0] [] transitiveProof).isOk,
    !(decode (transitiveProof ++ "x")).isOk,
    !(decode (transitiveProof.replace "forward" "wrong")).isOk]
  unless results.all id do throw (IO.userError "EPR envelope control failed")
  IO.println "PASS: five EPR envelope controls"

#print axioms checkProblem_unsat
#print axioms acceptsNamed_original_unsat

end Fang.Equality.Epr.Certificate
