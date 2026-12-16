/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Version 9: the version-8 envelope with a definitions section, `component` and
   `split` nodes, and the version-8 nodes unchanged. A text the version-8 decoder
   accepts is decoded and checked by the version-8 code itself; version 9 is
   tried only for a text whose version token is 9. Definition names are dense from the problem's predicate
   count and the extended table is bounded by the caller's predicate maximum. -/
import ExpandedEnvelope
import SplitTrace

namespace Fang.SplitCertificateInput
open Frontend

def sign : Parser Bool := do
  let text ← consume
  if text == "pos" then pure true
  else if text == "neg" then pure false
  else fail "invalid-certificate: expected pos or neg"

def definitions : Nat → Parser (List Equality.Split.Definition)
  | 0 => fail "resource-exhaustion: split definition fuel"
  | fuel + 1 => do
    if (← peek) == some ")" then pure []
    else
      expect "("
      expect "define"
      let name ← natural
      let body ← EqualityCertificateInput.clause fuel
      expect ")"
      let rest ← definitions fuel
      pure (⟨name, body⟩ :: rest)

def positions : Nat → Parser (List Nat)
  | 0 => fail "resource-exhaustion: split position fuel"
  | fuel + 1 => do
    if (← peek) == some ")" then pure []
    else
      let first ← natural
      let rest ← positions fuel
      pure (first :: rest)

def parts : Nat → Parser (List Equality.Split.Part)
  | 0 => fail "resource-exhaustion: split part fuel"
  | fuel + 1 => do
    if (← peek) == some ")" then pure []
    else
      expect "("
      let name ← natural
      let positive ← sign
      expect "("
      expect "lits"
      let indices ← positions fuel
      expect ")"
      expect ")"
      let rest ← parts fuel
      pure (⟨name, positive, indices⟩ :: rest)

def nodes : Nat → Nat → Parser (List Equality.Split.Step × Nat)
  | 0, _ => fail "resource-exhaustion: split certificate node fuel"
  | fuel + 1, nextId => do
    expect "("
    let kind ← consume
    if kind == "final" then
      let finalId ← natural
      if finalId ≥ nextId then fail "invalid-certificate: final node is out of range"
      expect ")"
      pure ([], finalId)
    else
      let id ← natural
      if id != nextId then fail "invalid-certificate: node IDs must be sequential"
      let step ← if kind == "component" then do
          let name ← natural
          let positive ← sign
          let claimed ← EqualityCertificateInput.clause fuel
          pure (Equality.Split.Step.component name positive claimed)
        else if kind == "split" then do
          let parent ← CertificateInput.parent id
          expect "("
          let selected ← parts fuel
          expect ")"
          let claimed ← EqualityCertificateInput.clause fuel
          pure (Equality.Split.Step.split parent selected claimed)
        else if kind == "input" then do
          pure (Equality.Split.Step.ordinary (.input (← natural)))
        else if kind == "eq-resolve" then do
          let parent ← CertificateInput.parent id
          let before ← EqualityCertificateInput.clause fuel
          let after ← EqualityCertificateInput.clause fuel
          let left ← CertificateInput.term fuel
          let right ← CertificateInput.term fuel
          let substitution ← CertificateInput.substitution fuel
          let claimed ← EqualityCertificateInput.clause fuel
          pure (.ordinary (.equalityResolution parent before after left right substitution claimed))
        else if kind == "eq-factor" then do
          let parent ← CertificateInput.parent id
          let before ← EqualityCertificateInput.clause fuel
          let after ← EqualityCertificateInput.clause fuel
          let left ← CertificateInput.term fuel
          let right ← CertificateInput.term fuel
          let otherLeft ← CertificateInput.term fuel
          let otherRight ← CertificateInput.term fuel
          let substitution ← CertificateInput.substitution fuel
          let claimed ← EqualityCertificateInput.clause fuel
          pure (.ordinary (.equalityFactoring parent before after left right otherLeft otherRight substitution claimed))
        else if kind == "factor" then do
          let parent ← CertificateInput.parent id
          let first ← natural
          let second ← natural
          let substitution ← CertificateInput.substitution fuel
          let claimed ← EqualityCertificateInput.clause fuel
          pure (.ordinary (.factor parent first second substitution claimed))
        else if kind == "resolve" then do
          let left ← CertificateInput.parent id
          let leftPosition ← natural
          let right ← CertificateInput.parent id
          let rightPosition ← natural
          let substitution ← CertificateInput.substitution fuel
          let claimed ← EqualityCertificateInput.clause fuel
          pure (.ordinary (.resolution left leftPosition right rightPosition substitution claimed))
        else if kind == "paramodulate" then do
          let source ← CertificateInput.parent id
          let target ← CertificateInput.parent id
          let selected ← EqualityOrderedCertificateInput.witness fuel
          let claimed ← EqualityCertificateInput.clause fuel
          pure (.ordinary (.paramodulation source target selected claimed))
        else fail "unsupported: split certificate rule"
      expect ")"
      let (rest, finalId) ← nodes fuel (nextId + 1)
      pure (step :: rest, finalId)

def certificate (fuel : Nat) : Parser Equality.Split.Certificate := do
  expect "("
  expect "fang-proof"
  let version ← natural
  if version != 9 then fail "unsupported: split certificate version"
  expect "("
  expect "preprocessing"
  expect TptpCandidate.FullFof.Integration.v8Marker
  expect ")"
  expect "("
  expect "definitions"
  let defined ← definitions fuel
  expect ")"
  let (steps, finalId) ← nodes fuel 0
  expect ")"
  if (← peek).isSome then fail "invalid-certificate: trailing tokens"
  pure { definitions := defined, steps, final := finalId }

def decodeSplit (proof : String) : Except String Equality.Split.Certificate := do
  let tokens ← Frontend.tokenize proof
  let (result, _) ← certificate (tokens.length + 1) { tokens, endOffset := proof.utf8ByteSize }
  pure result

/-- The text opens `(fang-proof 9`. -/
def versionNine (proof : String) : Bool :=
  match Frontend.tokenize proof with
  | .ok (first :: second :: third :: _) => first.text == "(" && second.text == "fang-proof" && third.text == "9"
  | _ => false

/-- Version-8 text through the unchanged decoder; version 9 only when the version token is 9. -/
def decode (proof : String) : Except String Equality.Split.Certificate :=
  match TptpCandidate.FullFof.Integration.decodeV8 proof with
  | .ok legacy => .ok (Equality.Split.ofOrdered legacy)
  | .error message => if versionNine proof then decodeSplit proof else .error message

/-- A text the version-8 decoder accepts decodes to the same steps and final node, with no definitions. -/
theorem decode_legacy {proof : String} {legacy : Equality.Ordered.Certificate}
    (decoded : TptpCandidate.FullFof.Integration.decodeV8 proof = .ok legacy) :
    decode proof = .ok (Equality.Split.ofOrdered legacy) := by
  simp [decode, decoded]

/-- A text whose version token is not 9 decodes, or fails, exactly as with the version-8 decoder. -/
theorem decode_not_nine {proof : String} (other : versionNine proof = false) :
    decode proof = (TptpCandidate.FullFof.Integration.decodeV8 proof).map Equality.Split.ofOrdered := by
  unfold decode
  cases decoded : TptpCandidate.FullFof.Integration.decodeV8 proof with
  | ok legacy => rfl
  | error message => simp [other, Except.map]

/-! Signature gate: the names are `base`, `base + 1`, ... with `base` the problem's predicate count, the extended
    table stays within `maximum`, and the names are nullary. -/

def extendedPredicates (predicates : List Nat) (definitions : List Equality.Split.Definition) : List Nat :=
  predicates ++ List.replicate definitions.length 0

/-- Bound both the part count and the total positions in a split step to limit
    pairwise disjointness and duplicate checks. The theorem in `SplitWidth`
    checks this bound against the native literal limit. -/
def maximumSplitPositions : Nat := 512

def splitBounded (parts : List Equality.Split.Part) : Bool :=
  decide (parts.length ≤ maximumSplitPositions) &&
    decide ((parts.flatMap Equality.Split.Part.positions).length ≤ maximumSplitPositions)

def stepWellFormed (functions predicates : List Nat) : Equality.Split.Step → Bool
  | .ordinary step => EqualityOrderedCertificateInput.certificateWellFormed functions predicates
      { steps := [step], final := 0 }
  | .component _ _ claimed => EqualityCertificateInput.clauseWellFormed functions predicates claimed
  | .split _ parts claimed => EqualityCertificateInput.clauseWellFormed functions predicates claimed &&
      splitBounded parts

/-- The arity of `symbol` in `predicates ++ replicate count 0`, read through an array of the problem table. -/
def arityAt (table : Array Nat) (count symbol : Nat) : Option Nat :=
  if symbol < table.size then table[symbol]? else if symbol < table.size + count then some 0 else none

theorem arityAt_eq (predicates : List Nat) (count symbol : Nat) :
    arityAt predicates.toArray count symbol = (predicates ++ List.replicate count 0)[symbol]? := by
  unfold arityAt
  rw [List.getElem?_append]
  simp only [List.size_toArray, List.getElem?_toArray, List.getElem?_replicate]
  by_cases first : symbol < predicates.length
  · simp only [first, ↓reduceIte]
  · by_cases second : symbol < predicates.length + count
    · simp only [first, second, ↓reduceIte, show symbol - predicates.length < count by omega]
    · simp only [first, second, ↓reduceIte, show ¬ symbol - predicates.length < count by omega]

def clauseWellFormedAt (functions : List Nat) (table : Array Nat) (count : Nat) (clause : Equality.Clause) :
    Bool :=
  clause.all fun literal => match literal.atom with
    | .predicate atom => arityAt table count atom.pred == some atom.args.length &&
        termsWellFormed functions atom.args
    | .equal left right => termWellFormed functions left && termWellFormed functions right

theorem clauseWellFormedAt_eq (functions predicates : List Nat) (count : Nat) (clause : Equality.Clause) :
    clauseWellFormedAt functions predicates.toArray count clause =
      EqualityCertificateInput.clauseWellFormed functions (predicates ++ List.replicate count 0) clause := by
  unfold clauseWellFormedAt EqualityCertificateInput.clauseWellFormed
  congr 1
  funext literal
  rcases literal with ⟨positive, atom⟩
  cases atom <;> simp only [arityAt_eq]

/-- `stepWellFormed` over the extended table, with array lookups. -/
def stepWellFormedAt (functions : List Nat) (table : Array Nat) (count : Nat) : Equality.Split.Step → Bool
  | .ordinary step => match step with
    | .input _ => true
    | .equalityResolution _ before after left right substitution claimed =>
        clauseWellFormedAt functions table count before &&
        clauseWellFormedAt functions table count after &&
        termWellFormed functions left && termWellFormed functions right &&
        substitution.all (fun entry => termWellFormed functions entry.2) &&
        clauseWellFormedAt functions table count claimed
    | .equalityFactoring _ before after left right otherLeft otherRight substitution claimed =>
        clauseWellFormedAt functions table count before &&
        clauseWellFormedAt functions table count after &&
        termWellFormed functions left && termWellFormed functions right &&
        termWellFormed functions otherLeft && termWellFormed functions otherRight &&
        substitution.all (fun entry => termWellFormed functions entry.2) &&
        clauseWellFormedAt functions table count claimed
    | .factor _ _ _ substitution claimed | .resolution _ _ _ _ substitution claimed =>
        substitution.all (fun entry => termWellFormed functions entry.2) &&
        clauseWellFormedAt functions table count claimed
    | .paramodulation _ _ witness claimed =>
        witness.substitution.all (fun entry => termWellFormed functions entry.2) &&
        clauseWellFormedAt functions table count claimed
  | .component _ _ claimed => clauseWellFormedAt functions table count claimed
  | .split _ parts claimed => clauseWellFormedAt functions table count claimed && splitBounded parts

theorem stepWellFormedAt_eq (functions predicates : List Nat) (count : Nat) (step : Equality.Split.Step) :
    stepWellFormedAt functions predicates.toArray count step =
      stepWellFormed functions (predicates ++ List.replicate count 0) step := by
  cases step with
  | ordinary step =>
    cases step <;>
      simp only [stepWellFormedAt, stepWellFormed, EqualityOrderedCertificateInput.certificateWellFormed,
        List.all_cons, List.all_nil, Bool.and_true, clauseWellFormedAt_eq]
  | component name positive claimed => simp only [stepWellFormedAt, stepWellFormed, clauseWellFormedAt_eq]
  | split parent parts claimed => simp only [stepWellFormedAt, stepWellFormed, clauseWellFormedAt_eq]

/-- Dense names from the problem's predicate count, the extended table within `maximum`, bodies over the
    problem's table, and every step over the extended table. The checks run in this order, so a name that is
    not dense is refused before any table is built. -/
def certificateWellFormed (functions predicates : List Nat) (maximum : Nat)
    (certificate : Equality.Split.Certificate) : Bool :=
  let table := predicates.toArray
  let count := certificate.definitions.length
  Equality.Split.denseFrom predicates.length certificate.definitions &&
    decide (predicates.length + count ≤ maximum) &&
    certificate.definitions.all (fun definition =>
      EqualityCertificateInput.clauseWellFormed functions predicates definition.body) &&
    certificate.steps.all (stepWellFormedAt functions table count)

/-- The gate states its meaning over the list table. -/
theorem certificateWellFormed_spec (functions predicates : List Nat) (maximum : Nat)
    (certificate : Equality.Split.Certificate) :
    certificateWellFormed functions predicates maximum certificate =
      (Equality.Split.denseFrom predicates.length certificate.definitions &&
        decide (predicates.length + certificate.definitions.length ≤ maximum) &&
        certificate.definitions.all (fun definition =>
          EqualityCertificateInput.clauseWellFormed functions predicates definition.body) &&
        certificate.steps.all (stepWellFormed functions (extendedPredicates predicates certificate.definitions))) := by
  unfold certificateWellFormed extendedPredicates
  have same : stepWellFormedAt functions predicates.toArray certificate.definitions.length =
      stepWellFormed functions (predicates ++ List.replicate certificate.definitions.length 0) :=
    funext (stepWellFormedAt_eq functions predicates certificate.definitions.length)
  simp only [same]

inductive CertificateError where
  | legacy : TptpCandidate.FullFof.Integration.CertificateError → CertificateError
  | certificate : String → CertificateError
  | signature
  | split : Equality.Split.Error → CertificateError

/-- The envelope, signature gate and check: the version-8 `checkProblem` for every text the version-8
    decoder accepts, the split checker for version 9 with at most `maximum` predicates in the extended table. -/
def checkProblem (problem : Equality.Problem) (functions predicates : List Nat) (maximum : Nat) (proof : String) :
    Except CertificateError Unit :=
  match TptpCandidate.FullFof.Integration.decodeV8 proof with
  | .ok _ => (TptpCandidate.FullFof.Integration.checkProblem problem functions predicates proof).mapError .legacy
  | .error message =>
    if versionNine proof then
      match decodeSplit proof with
      | .error error => .error (.certificate error)
      | .ok parsed =>
        if !(problem.all (EqualityCertificateInput.clauseWellFormed functions predicates)) ||
            !(certificateWellFormed functions predicates maximum parsed) then .error .signature
        else (Equality.Split.checkBelow predicates.length problem parsed).mapError .split
    else .error (.legacy (.certificate message))

/-- Every text whose version token is not 9 gets exactly the version-8 result. -/
theorem checkProblem_not_nine {problem : Equality.Problem} {functions predicates : List Nat} {maximum : Nat}
    {proof : String} (other : versionNine proof = false) :
    checkProblem problem functions predicates maximum proof =
      (TptpCandidate.FullFof.Integration.checkProblem problem functions predicates proof).mapError .legacy := by
  unfold checkProblem
  cases decoded : TptpCandidate.FullFof.Integration.decodeV8 proof with
  | ok legacy => rfl
  | error message =>
    simp only [other, Bool.false_eq_true, ↓reduceIte]
    rw [TptpCandidate.FullFof.Integration.checkProblem_certificate_error decoded]
    rfl

/-- Every text the version-8 decoder accepts gets exactly the version-8 result. -/
theorem checkProblem_legacy {problem : Equality.Problem} {functions predicates : List Nat} {maximum : Nat}
    {proof : String} {legacy : Equality.Ordered.Certificate}
    (decoded : TptpCandidate.FullFof.Integration.decodeV8 proof = .ok legacy) :
    checkProblem problem functions predicates maximum proof =
      (TptpCandidate.FullFof.Integration.checkProblem problem functions predicates proof).mapError .legacy := by
  simp only [checkProblem, decoded]

/-- Acceptance refutes the problem. -/
theorem checkProblem_unsat {problem : Equality.Problem} {functions predicates : List Nat} {maximum : Nat}
    {proof : String} (accepted : checkProblem problem functions predicates maximum proof = .ok ()) :
    ¬ Equality.Satisfiable problem := by
  unfold checkProblem at accepted
  cases decoded : TptpCandidate.FullFof.Integration.decodeV8 proof with
  | ok legacy =>
    simp only [decoded] at accepted
    cases checked : TptpCandidate.FullFof.Integration.checkProblem problem functions predicates proof with
    | error error => simp [checked, Except.mapError] at accepted
    | ok value =>
      obtain ⟨parsed, _, _, _, refuted⟩ := TptpCandidate.FullFof.Integration.checkProblem_success checked
      exact Equality.Ordered.check_unsat problem parsed refuted
  | error message =>
    simp only [decoded] at accepted
    split at accepted
    · cases parsedRun : decodeSplit proof with
      | error error => simp [parsedRun] at accepted
      | ok parsed =>
        simp only [parsedRun] at accepted
        split at accepted
        · cases accepted
        · cases checked : Equality.Split.checkBelow predicates.length problem parsed with
          | error error => simp [checked, Except.mapError] at accepted
          | ok value => exact Equality.Split.checkBelow_unsat predicates.length problem parsed checked
    · cases accepted

/-- What an accepted version-9 text is made of: the decoded certificate, the signature gate and the checker. -/
theorem checkProblem_split {problem : Equality.Problem} {functions predicates : List Nat} {maximum : Nat}
    {proof : String} {message : String}
    (rejected : TptpCandidate.FullFof.Integration.decodeV8 proof = .error message)
    (accepted : checkProblem problem functions predicates maximum proof = .ok ()) :
    ∃ parsed, decodeSplit proof = .ok parsed ∧
      problem.all (EqualityCertificateInput.clauseWellFormed functions predicates) = true ∧
      certificateWellFormed functions predicates maximum parsed = true ∧
      Equality.Split.checkBelow predicates.length problem parsed = .ok () := by
  unfold checkProblem at accepted
  simp only [rejected] at accepted
  split at accepted
  · cases parsedRun : decodeSplit proof with
    | error error => simp [parsedRun] at accepted
    | ok parsed =>
      simp only [parsedRun] at accepted
      split at accepted
      · cases accepted
      · rename_i gate
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at gate
        cases checked : Equality.Split.checkBelow predicates.length problem parsed with
        | error error => simp [checked, Except.mapError] at accepted
        | ok value => exact ⟨parsed, rfl, gate.1, gate.2, checked⟩
  · cases accepted

end Fang.SplitCertificateInput
