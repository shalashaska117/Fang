/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   A closed existential block over a conjunction can have many independent choices. Try the conjuncts
   as their variables become known. This search only suggests a valuation. Acceptance requires a fresh
   evaluation of the entire original body and a scope check on the original sentence. -/
import ModelCopy

namespace Fang.TptpCandidate.FullFof.Model.Fast.Witness

open Fang.TptpCandidate.FullFof.Model
open NamedQuantified (update)

/-- Peel just the leading existential binders. The body retains every other binder and connective. -/
def expose : Formula → Nat × Formula
  | .ex _ body =>
    let found := expose body
    (found.1 + 1, found.2)
  | formula => (0, formula)

theorem introduce {D : Type} (model : Source.Interpretation D) (v : String → D) (formula : Formula)
    (body : (expose formula).2.Holds model v) : formula.Holds model v := by
  induction formula with
  | ex name inner ih =>
    refine ⟨v name, ?_⟩
    have same : update v name (v name) = v := by
      funext other
      by_cases eq : other = name <;> simp [update, eq]
    rw [same]
    exact ih body
  | _ => exact body

private def flatten : Formula → List Formula → List Formula
  | .pair .conj first second, tail => flatten first (flatten second tail)
  | formula, tail => formula :: tail

private structure Pending where
  test : Formula
  names : List String
  dependencies : Nat := 0

private structure Bucket where
  name : String
  tests : List (Formula × Nat)

/-- Start with a name shared by many conjuncts. Give priority to closing a conjunct that
    already has at least one of its names assigned. -/
private def choose (pending : List Pending) (degree : Std.HashMap String Nat) : String := Id.run do
  let mut chosen := ""
  let mut best := 0
  let priority := pending.length + 1
  for item in pending do
    let urgent := item.dependencies != 0 && item.names.length == 1
    for name in item.names do
      let score := degree.getD name 0 + (if urgent then priority else 0)
      if score > best then
        chosen := name
        best := score
  return chosen

/-- Each test goes in the bucket of the last name it needs. Closed conjuncts can wait for the
    final evaluation since backtracking cannot change them. -/
private def schedule (binders : Nat) (items : List Pending) : Array Bucket := Id.run do
  let mut degree : Std.HashMap String Nat := {}
  for item in items do
    for name in item.names do
      degree := degree.insert name (degree.getD name 0 + 1)
  let mut pending := items.filter (fun item => !item.names.isEmpty)
  let mut buckets := #[]
  for _ in [:binders] do
    if pending.isEmpty then break
    let name := choose pending degree
    let mut later := []
    let mut now := []
    for item in pending do
      let names := item.names.filter (· != name)
      if names.isEmpty then now := (item.test, item.dependencies) :: now
      else if names.length == item.names.length then later := item :: later
      else later := { item with names, dependencies := item.dependencies ||| (1 <<< buckets.size) } :: later
    pending := later.reverse
    buckets := buckets.push (Bucket.mk name now)
  return buckets

private def valuation (lookup : Lookup) (indices : Std.HashMap String Nat) (values : Array Nat)
    (name : String) : lookup.Element :=
  lookup.element (values.getD (indices.getD name values.size) 0)

/-- Failed choices accumulate a bit set of their dependencies. Once all values fail, jump to the
    latest implicated choice and keep the remaining dependencies there. Charge each transition,
    each cleared level and the words in the bit sets in addition to the evaluator's charges. -/
private def search (lookup : Lookup) (buckets : Array Bucket) (budget : Nat) :
    Option (String → lookup.Element) × Nat := Id.run do
  let mut indices : Std.HashMap String Nat := {}
  for bucket in buckets, index in [:buckets.size] do
    indices := indices.insert bucket.name index
  let mut values := Array.replicate buckets.size 0
  let mut conflicts := Array.replicate buckets.size 0
  let words := 1 + buckets.size / 64
  let mut level := 0
  let mut left := budget
  for _ in [:budget] do
    if left == 0 then return (none, 0)
    left := left - 1
    let some bucket := buckets[level]? | return (some (valuation lookup indices values), left)
    if values.getD level 0 > lookup.size then
      let failed := conflicts.getD level 0
      if failed == 0 then return (none, left)
      let target := failed.log2
      let charge := level - target + 2 * words
      if left < charge then return (none, 0)
      left := left - charge
      for i in [target + 1:level + 1] do
        values := values.modify i (fun _ => 0)
        conflicts := conflicts.modify i (fun _ => 0)
      level := target
      conflicts := conflicts.modify level (· ||| (failed - (1 <<< target)))
      values := values.modify level (· + 1)
    else
      let mut passes := true
      for (test, dependencies) in bucket.tests do
        let some (ok, rest) := evalSteps lookup test (valuation lookup indices values) left
          | return (none, 0)
        left := rest
        if !ok then
          if left < words then return (none, 0)
          left := left - words
          conflicts := conflicts.modify level (· ||| dependencies)
          passes := false
          break
      if passes then level := level + 1
      else values := values.modify level (· + 1)
  return (none, 0)

/-- Charge the syntax walk, then the scope check and collection of free names. For a conjunct of
    size n, a quadratic allowance covers list concatenations, shadowing and duplicate removal.
    Pay for both scans per binder and the bit sets built when a name leaves a scope. -/
private def suggest (lookup : Lookup) (formula : Formula) (fuel : Nat) :
    Option (String → lookup.Element) × Nat := Id.run do
  if fuel == 0 then return (none, 0)
  let .ex _ (.ex _ _) := formula | return (none, fuel)
  let (binders, body) := expose formula
  let .pair .conj _ _ := body | return (none, fuel)
  let nodes := formulaCost 1 1 body
  let walk := binders + 3 * nodes
  if walk >= fuel then return (none, 0)
  let parts := flatten body []
  let scopes := parts.foldl (fun cost test =>
    let size := formulaCost 1 1 test
    cost + size * size) (binders * nodes)
  if scopes >= fuel - walk then return (none, fuel - walk)
  let items := parts.map (fun test => Pending.mk test (freeVariables test) 0)
  let entries := items.foldl (fun n item => n + 1 + item.names.length) 0
  let scans := (2 * binders + 2 + 2 * (1 + binders / 64)) * entries
  let left := fuel - walk - scopes
  if scans >= left then return (none, left)
  return search lookup (schedule binders items) (left - scans)

/-- A negative result means only that the probe did not certify the sentence. -/
def probe (lookup : Lookup) (formula : Formula) (fuel : Nat) : Bool × Nat :=
  match suggest lookup formula fuel with
  | (none, left) => (false, left)
  | (some v, left) =>
    if formulaWithin [] formula then
      (evalSteps lookup (expose formula).2 v left).getD (false, 0)
    else (false, left)

theorem probe_sound {lookup : Lookup} {formula : Formula} {fuel : Nat}
    (accepted : (probe lookup formula fuel).1 = true) :
    ∀ valuation, formula.Holds lookup.interpretation valuation := by
  unfold probe at accepted
  split at accepted
  · cases accepted
  · rename_i v left found
    split at accepted
    · rename_i covered
      cases result : evalSteps lookup (expose formula).2 v left with
      | none => simp [result] at accepted
      | some pair =>
        obtain ⟨ok, rest⟩ := pair
        simp only [result, Option.getD_some] at accepted
        have holds := (evalFormula_iff lookup (expose formula).2 v).mp
          ((evalSteps_value lookup _ v left ok rest result).symm.trans accepted)
        intro valuation
        refine (holds_agree lookup.interpretation formula ?_ ((formulaWithin_iff [] formula).mp covered)).mp
          (introduce _ _ _ holds)
        intro name member
        cases member
    · cases accepted

/-- The probe can spend at most one quarter of this statement's budget. Only the original
    evaluator can report a counterexample, scope error or resource refusal. -/
def decideSentence (model : CModel) (formula : Formula) (fuel : Nat) : Decided :=
  let quota := fuel / 4
  let result := probe model.lookup formula quota
  let left := fuel - quota + min quota result.2
  if result.1 then .value true left else sentenceStepsC model formula left

theorem decideSentence_iff {model : CModel} {formula : Formula} {fuel : Nat} {result : Bool} {rest : Nat}
    (decided : decideSentence model formula fuel = .value result rest) :
    result = true ↔ ∀ valuation, formula.Holds model.lookup.interpretation valuation := by
  unfold decideSentence at decided
  simp only at decided
  split at decided
  · rename_i accepted
    simp only [Decided.value.injEq] at decided
    obtain ⟨rfl, _⟩ := decided
    exact ⟨fun _ => probe_sound accepted, fun _ => rfl⟩
  · exact sentenceStepsC_iff decided

theorem decideSentence_ne_scope (model : CModel) (formula : Formula) (fuel : Nat)
    (covered : formulaWithin (freeVariables formula) formula = true) :
    decideSentence model formula fuel ≠ .scope := by
  unfold decideSentence
  simp only
  split
  · simp
  · rw [ne_eq, sentenceStepsC_scope]
    simp [covered]

end Fang.TptpCandidate.FullFof.Model.Fast.Witness
