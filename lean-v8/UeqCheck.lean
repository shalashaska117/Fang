/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The executable completion checker and its soundness. Rewriting is sound by construction: a candidate match is
   kept only after the instantiated left side is compared with the term. Irreducibility uses the proved unifier,
   so it is complete. One work counter bounds normalization, unification, the overlap enumeration and the
   irreducibility checks; running out of it, or out of a unification's fuel, is a resource refusal, not a rejection.
   A goal's variable x is instantiated by the fixed constant `#x`, which needs no freshness.

   Certificate, one item per line, tokens separated by single spaces, the text ending with a newline:
     fang-ueq-completion 1
     task single | bundle | inputs | goal FILE STATEMENT
     symbol NAME ARITY WEIGHT RANK      (symbol i is the i-th symbol line; NAME in lowercase hexadecimal;
                                         WEIGHT at least 1; one line per name and arity; others weigh 1, rank 0)
     rule LHS RHS                       (prefix terms: s<i> applies symbol i, x<n> is variable n)
     end -/
import UeqModel
import ModelCertificate

namespace Fang.Ueq

open Relation
open Fang.TptpCandidate

/-! Matching, kept only when the instance is equal to the term. -/

mutual
def matchTerm {V : Type} [DecidableEq V] : Term Nat → Term V → List (Nat × Term V) → Option (List (Nat × Term V))
  | .var n, t, σ =>
    match σ.lookup n with
    | some u => if u = t then some σ else none
    | none => some ((n, t) :: σ)
  | .app f ps, .app g ts, σ => if f = g then matchList ps ts σ else none
  | .app _ _, .var _, _ => none
def matchList {V : Type} [DecidableEq V] :
    List (Term Nat) → List (Term V) → List (Nat × Term V) → Option (List (Nat × Term V))
  | [], [], σ => some σ
  | p :: ps, t :: ts, σ =>
    match matchTerm p t σ with
    | some σ' => matchList ps ts σ'
    | none => none
  | _, _, _ => none
end

def toSubst {V : Type} (σ : List (Nat × Term V)) : Nat → Term V := fun n => (σ.lookup n).getD default

/-- The first rule whose left side matches, and the number of rules tried. -/
def tryRules {V : Type} [DecidableEq V] (t : Term V) : List Rule → Option (Term V) × Nat
  | [] => (none, 0)
  | ρ :: rest =>
    let next := tryRules t rest
    match matchTerm ρ.lhs t [] with
    | some σ =>
      if ρ.lhs.subst (toSubst σ) = t then (some (ρ.rhs.subst (toSubst σ)), 1) else (next.1, next.2 + 1)
    | none => (next.1, next.2 + 1)

theorem tryRules_sound {V : Type} [DecidableEq V] {t t' : Term V} :
    ∀ {rules : List Rule}, (tryRules t rules).1 = some t' →
      ∃ ρ ∈ rules, ∃ s : Nat → Term V, t = ρ.lhs.subst s ∧ t' = ρ.rhs.subst s
  | [], h => by simp [tryRules] at h
  | ρ :: rest, h => by
    simp only [tryRules] at h
    split at h
    · split at h
      · rename_i σ _ same
        simp only [Option.some.injEq] at h
        exact ⟨ρ, by simp, _, same.symm, h.symm⟩
      · obtain ⟨ρ', member, s, a, b⟩ := tryRules_sound h
        exact ⟨ρ', by simp [member], s, a, b⟩
    · obtain ⟨ρ', member, s, a, b⟩ := tryRules_sound h
      exact ⟨ρ', by simp [member], s, a, b⟩

/-! An index of the rules by the head of their left side. -/

structure Index where
  buckets : List ((String × Nat) × List Rule)

def buildIndex (R : List Rule) : Index :=
  ⟨((R.filterMap fun ρ => ρ.lhs.head?).eraseDups).map fun h => (h, R.filter fun ρ => ρ.lhs.head? == some h)⟩

def Index.find (ix : Index) (h : String × Nat) : List Rule :=
  match ix.buckets.find? (fun b => b.1 == h) with
  | some b => b.2
  | none => []

def IndexSound (ix : Index) (R : List Rule) : Prop := ∀ h, ∀ ρ ∈ ix.find h, ρ ∈ R

theorem buildIndex_sound (R : List Rule) : IndexSound (buildIndex R) R := by
  intro h ρ member
  simp only [Index.find] at member
  split at member
  · rename_i b found
    have := List.mem_of_find?_eq_some found
    simp only [buildIndex, List.mem_map] at this
    obtain ⟨_, _, rfl⟩ := this
    exact (List.mem_filter.mp member).1
  · cases member

/-! Innermost normalization; every call costs one unit and every rule tried one more. -/

/-- Why a check stopped: the work budget or a unification's fuel ran out, or the certificate failed. -/
inductive Halt where
  | work
  | reject
  deriving Repr, DecidableEq

/-- A result with the work left, or why the check stopped. -/
abbrev Spend (α : Type) := Except Halt α

mutual
def norm {V : Type} [DecidableEq V] (ix : Index) : Nat → Term V → Spend (Term V × Nat)
  | 0, _ => .error .work
  | fuel + 1, .var x => .ok (.var x, fuel)
  | fuel + 1, .app f args =>
    match normArgs ix fuel args with
    | .error e => .error e
    | .ok (args', k) =>
      let t := Term.app f args'
      let left := min k fuel
      match tryRules t (ix.find (f, args'.length)) with
      | (none, tries) => if tries ≤ left then .ok (t, left - tries) else .error .work
      | (some t', tries) => if tries ≤ left then norm ix (left - tries) t' else .error .work
termination_by fuel _ => fuel
decreasing_by all_goals omega
def normArgs {V : Type} [DecidableEq V] (ix : Index) : Nat → List (Term V) → Spend (List (Term V) × Nat)
  | 0, _ => .error .work
  | fuel + 1, [] => .ok ([], fuel)
  | fuel + 1, a :: as =>
    match norm ix fuel a with
    | .error e => .error e
    | .ok (a', k) =>
      match normArgs ix (min k fuel) as with
      | .error e => .error e
      | .ok (as', k') => .ok (a' :: as', k')
termination_by fuel _ => fuel
decreasing_by all_goals omega
end

theorem norm_sound {R : List Rule} {ix : Index} (hix : IndexSound ix R) {V : Type} [DecidableEq V] :
    ∀ fuel, (∀ (t t' : Term V) k, norm ix fuel t = .ok (t', k) → Steps R t t') ∧
      (∀ (args args' : List (Term V)) k, normArgs ix fuel args = .ok (args', k) →
        List.Forall₂ (Steps R) args args') := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    constructor
    · intro t t' k h
      cases fuel with
      | zero => simp [norm] at h
      | succ fuel =>
        cases t with
        | var x =>
          simp only [norm, Except.ok.injEq, Prod.mk.injEq] at h
          rw [← h.1]
        | app f args =>
          rw [norm] at h
          split at h
          · cases h
          · rename_i args' k₁ normed
            dsimp only at h
            have argSteps := Steps.args (R := R) f [] ((ih fuel (by omega)).2 args args' k₁ normed)
            simp only [List.nil_append] at argSteps
            split at h
            · rename_i tries _
              split at h
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rw [← h.1]; exact argSteps
              · cases h
            · rename_i t₁ tries found
              split at h
              · obtain ⟨ρ, member, s, before, after⟩ := tryRules_sound (congrArg Prod.fst found)
                have step : Step R (Term.app f args') t₁ := by
                  rw [before, after]; exact .root (hix _ ρ member) s
                exact argSteps.trans (ReflTransGen.head step ((ih _ (by omega)).1 t₁ t' k h))
              · cases h
    · intro args args' k h
      cases fuel with
      | zero => simp [normArgs] at h
      | succ fuel =>
        cases args with
        | nil =>
          simp only [normArgs, Except.ok.injEq, Prod.mk.injEq] at h
          rw [← h.1]; exact .nil
        | cons a as =>
          rw [normArgs] at h
          split at h
          · cases h
          · rename_i a' k₁ first
            split at h
            · cases h
            · rename_i as' k₂ rest
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rw [← h.1]
              exact .cons ((ih fuel (by omega)).1 a a' k₁ first)
                ((ih _ (by omega)).2 as as' k₂ rest)

/-- Both sides normalized within the budget, then compared. -/
def joins {V : Type} [DecidableEq V] (ix : Index) (fuel : Nat) (a b : Term V) : Spend Nat :=
  match norm ix fuel a with
  | .error e => .error e
  | .ok (a', k) =>
    match norm ix k b with
    | .error e => .error e
    | .ok (b', k') => if a' = b' then .ok k' else .error .reject

theorem joins_sound {R : List Rule} {ix : Index} (hix : IndexSound ix R) {V : Type} [DecidableEq V]
    {fuel k : Nat} {a b : Term V} (h : joins ix fuel a b = .ok k) : Joinable R a b := by
  unfold joins at h
  split at h
  · cases h
  · rename_i a' k₁ first
    split at h
    · cases h
    · rename_i b' k₂ second
      split at h
      · rename_i same
        exact ⟨a', (norm_sound hix fuel).1 a a' k₁ first, same ▸ (norm_sound hix k₁).1 b b' k₂ second⟩
      · cases h

/-! Fuel-threaded conjunction over a list. -/

def allFuel {α : Type} (check : α → Nat → Spend Nat) : List α → Nat → Spend Nat
  | [], fuel => .ok fuel
  | a :: as, fuel =>
    match check a fuel with
    | .error e => .error e
    | .ok k => allFuel check as k

theorem allFuel_sound {α : Type} {check : α → Nat → Spend Nat} {P : α → Prop}
    (sound : ∀ a fuel k, check a fuel = .ok k → P a) :
    ∀ {l : List α} {fuel k : Nat}, allFuel check l fuel = .ok k → ∀ a ∈ l, P a
  | [], _, _, _ => by simp
  | a :: as, fuel, k, h => by
    simp only [allFuel] at h
    split at h
    · cases h
    · rename_i k₁ first
      intro b member
      rcases List.mem_cons.mp member with rfl | inner
      · exact sound _ _ _ first
      · exact allFuel_sound sound h b inner

/-! Overlaps. -/

def quickClash : Term Nat → Term Nat → Bool
  | .app f as, .app g bs => !(f == g && as.length == bs.length)
  | _, _ => false

theorem quickClash_sound {a b : Term Nat} (h : quickClash a b = true) {W : Type} (θ : Nat → Term W) :
    a.subst θ ≠ b.subst θ := by
  cases a with
  | var => simp [quickClash] at h
  | app f as =>
    cases b with
    | var => simp [quickClash] at h
    | app g bs =>
      simp only [quickClash, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h
      intro same
      simp only [Term.subst_app, Term.app.injEq] at same
      rcases h with different | different
      · exact different same.1
      · exact different (by simpa using congrArg List.length same.2)

def unifyFuel : Nat := 100000

def overlapCheck (ix : Index) (ρ₁ ρ₂ : Rule) (l₂ : Term Nat) (p : Ctx Nat × Term Nat) (fuel : Nat) : Spend Nat :=
  if quickClash p.2 l₂ then (if fuel = 0 then .error .work else .ok (fuel - 1))
  else
    match unify unifyFuel p.2 l₂ with
    | (.clash, rest) => if unifyFuel - rest ≤ fuel then .ok (fuel - (unifyFuel - rest)) else .error .work
    | (.fuel, _) => .error .work
    | (.unifier μ, rest) =>
      if unifyFuel - rest ≤ fuel then
        joins ix (fuel - (unifyFuel - rest)) (criticalPair ρ₁ ρ₂ p μ).1 (criticalPair ρ₁ ρ₂ p μ).2
      else .error .work

theorem overlapCheck_sound {R : List Rule} {ix : Index} (hix : IndexSound ix R) {ρ₁ ρ₂ : Rule}
    {p : Ctx Nat × Term Nat} {fuel k : Nat} (h : overlapCheck ix ρ₁ ρ₂ (ρ₂.lhs.subst ren₂) p fuel = .ok k) :
    (∀ {W : Type} (θ : Nat → Term W), p.2.subst θ ≠ (ρ₂.lhs.subst ren₂).subst θ) ∨
    ∃ μ, MostGeneral μ p.2 (ρ₂.lhs.subst ren₂) ∧
      Joinable R (criticalPair ρ₁ ρ₂ p μ).1 (criticalPair ρ₁ ρ₂ p μ).2 := by
  unfold overlapCheck at h
  split at h
  · rename_i clash
    exact Or.inl fun θ => quickClash_sound clash θ
  · split at h
    · rename_i rest result
      exact Or.inl fun θ => unify_clash (congrArg Prod.fst result) θ
    · cases h
    · rename_i μ rest result
      split at h
      · exact Or.inr ⟨μ, unify_unifier (congrArg Prod.fst result), joins_sound hix h⟩
      · cases h

def pairsCheck (R : List Rule) (ix : Index) (fuel : Nat) : Spend Nat :=
  let renamed := R.map fun ρ => (ρ, ρ.lhs.subst ren₂)
  allFuel (fun ρ₁ => allFuel (fun p => allFuel (fun q => overlapCheck ix ρ₁ q.1 q.2 p) renamed)
    (decomps (ρ₁.lhs.subst ren₁))) R fuel

theorem pairsCheck_sound {R : List Rule} {fuel k : Nat} (h : pairsCheck R (buildIndex R) fuel = .ok k) :
    PairsJoin R := by
  intro ρ₁ m₁ ρ₂ m₂ p mp
  have outer := allFuel_sound (P := fun ρ₁ => ∀ p ∈ decomps (ρ₁.lhs.subst ren₁), ∀ q ∈ R.map fun ρ => (ρ, ρ.lhs.subst ren₂),
      overlapCheck (buildIndex R) ρ₁ q.1 q.2 p 0 = overlapCheck (buildIndex R) ρ₁ q.1 q.2 p 0 →
        ((∀ {W : Type} (θ : Nat → Term W), p.2.subst θ ≠ q.2.subst θ) ∨
          ∃ μ, MostGeneral μ p.2 q.2 ∧
            Joinable R (criticalPair ρ₁ q.1 p μ).1 (criticalPair ρ₁ q.1 p μ).2)) ?_ h ρ₁ m₁
  · have := outer p mp (ρ₂, ρ₂.lhs.subst ren₂) (List.mem_map_of_mem m₂) rfl
    exact this
  · intro ρ fuel₁ k₁ h₁ p' mp' q mq _
    have middle := allFuel_sound (P := fun p => ∀ q ∈ R.map fun ρ => (ρ, ρ.lhs.subst ren₂),
        ((∀ {W : Type} (θ : Nat → Term W), p.2.subst θ ≠ q.2.subst θ) ∨
          ∃ μ, MostGeneral μ p.2 q.2 ∧
            Joinable R (criticalPair ρ q.1 p μ).1 (criticalPair ρ q.1 p μ).2)) ?_ h₁ p' mp'
    · exact middle q mq
    · intro p₀ fuel₂ k₂ h₂ q₀ mq₀
      have inner := allFuel_sound (P := fun q : Rule × Term Nat => q ∈ R.map (fun ρ => (ρ, ρ.lhs.subst ren₂)) →
          ((∀ {W : Type} (θ : Nat → Term W), p₀.2.subst θ ≠ q.2.subst θ) ∨
            ∃ μ, MostGeneral μ p₀.2 q.2 ∧
              Joinable R (criticalPair ρ q.1 p₀ μ).1 (criticalPair ρ q.1 p₀ μ).2)) ?_ h₂ q₀ mq₀ mq₀
      · exact inner
      · intro q₁ fuel₃ k₃ h₃ mq₁
        obtain ⟨ρ', _, rfl⟩ := List.mem_map.mp mq₁
        exact overlapCheck_sound (buildIndex_sound R) h₃

/-! Irreducibility of ground terms, complete through unification and charged to the same budget. -/

def embed (t : Ground) : Term Nat := t.subst fun e => e.elim

theorem embed_subst {W : Type} (t : Ground) (θ : Nat → Term W) : (embed t).subst θ = t.subst fun e => e.elim := by
  unfold embed
  rw [Term.subst_subst]
  exact Term.subst_congr (fun e => e.elim) t

/-- No instance of the left side of the rule equals the subterm. -/
def irreducibleStep (p : Ctx Nat × Term Nat) (ρ : Rule) (fuel : Nat) : Spend Nat :=
  if quickClash p.2 ρ.lhs then (if fuel = 0 then .error .work else .ok (fuel - 1))
  else
    match unify unifyFuel p.2 ρ.lhs with
    | (.clash, rest) => if unifyFuel - rest ≤ fuel then .ok (fuel - (unifyFuel - rest)) else .error .work
    | (.fuel, _) => .error .work
    | (.unifier _, _) => .error .reject

theorem irreducibleStep_sound {p : Ctx Nat × Term Nat} {ρ : Rule} {fuel k : Nat}
    (h : irreducibleStep p ρ fuel = .ok k) {W : Type} (θ : Nat → Term W) : p.2.subst θ ≠ ρ.lhs.subst θ := by
  unfold irreducibleStep at h
  split at h
  · rename_i clash
    exact quickClash_sound clash θ
  · split at h
    · rename_i rest result
      exact unify_clash (congrArg Prod.fst result) θ
    · cases h
    · cases h

def irreducibleCheck (R : List Rule) (t : Ground) (fuel : Nat) : Spend Nat :=
  allFuel (fun p => allFuel (irreducibleStep p) R) (decomps (embed t)) fuel

theorem step_redex {R : List Rule} {t v : Ground} (step : Step R t v) :
    ∃ (c : Ctx Empty) (u : Ground) (ρ : Rule) (σ : Nat → Ground), ρ ∈ R ∧ t = c.plug u ∧ u = ρ.lhs.subst σ := by
  induction step with
  | root member σ => exact ⟨.hole, _, _, σ, member, rfl, rfl⟩
  | arg f args i hi inner ih =>
    obtain ⟨c, u, ρ, σ, member, split, redex⟩ := ih
    refine ⟨.app f (args.take i) c (args.drop (i + 1)), u, ρ, σ, member, ?_, redex⟩
    simp only [Ctx.plug]
    rw [← split]
    exact congrArg _ (split_at id args i hi args[i]).1

theorem irreducibleCheck_sound {R : List Rule} {t : Ground} {fuel k : Nat} (h : irreducibleCheck R t fuel = .ok k) :
    Irreducible R t := by
  have apart := allFuel_sound (P := fun p => ∀ ρ ∈ R, ∀ (θ : Nat → Term Nat), p.2.subst θ ≠ ρ.lhs.subst θ)
    (fun p fuel₁ k₁ h₁ ρ member θ =>
      allFuel_sound (P := fun ρ => ∀ (θ : Nat → Term Nat), p.2.subst θ ≠ ρ.lhs.subst θ)
        (fun ρ fuel₂ k₂ h₂ θ => irreducibleStep_sound h₂ θ) h₁ ρ member θ) h
  intro v step
  obtain ⟨c, u, ρ, σ, member, rfl, rfl⟩ := step_redex step
  have mem : (c.subst (fun e => e.elim), embed (ρ.lhs.subst σ)) ∈ decomps (embed (c.plug (ρ.lhs.subst σ))) := by
    unfold embed
    rw [Ctx.plug_subst]
    apply decomps_complete
    cases ρ.lhs.subst σ with
    | var e => exact e.elim
    | app => simp [Term.subst_app, Term.isApp]
  let θ : Nat → Term Nat := fun n => embed (σ n)
  have unified : (embed (ρ.lhs.subst σ)).subst θ = ρ.lhs.subst θ := by
    rw [embed_subst, Term.subst_subst]
    rfl
  exact apart _ mem ρ member θ unified

/-! Input statements. -/

inductive Shape where
  | equation (l r : Source.Term)
  | disequation (l r : Source.Term)

def shape : FullFof.Formula → Option Shape
  | .all _ body => shape body
  | .pair .disj body .falsity => shape body
  | .equal l r => some (.equation l r)
  | .neg (.equal l r) => some (.disequation l r)
  | _ => none

theorem shape_holds {D : Type} (M : Source.Interpretation D) :
    ∀ (φ : FullFof.Formula) (sh : Shape), shape φ = some sh →
      (match sh with
       | .equation l r => ∀ v, l.eval M v = r.eval M v
       | .disequation l r => ∀ v, l.eval M v ≠ r.eval M v) →
      ∀ v, φ.Holds M v
  | .all _ body, sh, h, holds => fun v d => shape_holds M body sh h holds _
  | .pair .disj body .falsity, sh, h, holds => fun v =>
    Or.inl (shape_holds M body sh h holds v)
  | .equal l r, sh, h, holds => by
    simp only [shape, Option.some.injEq] at h
    subst h
    exact holds
  | .neg (.equal l r), sh, h, holds => by
    simp only [shape, Option.some.injEq] at h
    subst h
    exact holds
  | .atom _ _, _, h, _ => by simp [shape] at h
  | .truth, _, h, _ => by simp [shape] at h
  | .falsity, _, h, _ => by simp [shape] at h
  | .ex _ _, _, h, _ => by simp [shape] at h
  | .neg (.atom _ _), _, h, _ => by simp [shape] at h
  | .neg .truth, _, h, _ => by simp [shape] at h
  | .neg .falsity, _, h, _ => by simp [shape] at h
  | .neg (.neg _), _, h, _ => by simp [shape] at h
  | .neg (.pair _ _ _), _, h, _ => by simp [shape] at h
  | .neg (.all _ _), _, h, _ => by simp [shape] at h
  | .neg (.ex _ _), _, h, _ => by simp [shape] at h
  | .pair .conj _ _, _, h, _ => by simp [shape] at h
  | .pair .implies _ _, _, h, _ => by simp [shape] at h
  | .pair .reverse _ _, _, h, _ => by simp [shape] at h
  | .pair .iff _ _, _, h, _ => by simp [shape] at h
  | .pair .xor _ _, _, h, _ => by simp [shape] at h
  | .pair .nand _ _, _, h, _ => by simp [shape] at h
  | .pair .nor _ _, _, h, _ => by simp [shape] at h
  | .pair .disj _ (.atom _ _), _, h, _ => by simp [shape] at h
  | .pair .disj _ (.equal _ _), _, h, _ => by simp [shape] at h
  | .pair .disj _ .truth, _, h, _ => by simp [shape] at h
  | .pair .disj _ (.neg _), _, h, _ => by simp [shape] at h
  | .pair .disj _ (.pair _ _ _), _, h, _ => by simp [shape] at h
  | .pair .disj _ (.all _ _), _, h, _ => by simp [shape] at h
  | .pair .disj _ (.ex _ _), _, h, _ => by simp [shape] at h

def witness : String → Ground := fun x => .app ("#" ++ x) []

/-- Normal forms of two closed terms' instances: both irreducible and different. -/
def apartCheck (R : List Rule) (ix : Index) (fuel : Nat) (l r : Ground) : Spend Nat :=
  match norm ix fuel l with
  | .error e => .error e
  | .ok (u, k) =>
    match norm ix k r with
    | .error e => .error e
    | .ok (u', k') =>
      if u = u' then .error .reject
      else
        match irreducibleCheck R u k' with
        | .error e => .error e
        | .ok k₁ => irreducibleCheck R u' k₁

theorem apartCheck_sound {R : List Rule} {fuel k : Nat} {l r : Ground}
    (h : apartCheck R (buildIndex R) fuel l r = .ok k) :
    ∃ u u', Steps R l u ∧ Steps R r u' ∧ Irreducible R u ∧ Irreducible R u' ∧ u ≠ u' := by
  unfold apartCheck at h
  split at h
  · cases h
  · rename_i u k₁ first
    split at h
    · cases h
    · rename_i u' k₂ second
      split at h
      · cases h
      · rename_i different
        split at h
        · cases h
        · rename_i k₃ irr
          exact ⟨u, u', (norm_sound (buildIndex_sound R) fuel).1 l u k₁ first,
            (norm_sound (buildIndex_sound R) k₁).1 r u' k₂ second,
            irreducibleCheck_sound irr, irreducibleCheck_sound h, different⟩

def statementCheck (R : List Rule) (ix : Index) (φ : FullFof.Formula) (fuel : Nat) : Spend Nat :=
  match shape φ with
  | some (.equation l r) => joins ix fuel (ofSource l) (ofSource r)
  | some (.disequation l r) =>
    if (ofSource l).vars = [] ∧ (ofSource r).vars = [] then
      apartCheck R ix fuel ((ofSource l).subst witness) ((ofSource r).subst witness)
    else .error .reject
  | none => .error .reject

theorem statementCheck_sound {R : List Rule} (c : Convergent R) {φ : FullFof.Formula} {fuel k : Nat}
    (h : statementCheck R (buildIndex R) φ fuel = .ok k) : ∀ v, φ.Holds (model c) v := by
  unfold statementCheck at h
  split at h
  · rename_i l r found
    exact shape_holds (model c) φ _ found (equation_holds c (joins_sound (buildIndex_sound R) h))
  · rename_i l r found
    split at h
    · rename_i closed
      obtain ⟨u, u', a, b, irr, irr', different⟩ := apartCheck_sound h
      refine shape_holds (model c) φ _ found fun v same => different ?_
      rw [← closed_value c closed.1 witness a irr v, ← closed_value c closed.2 witness b irr' v, same]
    · cases h
  · cases h

/-! The goal: a universally closed equation that fails at the witness valuation. -/

def stripAll : FullFof.Formula → FullFof.Formula
  | .all _ body => stripAll body
  | φ => φ

theorem holds_stripAll {D : Type} (M : Source.Interpretation D) (w : String → D) :
    ∀ φ : FullFof.Formula, φ.Holds M w → (stripAll φ).Holds M w
  | .all x body, holds => by
    have := holds (w x)
    have same : NamedQuantified.update w x (w x) = w := funext fun y => by
      simp only [NamedQuantified.update]; split <;> simp_all
    rw [same] at this
    exact holds_stripAll M w body this
  | .atom _ _, holds | .equal _ _, holds | .truth, holds | .falsity, holds | .neg _, holds
  | .pair _ _ _, holds | .ex _ _, holds => holds

def goalCheck (R : List Rule) (ix : Index) (φ : FullFof.Formula) (fuel : Nat) : Spend Nat :=
  match stripAll φ with
  | .equal l r => apartCheck R ix fuel ((ofSource l).subst witness) ((ofSource r).subst witness)
  | _ => .error .reject

theorem goalCheck_sound {R : List Rule} (c : Convergent R) {φ : FullFof.Formula} {fuel k : Nat}
    (h : goalCheck R (buildIndex R) φ fuel = .ok k) : ¬ ∀ v, φ.Holds (model c) v := by
  unfold goalCheck at h
  split at h
  · rename_i l r stripped
    obtain ⟨u, u', a, b, irr, irr', different⟩ := apartCheck_sound h
    intro holds
    let w : String → Domain R := fun x => ⟨nf c (witness x), (nf_spec c _).2⟩
    have := holds_stripAll (model c) w φ (holds w)
    rw [stripped] at this
    apply different
    rw [← witness_value c l witness a irr, ← witness_value c r witness b irr']
    exact congrArg Subtype.val this
  · cases h

/-! The certificate. -/

inductive Task where
  | single | bundle | inputs
  | goal : Nat → Nat → Task
  deriving Repr, DecidableEq

structure Symbol where
  name : String
  arity : Nat
  weight : Nat
  rank : Nat
  deriving Repr

structure Certificate where
  task : Task
  symbols : List Symbol
  rules : List Rule

def Certificate.kbo (cert : Certificate) : Kbo where
  weight f n := match cert.symbols.find? (fun s => s.name == f && s.arity == n) with
    | some s => max s.weight 1
    | none => 1
  rank f n := match cert.symbols.find? (fun s => s.name == f && s.arity == n) with
    | some s => s.rank
    | none => 0
  positive f n := by
    split
    · exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_right _ _)
    · exact Nat.one_pos

def maximumCertificateBytes : Nat := 4194304
def maximumRules : Nat := 4096
def maximumSymbols : Nat := 4096
def maximumTokens : Nat := 65536
/-- One budget for the whole check, by the decision-9 rule: the largest work of a measured accepted check
    (SWB016-10, 9,413,525 units in about 1 s), plus 10%. Exhaustion is a resource refusal. -/
def maximumWork : Nat := 10354878

def digits (characters : List Char) : Option Nat :=
  match characters with
  | [] => none
  | '0' :: _ :: _ => none
  | _ => characters.foldlM (fun total c => if c.isDigit then some (total * 10 + (c.toNat - 48)) else none) 0

def number (token : String) : Option Nat :=
  if token.length ≤ 10 then digits token.toList else none

mutual
def parseTerm (symbols : Array Symbol) : Nat → List String → Option (Term Nat × List String)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, token :: rest =>
    match token.toList with
    | 'x' :: ds => (digits ds).map fun n => (.var n, rest)
    | 's' :: ds => do
      let i ← digits ds
      let symbol ← symbols[i]?
      let (args, rest) ← parseArgs symbols fuel symbol.arity rest
      pure (.app symbol.name args, rest)
    | _ => none
def parseArgs (symbols : Array Symbol) : Nat → Nat → List String → Option (List (Term Nat) × List String)
  | _, 0, tokens => some ([], tokens)
  | 0, _ + 1, _ => none
  | fuel + 1, count + 1, tokens => do
    let (first, rest) ← parseTerm symbols fuel tokens
    let (others, rest) ← parseArgs symbols fuel count rest
    pure (first :: others, rest)
end

def parseTask : List String → Option Task
  | ["task", "single"] => some .single
  | ["task", "bundle"] => some .bundle
  | ["task", "inputs"] => some .inputs
  | ["task", "goal", first, second] => do
    let file ← number first
    let statement ← number second
    pure (.goal file statement)
  | _ => none

abbrev CertificateError := FullFof.Model.CertificateError

def parseLines (line : Nat) (symbols : Array Symbol) (rules : Array Rule) :
    List String → Except CertificateError (Array Symbol × Array Rule)
  | ["end", ""] => .ok (symbols, rules)
  | text :: rest =>
    match text.splitOn " " with
    | ["symbol", label, count, w, r] =>
      if !rules.isEmpty then .error (.syntax line "symbols before rules")
      else if symbols.size ≥ maximumSymbols then .error (.cells line)
      else match FullFof.Model.parseName label, number count, number w, number r with
        | some name, some arity, some weight, some rank =>
          if symbols.any (fun s => s.name == name && s.arity == arity) then .error (.duplicate line)
          else if weight = 0 then .error (.syntax line "a positive weight")
          else parseLines (line + 1) (symbols.push ⟨name, arity, weight, rank⟩) rules rest
        | _, _, _, _ => .error (.syntax line "hex name, arity, weight and rank")
    | "rule" :: tokens =>
      if rules.size ≥ maximumRules ∨ tokens.length > maximumTokens then .error (.cells line)
      else match parseTerm symbols (2 * tokens.length + 2) tokens with
        | some (lhs, rest') =>
          match parseTerm symbols (2 * rest'.length + 2) rest' with
          | some (rhs, []) => parseLines (line + 1) symbols (rules.push ⟨lhs, rhs⟩) rest
          | _ => .error (.syntax line "a right side ending the line")
        | none => .error (.syntax line "a left side")
    | _ => .error (.syntax line "symbol, rule or final end")
  | [] => .error (.syntax line "final end and newline")

def readCertificate (expected : Task) (text : String) : Except CertificateError Certificate :=
  if text.utf8ByteSize > maximumCertificateBytes then .error (.cells 0)
  else match text.splitOn "\n" with
    | "fang-ueq-completion 1" :: taskLine :: rest =>
      match parseTask (taskLine.splitOn " ") with
      | some task =>
        if task = expected then do
          let (symbols, rules) ← parseLines 3 #[] #[] rest
          pure ⟨task, symbols.toList, rules.toList⟩
        else .error (.syntax 2 "the requested task and exact goal item")
      | none => .error (.syntax 2 "task")
    | _ => .error (.syntax 1 "fang-ueq-completion 1")

/-! The whole check. -/

inductive Failure where
  | orientation : Nat → Failure
  | pairs
  | statement : Nat → Failure
  | goal
  /-- The work budget or a unification's fuel ran out: a resource refusal, not a rejection. -/
  | work
  deriving Repr

def orientedAll (k : Kbo) : Nat → List Rule → Except Failure Unit
  | _, [] => .ok ()
  | index, ρ :: rest => if k.gt ρ.lhs ρ.rhs then orientedAll k (index + 1) rest else .error (.orientation index)

theorem orientedAll_sound {k : Kbo} : ∀ {index : Nat} {R : List Rule}, orientedAll k index R = .ok () →
    ∀ ρ ∈ R, k.gt ρ.lhs ρ.rhs = true
  | _, [], _ => by simp
  | index, ρ :: rest, h => by
    unfold orientedAll at h
    split at h
    · rename_i oriented
      intro ρ' member
      rcases List.mem_cons.mp member with rfl | inner
      · exact oriented
      · exact orientedAll_sound h ρ' inner
    · cases h

def statementsCheck (R : List Rule) (ix : Index) : Nat → List FullFof.Formula → Nat → Except Failure Nat
  | _, [], fuel => .ok fuel
  | index, φ :: rest, fuel =>
    match statementCheck R ix φ fuel with
    | .ok k => statementsCheck R ix (index + 1) rest k
    | .error .work => .error .work
    | .error .reject => .error (.statement index)

theorem statementsCheck_sound {R : List Rule} (c : Convergent R) :
    ∀ {index : Nat} {formulas : List FullFof.Formula} {fuel k : Nat},
      statementsCheck R (buildIndex R) index formulas fuel = .ok k → ∀ φ ∈ formulas, ∀ v, φ.Holds (model c) v
  | _, [], _, _, _ => by simp
  | index, φ :: rest, fuel, k, h => by
    unfold statementsCheck at h
    split at h
    · rename_i k₁ first
      intro ψ member
      rcases List.mem_cons.mp member with rfl | inner
      · exact statementCheck_sound c first
      · exact statementsCheck_sound c h ψ inner
    · cases h
    · cases h

/-- Orientation, overlaps, then every statement that must hold, then the goal if any. The result is the work spent. -/
def check (cert : Certificate) (formulas : List FullFof.Formula) (goal : Option FullFof.Formula) :
    Except Failure Nat :=
  match orientedAll cert.kbo 0 cert.rules with
  | .error e => .error e
  | .ok () =>
    match pairsCheck cert.rules (buildIndex cert.rules) maximumWork with
    | .error .work => .error .work
    | .error .reject => .error .pairs
    | .ok fuel =>
      match statementsCheck cert.rules (buildIndex cert.rules) 0 formulas fuel with
      | .error e => .error e
      | .ok fuel' =>
        match goal with
        | none => .ok (maximumWork - fuel')
        | some φ =>
          match goalCheck cert.rules (buildIndex cert.rules) φ fuel' with
          | .ok left => .ok (maximumWork - left)
          | .error .work => .error .work
          | .error .reject => .error .goal

theorem check_sound {cert : Certificate} {formulas : List FullFof.Formula} {goal : Option FullFof.Formula}
    {work : Nat} (h : check cert formulas goal = .ok work) :
    ∃ c : Convergent cert.rules, (∀ φ ∈ formulas, ∀ v, φ.Holds (model c) v) ∧
      ∀ φ, goal = some φ → ¬ ∀ v, φ.Holds (model c) v := by
  unfold check at h
  split at h
  · cases h
  · rename_i oriented
    split at h
    · cases h
    · cases h
    · rename_i fuel pairs
      have c : Convergent cert.rules :=
        ⟨cert.kbo.steps_wellFounded (orientedAll_sound oriented), pairsCheck_sound pairs⟩
      split at h
      · cases h
      · rename_i fuel' statements
        refine ⟨c, statementsCheck_sound c statements, ?_⟩
        intro φ found
        subst found
        dsimp only at h
        split at h
        · rename_i k goal
          exact goalCheck_sound c goal
        · cases h
        · cases h

end Fang.Ueq
