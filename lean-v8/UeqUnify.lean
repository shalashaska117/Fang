/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Syntactic unification with eager substitution and fuel. Three outcomes, each proved: a most general unifier, a
   clash (no unifier exists), or exhausted fuel (the caller refuses). No termination argument is needed. -/
import UeqTerm

namespace Fang.Ueq

inductive Unify where
  | unifier (μ : Nat → Term Nat)
  | clash
  | fuel

def bind (x : Nat) (u : Term Nat) : Nat → Term Nat := fun y => if y = x then u else .var y

def substPairs (b : Nat → Term Nat) (pairs : List (Term Nat × Term Nat)) : List (Term Nat × Term Nat) :=
  pairs.map fun p => (p.1.subst b, p.2.subst b)

def orient : Term Nat → Term Nat → Option (Nat × Term Nat)
  | .var x, u => some (x, u)
  | u, .var x => some (x, u)
  | _, _ => none

/-- The second component is the fuel left. -/
def solve : Nat → List (Term Nat × Term Nat) → (Nat → Term Nat) → Unify × Nat
  | 0, _, _ => (.fuel, 0)
  | n + 1, [], μ => (.unifier μ, n)
  | n + 1, (s, t) :: rest, μ =>
    if s = t then solve n rest μ
    else match orient s t with
      | some (x, u) =>
        if u.occurs x then (.clash, n)
        else solve n (substPairs (bind x u) rest) (fun y => (μ y).subst (bind x u))
      | none =>
        match s, t with
        | .app f ss, .app g ts =>
          if f = g ∧ ss.length = ts.length then solve n (ss.zip ts ++ rest) μ else (.clash, n)
        | _, _ => (.clash, n)

def unify (fuel : Nat) (s t : Term Nat) : Unify × Nat := solve fuel [(s, t)] Term.var

def Unifies {W : Type} (θ : Nat → Term W) (pairs : List (Term Nat × Term Nat)) : Prop :=
  ∀ p ∈ pairs, p.1.subst θ = p.2.subst θ

theorem unifies_cons {W : Type} {θ : Nat → Term W} {s t : Term Nat} {rest : List (Term Nat × Term Nat)} :
    Unifies θ ((s, t) :: rest) ↔ s.subst θ = t.subst θ ∧ Unifies θ rest := by
  simp [Unifies]

theorem unifies_append {W : Type} {θ : Nat → Term W} {a b : List (Term Nat × Term Nat)} :
    Unifies θ (a ++ b) ↔ Unifies θ a ∧ Unifies θ b := by
  simp only [Unifies, List.mem_append]
  constructor
  · intro h; exact ⟨fun p m => h p (Or.inl m), fun p m => h p (Or.inr m)⟩
  · rintro ⟨h₁, h₂⟩ p (m | m)
    · exact h₁ p m
    · exact h₂ p m

theorem unifies_zip {W : Type} {θ : Nat → Term W} :
    ∀ {ss ts : List (Term Nat)}, ss.length = ts.length →
      (Unifies θ (ss.zip ts) ↔ ss.map (Term.subst θ) = ts.map (Term.subst θ))
  | [], [], _ => by simp [Unifies]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: ss, t :: ts, h => by
    simp only [List.zip_cons_cons, unifies_cons, List.map_cons, List.cons.injEq]
    rw [unifies_zip (by simpa using h)]

theorem unifies_substPairs {W : Type} {θ : Nat → Term W} {b : Nat → Term Nat} {pairs : List (Term Nat × Term Nat)}
    (fixed : ∀ y, (b y).subst θ = θ y) : Unifies θ (substPairs b pairs) ↔ Unifies θ pairs := by
  have same : ∀ t : Term Nat, (t.subst b).subst θ = t.subst θ := fun t => by
    rw [Term.subst_subst]; exact Term.subst_congr fixed t
  constructor
  · intro h p m
    have := h (p.1.subst b, p.2.subst b) (List.mem_map.mpr ⟨p, m, rfl⟩)
    simpa [same] using this
  · intro h q m
    obtain ⟨p, m', rfl⟩ := List.mem_map.mp m
    simpa [same] using h p m'

theorem bind_fixed {W : Type} {θ : Nat → Term W} {x : Nat} {u : Term Nat} (solved : θ x = u.subst θ) :
    ∀ y, (bind x u y).subst θ = θ y := by
  intro y
  by_cases e : y = x
  · subst e; simp [bind, solved]
  · simp [bind, e]

theorem orient_some {s t : Term Nat} {x : Nat} {u : Term Nat} (h : orient s t = some (x, u)) :
    (s = .var x ∧ t = u) ∨ (t = .var x ∧ s = u) := by
  unfold orient at h
  split at h <;> simp_all

theorem orient_none {s t : Term Nat} (h : orient s t = none) :
    ∃ f ss g ts, s = .app f ss ∧ t = .app g ts := by
  cases s with
  | var x => simp [orient] at h
  | app f ss =>
    cases t with
    | var x => simp [orient] at h
    | app g ts => exact ⟨f, ss, g, ts, rfl, rfl⟩

/-- In both orientations the pair is `x` against `u`. -/
theorem pair_unifies {W : Type} {θ : Nat → Term W} {s t : Term Nat} {x : Nat} {u : Term Nat}
    (h : (s = .var x ∧ t = u) ∨ (t = .var x ∧ s = u)) : s.subst θ = t.subst θ ↔ θ x = u.subst θ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [eq_comm]

theorem not_var_of_ne {s t : Term Nat} {x : Nat} {u : Term Nat}
    (h : (s = .var x ∧ t = u) ∨ (t = .var x ∧ s = u)) (different : s ≠ t) : u ≠ .var x := by
  rintro rfl
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact different rfl

theorem solve_clash : ∀ (n : Nat) (pairs : List (Term Nat × Term Nat)) (μ : Nat → Term Nat),
    (solve n pairs μ).1 = .clash → ∀ {W : Type} (θ : Nat → Term W), ¬ Unifies θ pairs
  | 0, _, _, h => by simp [solve] at h
  | n + 1, [], μ, h => by simp [solve] at h
  | n + 1, (s, t) :: rest, μ, h => by
    intro θ unifies
    rw [unifies_cons] at unifies
    unfold solve at h
    split at h
    · exact solve_clash n rest μ h θ unifies.2
    · rename_i different
      split at h
      · rename_i x u oriented
        have shape := orient_some oriented
        have solved := (pair_unifies shape).mp unifies.1
        split at h
        · rename_i present
          have := (Term.size_occurs present θ).2 (not_var_of_ne shape different)
          rw [solved] at this
          omega
        · exact solve_clash n _ _ h θ ((unifies_substPairs (bind_fixed solved)).mpr unifies.2)
      · rename_i oriented
        obtain ⟨f, ss, g, ts, rfl, rfl⟩ := orient_none oriented
        simp only at h
        split at h
        · rename_i heads
          apply solve_clash n _ _ h θ
          rw [unifies_append, unifies_zip heads.2]
          simp only [Term.subst_app, Term.app.injEq] at unifies
          exact ⟨unifies.1.2, unifies.2⟩
        · rename_i heads
          simp only [Term.subst_app, Term.app.injEq] at unifies
          exact heads ⟨unifies.1.1, by simpa using congrArg List.length unifies.1.2⟩

theorem solve_sound : ∀ (n : Nat) (pairs : List (Term Nat × Term Nat)) (μ ν : Nat → Term Nat),
    (solve n pairs μ).1 = .unifier ν → ∃ ρ : Nat → Term Nat, (∀ y, ν y = (μ y).subst ρ) ∧ Unifies ρ pairs
  | 0, _, _, _, h => by simp [solve] at h
  | n + 1, [], μ, ν, h => by
    simp only [solve, Unify.unifier.injEq] at h
    subst h
    exact ⟨Term.var, fun y => (Term.subst_id _).symm, by simp [Unifies]⟩
  | n + 1, (s, t) :: rest, μ, ν, h => by
    unfold solve at h
    split at h
    · rename_i same
      obtain ⟨ρ, image, unifies⟩ := solve_sound n rest μ ν h
      exact ⟨ρ, image, unifies_cons.mpr ⟨by rw [same], unifies⟩⟩
    · rename_i different
      split at h
      · rename_i x u oriented
        have shape := orient_some oriented
        split at h
        · cases h
        · rename_i absent
          simp only [Bool.not_eq_true] at absent
          obtain ⟨ρ, image, unifies⟩ := solve_sound n _ _ ν h
          refine ⟨fun y => (bind x u y).subst ρ, fun y => by rw [image y, Term.subst_subst], ?_⟩
          have keep : u.subst (bind x u) = u :=
            Term.subst_not_occurs absent _ fun y ne => by simp [bind, ne]
          refine unifies_cons.mpr ⟨(pair_unifies shape).mpr ?_, ?_⟩
          · rw [← Term.subst_subst, keep]; simp [bind]
          · intro p member
            have := unifies (p.1.subst (bind x u), p.2.subst (bind x u))
              (by simp only [substPairs, List.mem_map]; exact ⟨p, member, rfl⟩)
            simpa [Term.subst_subst] using this
      · rename_i oriented
        obtain ⟨f, ss, g, ts, rfl, rfl⟩ := orient_none oriented
        simp only at h
        split at h
        · rename_i heads
          obtain ⟨ρ, image, unifies⟩ := solve_sound n _ μ ν h
          rw [unifies_append, unifies_zip heads.2] at unifies
          refine ⟨ρ, image, unifies_cons.mpr ⟨?_, unifies.2⟩⟩
          simp [heads.1, unifies.1]
        · cases h

theorem solve_general : ∀ (n : Nat) (pairs : List (Term Nat × Term Nat)) (μ ν : Nat → Term Nat),
    (solve n pairs μ).1 = .unifier ν → ∀ {W : Type} (θ : Nat → Term W), Unifies θ pairs →
      (∀ y, θ y = (μ y).subst θ) → ∀ y, θ y = (ν y).subst θ
  | 0, _, _, _, h => by simp [solve] at h
  | n + 1, [], μ, ν, h => by
    simp only [solve, Unify.unifier.injEq] at h
    subst h
    intro θ _ fixed
    exact fixed
  | n + 1, (s, t) :: rest, μ, ν, h => by
    intro θ unifies fixed
    rw [unifies_cons] at unifies
    unfold solve at h
    split at h
    · exact solve_general n rest μ ν h θ unifies.2 fixed
    · split at h
      · rename_i x u oriented
        have solved := (pair_unifies (orient_some oriented)).mp unifies.1
        split at h
        · cases h
        · refine solve_general n _ _ ν h θ ((unifies_substPairs (bind_fixed solved)).mpr unifies.2) ?_
          intro y
          rw [Term.subst_subst, Term.subst_congr (bind_fixed solved)]
          exact fixed y
      · rename_i oriented
        obtain ⟨f, ss, g, ts, rfl, rfl⟩ := orient_none oriented
        simp only at h
        split at h
        · rename_i heads
          refine solve_general n _ μ ν h θ ?_ fixed
          rw [unifies_append, unifies_zip heads.2]
          simp only [Term.subst_app, Term.app.injEq] at unifies
          exact ⟨unifies.1.2, unifies.2⟩
        · cases h

theorem unify_unifier {fuel : Nat} {s t : Term Nat} {μ : Nat → Term Nat} (h : (unify fuel s t).1 = .unifier μ) :
    s.subst μ = t.subst μ ∧
      ∀ {W : Type} (θ : Nat → Term W), s.subst θ = t.subst θ → ∀ y, θ y = (μ y).subst θ := by
  constructor
  · obtain ⟨ρ, image, unifies⟩ := solve_sound fuel [(s, t)] Term.var μ h
    have := (unifies_cons.mp unifies).1
    have same : μ = ρ := funext fun y => by rw [image y]; simp
    rw [same]; exact this
  · intro W θ unifies
    exact solve_general fuel [(s, t)] Term.var μ h θ (unifies_cons.mpr ⟨unifies, by simp [Unifies]⟩)
      fun y => by simp

theorem unify_clash {fuel : Nat} {s t : Term Nat} (h : (unify fuel s t).1 = .clash) {W : Type}
    (θ : Nat → Term W) : s.subst θ ≠ t.subst θ := fun same =>
  solve_clash fuel [(s, t)] Term.var h θ (unifies_cons.mpr ⟨same, by simp [Unifies]⟩)

end Fang.Ueq
