/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Rewriting with a finite rule list: one step at any position, its closures, and their stability under
   substitution and contexts. -/
import UeqTerm
import Mathlib.Data.List.Forall2

namespace Fang.Ueq

open Relation

structure Rule where
  lhs : Term Nat
  rhs : Term Nat
  deriving Repr, DecidableEq

inductive Step (R : List Rule) {W : Type} : Term W → Term W → Prop where
  | root {ρ : Rule} (member : ρ ∈ R) (σ : Nat → Term W) : Step R (ρ.lhs.subst σ) (ρ.rhs.subst σ)
  | arg (f : String) (args : List (Term W)) (i : Nat) (h : i < args.length) {t : Term W} :
      Step R args[i] t → Step R (.app f args) (.app f (args.set i t))

abbrev Steps (R : List Rule) {W : Type} : Term W → Term W → Prop := ReflTransGen (Step R)

def Joinable (R : List Rule) {W : Type} (s t : Term W) : Prop := ∃ u, Steps R s u ∧ Steps R t u

theorem Joinable.refl (R : List Rule) {W : Type} (t : Term W) : Joinable R t t := ⟨t, .refl, .refl⟩

theorem Joinable.symm {R : List Rule} {W : Type} {s t : Term W} (j : Joinable R s t) : Joinable R t s :=
  let ⟨u, a, b⟩ := j; ⟨u, b, a⟩

theorem Step.subst {R : List Rule} {V W : Type} {s t : Term V} (step : Step R s t) (θ : V → Term W) :
    Step R (s.subst θ) (t.subst θ) := by
  induction step with
  | root member σ =>
    rw [Term.subst_subst, Term.subst_subst]
    exact .root member _
  | arg f args i h inner ih =>
    simp only [Term.subst_app, List.map_set]
    have h' : i < (args.map (Term.subst θ)).length := by simpa using h
    have := Step.arg (R := R) f (args.map (Term.subst θ)) i h' (t := _) (by simpa using ih)
    exact this

theorem Steps.subst {R : List Rule} {V W : Type} {s t : Term V} (steps : Steps R s t) (θ : V → Term W) :
    Steps R (s.subst θ) (t.subst θ) := by
  induction steps with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (step.subst θ)

theorem Joinable.subst {R : List Rule} {V W : Type} {s t : Term V} (j : Joinable R s t) (θ : V → Term W) :
    Joinable R (s.subst θ) (t.subst θ) :=
  let ⟨u, a, b⟩ := j; ⟨u.subst θ, a.subst θ, b.subst θ⟩

/-- Congruence at one argument, for several steps. -/
theorem Steps.arg {R : List Rule} {W : Type} {a b : Term W} (steps : Steps R a b) (f : String)
    (args : List (Term W)) (i : Nat) (h : i < args.length) (at_i : args[i] = a) :
    Steps R (.app f args) (.app f (args.set i b)) := by
  induction steps with
  | refl => subst at_i; simp only [List.set_getElem_self]; exact .refl
  | tail _ step ih =>
    rename_i c d _
    refine ih.tail ?_
    have h' : i < (args.set i c).length := by simpa using h
    have := Step.arg (R := R) f (args.set i c) i h' (t := d) (by simpa using step)
    simpa using this

theorem set_middle {α : Type} (pre post : List α) (a b : α) :
    (pre ++ a :: post).set pre.length b = pre ++ b :: post := by
  induction pre with
  | nil => rfl
  | cons x pre ih => simp [ih]

theorem Steps.middle {R : List Rule} {W : Type} {a b : Term W} (steps : Steps R a b) (f : String)
    (pre post : List (Term W)) : Steps R (.app f (pre ++ a :: post)) (.app f (pre ++ b :: post)) := by
  have := steps.arg f (pre ++ a :: post) pre.length (by simp) (by simp)
  rwa [set_middle] at this

/-- Pointwise steps in every argument. -/
theorem Steps.args {R : List Rule} {W : Type} (f : String) :
    ∀ {xs ys : List (Term W)} (pre : List (Term W)), List.Forall₂ (Steps R) xs ys →
      Steps R (.app f (pre ++ xs)) (.app f (pre ++ ys))
  | _, _, _, .nil => .refl
  | x :: xs, y :: ys, pre, .cons head rest =>
    (head.middle f pre xs).trans (by simpa using Steps.args f (pre ++ [y]) rest)

theorem forall₂_map {R : List Rule} {V W : Type} {g k : V → Term W} :
    ∀ {l : List V}, (∀ a ∈ l, Steps R (g a) (k a)) → List.Forall₂ (Steps R) (l.map g) (l.map k)
  | [], _ => .nil
  | a :: l, h => .cons (h a (by simp)) (forall₂_map fun b member => h b (by simp [member]))

theorem forall₂_refl {R : List Rule} {W : Type} : ∀ l : List (Term W), List.Forall₂ (Steps R) l l
  | [] => .nil
  | _ :: l => .cons .refl (forall₂_refl l)

/-- Rewriting the image of every variable rewrites every instance. -/
theorem Steps.pointwise {R : List Rule} {V W : Type} {σ τ : V → Term W} (each : ∀ x, Steps R (σ x) (τ x))
    (t : Term V) : Steps R (t.subst σ) (t.subst τ) := by
  induction t using Term.induction with
  | var x => simpa using each x
  | app f args ih =>
    simpa using Steps.args (R := R) f [] (forall₂_map ih)

theorem Steps.plug {R : List Rule} {W : Type} {a b : Term W} (steps : Steps R a b) :
    ∀ c : Ctx W, Steps R (c.plug a) (c.plug b)
  | .hole => steps
  | .app f pre c post => by simpa [Ctx.plug] using (Steps.plug steps c).middle f pre post

theorem Steps.ctx_pointwise {R : List Rule} {V W : Type} {σ τ : V → Term W} (each : ∀ x, Steps R (σ x) (τ x))
    (w : Term W) : ∀ c : Ctx V, Steps R ((c.subst σ).plug w) ((c.subst τ).plug w)
  | .hole => .refl
  | .app f pre c post => by
    simp only [Ctx.subst, Ctx.plug]
    have all : List.Forall₂ (Steps R)
        (pre.map (Term.subst σ) ++ (c.subst σ).plug w :: post.map (Term.subst σ))
        (pre.map (Term.subst τ) ++ (c.subst τ).plug w :: post.map (Term.subst τ)) :=
      List.rel_append (forall₂_map fun a _ => Steps.pointwise each a)
        (.cons (Steps.ctx_pointwise each w c) (forall₂_map fun a _ => Steps.pointwise each a))
    simpa using Steps.args (R := R) f [] all

/-- A step lifted through one argument position. -/
theorem Step.middle {R : List Rule} {W : Type} {a b : Term W} (step : Step R a b) (f : String)
    (pre post : List (Term W)) : Step R (.app f (pre ++ a :: post)) (.app f (pre ++ b :: post)) := by
  have := Step.arg (R := R) f (pre ++ a :: post) pre.length (by simp) (t := b) (by simpa using step)
  rwa [set_middle] at this

end Fang.Ueq
