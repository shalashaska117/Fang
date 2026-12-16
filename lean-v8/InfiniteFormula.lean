/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license. -/
import InfiniteModel

namespace Fang.TptpCandidate.FullFof.Infinite

/-- Quantifier-free compilation. Quantifiers are handled only by the prefix checker. -/
def compile (model : Model) : Formula → Option Expr
  | .truth => some (.constant true)
  | .falsity => some (.constant false)
  | .atom name args => some (.constant (model.predicate name args.length))
  | .equal left right => some (equal (normalize model left) (normalize model right))
  | .neg body => (compile model body).map negate
  | .pair op left right => do
    let first ← compile model left
    let second ← compile model right
    pure (binary op first second)
  | .all _ _ | .ex _ _ => none

theorem compile_sound (model : Model) (formula : Formula) (expr : Expr)
    (accepted : compile model formula = some expr) (valuation : String → Nat) :
    expr.Holds valuation ↔ formula.Holds model.interpretation valuation := by
  induction formula generalizing expr with
  | truth => cases accepted; simp [Expr.Holds, Formula.Holds]
  | falsity => cases accepted; simp [Expr.Holds, Formula.Holds]
  | atom name args =>
    cases accepted
    simp [Expr.Holds, Formula.Holds, Model.interpretation]
  | equal left right =>
    cases accepted
    simpa [Formula.Holds, normalize_sound] using equal_sound (normalize model left) (normalize model right) valuation
  | neg body ih =>
    simp only [compile, Option.map_eq_some_iff] at accepted
    obtain ⟨inner, success, rfl⟩ := accepted
    simpa [Formula.Holds, ih inner success] using negate_sound inner valuation
  | pair op left right ihl ihr =>
    cases firstRun : compile model left with
    | none => simp [compile, firstRun] at accepted
    | some first =>
      cases secondRun : compile model right with
      | none => simp [compile, firstRun, secondRun] at accepted
      | some second =>
        simp [compile, firstRun, secondRun] at accepted
        subst expr
        simpa [Formula.Holds, ihl first firstRun, ihr second secondRun] using binary_sound op first second valuation
  | all name body _ => cases accepted
  | ex name body _ => cases accepted

/-- Every admitted universal prefix is checked for all valuations, including free CNF variables. -/
def check (model : Model) : Formula → Bool
  | .all _ body => check model body
  | formula => decide (compile model formula = some (.constant true))

theorem check_sound (model : Model) (formula : Formula) (accepted : check model formula = true) :
    ∀ valuation, formula.Holds model.interpretation valuation := by
  induction formula with
  | all name body ih =>
    intro valuation value
    exact ih accepted (NamedQuantified.update valuation name value)
  | atom name args | equal name args | truth | falsity | neg name _ | pair name args rest _ _ | ex name args _ =>
    have compiled : compile model _ = some (.constant true) := of_decide_eq_true accepted
    intro valuation
    exact (compile_sound model _ _ compiled valuation).mp rfl

def Expr.value (valuation : String → Nat) : Expr → Bool
  | .constant value => value
  | .equal left right => decide (left.eval valuation = right.eval valuation)
  | .neg body => !body.value valuation
  | .conj left right => left.value valuation && right.value valuation
  | .disj left right => left.value valuation || right.value valuation

theorem Expr.value_iff (expr : Expr) (valuation : String → Nat) :
    expr.value valuation = true ↔ expr.Holds valuation := by
  induction expr with
  | constant value => rfl
  | equal left right => simp [Expr.value, Expr.Holds]
  | neg body ih => simp [Expr.value, Expr.Holds, ← ih]
  | conj left right ihl ihr => simp [Expr.value, Expr.Holds, ihl, ihr]
  | disj left right ihl ihr => simp [Expr.value, Expr.Holds, ihl, ihr]

/-- A finite natural assignment refutes a universal prefix. The first version uses zero for each binder. -/
def counterexample (model : Model) : Formula → Bool
  | .all _ body => counterexample model body
  | formula =>
    match compile model formula with
    | some expr => !expr.value (fun _ => 0)
    | none => false

theorem counterexample_sound (model : Model) (formula : Formula)
    (accepted : counterexample model formula = true) :
    ¬formula.Holds model.interpretation (fun _ => 0) := by
  induction formula with
  | all name body ih =>
    intro holds
    have zero : NamedQuantified.update (fun _ : String => 0) name 0 = (fun _ => 0) := by
      funext key
      simp [NamedQuantified.update]
    have instanceAtZero := holds 0
    rw [zero] at instanceAtZero
    exact ih accepted instanceAtZero
  | atom name args | equal name args | truth | falsity | neg name _ | pair name args rest _ _ | ex name args _ =>
    unfold counterexample at accepted
    split at accepted
    · rename_i expr compiled
      intro holds
      have value := (Expr.value_iff expr (fun _ => 0)).mpr ((compile_sound model _ _ compiled _).mpr holds)
      simp [value] at accepted
    · cases accepted

end Fang.TptpCandidate.FullFof.Infinite
