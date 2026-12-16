/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license. -/
import FofSyntax
import Mathlib.Tactic.Tauto

namespace Fang.TptpCandidate.FullFof.Infinite

inductive Function where
  | constant : Nat → Function
  | projection : Nat → Nat → Function
  deriving Repr, DecidableEq

def Function.eval : Function → List Nat → Nat
  | .constant offset, _ => offset
  | .projection index offset, args => args[index]?.getD 0 + offset

structure Model where
  functions : List ((String × Nat) × Function)
  predicates : List ((String × Nat) × Bool)
  deriving Repr

def Model.function (model : Model) (name : String) (arity : Nat) : Function :=
  ((model.functions.find? (fun row => row.1 == (name, arity))).map Prod.snd).getD (.constant 0)

def Model.predicate (model : Model) (name : String) (arity : Nat) : Bool :=
  ((model.predicates.find? (fun row => row.1 == (name, arity))).map Prod.snd).getD false

def Model.interpretation (model : Model) : Source.Interpretation Nat where
  function name args := (model.function name args.length).eval args
  predicate name args := model.predicate name args.length = true

structure Affine where
  base : Option String
  offset : Nat
  deriving Repr, DecidableEq

def Affine.eval (value : Affine) (valuation : String → Nat) : Nat :=
  (value.base.map valuation).getD 0 + value.offset

def Affine.add (value : Affine) (offset : Nat) : Affine :=
  ⟨value.base, value.offset + offset⟩

theorem Affine.eval_add (value : Affine) (offset : Nat) (valuation : String → Nat) :
    (value.add offset).eval valuation = value.eval valuation + offset := by
  simp [Affine.add, Affine.eval, Nat.add_assoc]

def normalize (model : Model) : Source.Term → Affine
  | .var name => ⟨some name, 0⟩
  | .app name args =>
    match model.function name args.length with
    | .constant offset => ⟨none, offset⟩
    | .projection index offset =>
      (((args.map (normalize model))[index]?).getD ⟨none, 0⟩).add offset

theorem normalize_sound (model : Model) (term : Source.Term) (valuation : String → Nat) :
    (normalize model term).eval valuation = term.eval model.interpretation valuation := by
  cases term with
  | var name => simp [normalize, Affine.eval, Source.Term.eval]
  | app name args =>
    have children : (args.map (normalize model)).map (fun a => a.eval valuation) =
        args.map (Source.Term.eval model.interpretation valuation) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro child member
      exact normalize_sound model child valuation
    simp only [normalize, Source.Term.eval, Model.interpretation, List.length_map]
    split
    · rename_i offset selected
      simp [selected, Affine.eval, Function.eval]
    · rename_i index offset selected
      simp only [selected, Affine.eval_add, Function.eval]
      simp only [Model.interpretation, Function.eval] at children
      rw [← children]
      simp only [List.getElem?_map]
      cases args[index]? <;> simp [Affine.eval]
termination_by sizeOf term

inductive Expr where
  | constant : Bool → Expr
  | equal : Affine → Affine → Expr
  | neg : Expr → Expr
  | conj : Expr → Expr → Expr
  | disj : Expr → Expr → Expr
  deriving Repr, DecidableEq

def Expr.Holds (valuation : String → Nat) : Expr → Prop
  | .constant value => value = true
  | .equal left right => left.eval valuation = right.eval valuation
  | .neg body => ¬body.Holds valuation
  | .conj left right => left.Holds valuation ∧ right.Holds valuation
  | .disj left right => left.Holds valuation ∨ right.Holds valuation

def equal (left right : Affine) : Expr :=
  if left.base = right.base then .constant (decide (left.offset = right.offset))
  else if left.base = none ∧ left.offset < right.offset then .constant false
  else if right.base = none ∧ right.offset < left.offset then .constant false
  else
    let common := min left.offset right.offset
    .equal ⟨left.base, left.offset - common⟩ ⟨right.base, right.offset - common⟩

theorem equal_sound (left right : Affine) (valuation : String → Nat) :
    (equal left right).Holds valuation ↔ left.eval valuation = right.eval valuation := by
  unfold equal
  split
  · rename_i same
    simp [Expr.Holds, Affine.eval, same]
  · split
    · rename_i small
      simp only [Expr.Holds, Bool.false_eq_true, false_iff]
      simp only [Affine.eval, small.1, Option.map_none, Option.getD_none, Nat.zero_add]
      omega
    · split
      · rename_i small
        simp only [Expr.Holds, Bool.false_eq_true, false_iff]
        simp only [Affine.eval, small.1, Option.map_none, Option.getD_none, Nat.zero_add]
        omega
      · simp only [Expr.Holds, Affine.eval]
        omega

def negate : Expr → Expr
  | .constant value => .constant (!value)
  | .neg body => body
  | body => .neg body

theorem negate_sound (expr : Expr) (valuation : String → Nat) :
    (negate expr).Holds valuation ↔ ¬expr.Holds valuation := by
  cases expr <;> simp [negate, Expr.Holds]

def conjunction (left right : Expr) : Expr :=
  if left = .constant false ∨ right = .constant false then .constant false
  else if left = .constant true then right
  else if right = .constant true ∨ left = right then left
  else if left = negate right ∨ right = negate left then .constant false
  else .conj left right

theorem conjunction_sound (left right : Expr) (valuation : String → Nat) :
    (conjunction left right).Holds valuation ↔ left.Holds valuation ∧ right.Holds valuation := by
  unfold conjunction
  split
  · rename_i zero
    rcases zero with rfl | rfl <;> simp [Expr.Holds]
  · split
    · rename_i one; subst left; simp [Expr.Holds]
    · split
      · rename_i same
        rcases same with rfl | rfl <;> simp [Expr.Holds]
      · split
        · rename_i inverse
          rcases inverse with rfl | rfl <;> simp [Expr.Holds, negate_sound]
        · rfl

def disjunction (left right : Expr) : Expr :=
  if left = .constant true ∨ right = .constant true then .constant true
  else if left = .constant false then right
  else if right = .constant false ∨ left = right then left
  else if left = negate right ∨ right = negate left then .constant true
  else .disj left right

theorem disjunction_sound (left right : Expr) (valuation : String → Nat) :
    (disjunction left right).Holds valuation ↔ left.Holds valuation ∨ right.Holds valuation := by
  unfold disjunction
  split
  · rename_i one
    rcases one with rfl | rfl <;> simp [Expr.Holds]
  · split
    · rename_i zero; subst left; simp [Expr.Holds]
    · split
      · rename_i same
        rcases same with rfl | rfl <;> simp [Expr.Holds]
      · split
        · rename_i inverse
          rcases inverse with rfl | rfl <;> simp [Expr.Holds, negate_sound] <;> tauto
        · rfl

def binary (op : Binary) (left right : Expr) : Expr :=
  match op with
  | .conj => conjunction left right
  | .disj => disjunction left right
  | .implies => disjunction (negate left) right
  | .reverse => disjunction (negate right) left
  | .iff => conjunction (disjunction (negate left) right) (disjunction (negate right) left)
  | .xor => negate (conjunction (disjunction (negate left) right) (disjunction (negate right) left))
  | .nand => negate (conjunction left right)
  | .nor => negate (disjunction left right)

theorem binary_sound (op : Binary) (left right : Expr) (valuation : String → Nat) :
    (binary op left right).Holds valuation ↔ op.meaning (left.Holds valuation) (right.Holds valuation) := by
  cases op <;> simp [binary, Binary.meaning, conjunction_sound, disjunction_sound, negate_sound] <;> tauto

end Fang.TptpCandidate.FullFof.Infinite
