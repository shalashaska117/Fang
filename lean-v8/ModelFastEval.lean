/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The step-counted evaluator of `ModelSteps` over any finite structure given by its lookups, and a cheaper way to
   decide a sentence. The checker of `ModelSteps` evaluates a sentence under every assignment of its free variables, so
   a clause with k variables costs at least (size + 1)^k steps. Here the free variables are bound by universal
   quantifiers first and the rewriting pass of `ModelRewrite` moves each quantifier inward, past the disjuncts that do
   not use its variable; short-circuiting then skips every assignment of the inner variables once an outer literal
   decides the disjunction. `sentenceSteps_iff` states the result for the original formula. This module imports no
   extracted code. -/
import ModelSteps

namespace Fang.TptpCandidate.FullFof.Model.Fast

open Fang.TptpCandidate.FullFof.Model
open NamedQuantified (update)

/-! Finite structures given by their lookups. -/

/-- A structure over `Fin (size + 1)`. -/
structure Lookup where
  size : Nat
  function : String → List (Fin (size + 1)) → Fin (size + 1)
  predicate : String → List (Fin (size + 1)) → Bool

abbrev Lookup.Element (lookup : Lookup) : Type := Fin (lookup.size + 1)

def Lookup.element (lookup : Lookup) (value : Nat) : lookup.Element :=
  ⟨value % (lookup.size + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def Lookup.interpretation (lookup : Lookup) : Source.Interpretation lookup.Element where
  function := lookup.function
  predicate name arguments := lookup.predicate name arguments = true

instance (lookup : Lookup) : Nonempty lookup.Element := ⟨lookup.element 0⟩

/-- The lookups of a model of `ModelSemantics`. -/
def ofModel (model : FiniteModel) : Lookup := ⟨model.size, model.function, model.predicate⟩

theorem ofModel_interpretation (model : FiniteModel) : (ofModel model).interpretation = model.interpretation := rfl

/-! The evaluator. -/

def evalFormula (lookup : Lookup) (valuation : String → lookup.Element) : Formula → Bool
  | .atom name arguments => lookup.predicate name (arguments.map (Source.Term.eval lookup.interpretation valuation))
  | .equal left right =>
    decide (left.eval lookup.interpretation valuation = right.eval lookup.interpretation valuation)
  | .truth => true
  | .falsity => false
  | .neg body => !evalFormula lookup valuation body
  | .pair .conj left right => evalFormula lookup valuation left && evalFormula lookup valuation right
  | .pair .disj left right => evalFormula lookup valuation left || evalFormula lookup valuation right
  | .pair .implies left right => !evalFormula lookup valuation left || evalFormula lookup valuation right
  | .pair .reverse left right => !evalFormula lookup valuation right || evalFormula lookup valuation left
  | .pair .iff left right => evalFormula lookup valuation left == evalFormula lookup valuation right
  | .pair .xor left right => evalFormula lookup valuation left != evalFormula lookup valuation right
  | .pair .nand left right => !(evalFormula lookup valuation left && evalFormula lookup valuation right)
  | .pair .nor left right => !(evalFormula lookup valuation left || evalFormula lookup valuation right)
  | .all name body => (List.finRange (lookup.size + 1)).all fun value =>
      evalFormula lookup (update valuation name value) body
  | .ex name body => (List.finRange (lookup.size + 1)).any fun value =>
      evalFormula lookup (update valuation name value) body

theorem evalFormula_iff (lookup : Lookup) (formula : Formula) (valuation : String → lookup.Element) :
    evalFormula lookup valuation formula = true ↔ formula.Holds lookup.interpretation valuation := by
  induction formula generalizing valuation with
  | atom name arguments => simp [evalFormula, Formula.Holds, Lookup.interpretation]
  | equal left right => simp [evalFormula, Formula.Holds]
  | truth => simp [evalFormula, Formula.Holds]
  | falsity => simp [evalFormula, Formula.Holds]
  | neg body ih =>
    simp only [evalFormula, Formula.Holds, ← ih valuation]
    cases evalFormula lookup valuation body <;> simp
  | pair operator left right ihl ihr =>
    simp only [Formula.Holds, ← ihl valuation, ← ihr valuation]
    cases operator <;> simp only [evalFormula, Binary.meaning] <;>
      cases evalFormula lookup valuation left <;> cases evalFormula lookup valuation right <;> simp
  | all name body ih => simp [evalFormula, Formula.Holds, ih, List.mem_finRange]
  | ex name body ih => simp [evalFormula, Formula.Holds, ih, List.mem_finRange]

/-- `evalFormula` with one step per node, as `ModelSteps.evalSteps`. -/
def evalSteps (lookup : Lookup) : Formula → (String → lookup.Element) → Nat → Option (Bool × Nat)
  | _, _, 0 => none
  | .atom name arguments, valuation, fuel + 1 =>
    some (lookup.predicate name (arguments.map (Source.Term.eval lookup.interpretation valuation)), fuel)
  | .equal left right, valuation, fuel + 1 =>
    some (decide (left.eval lookup.interpretation valuation = right.eval lookup.interpretation valuation), fuel)
  | .truth, _, fuel + 1 => some (true, fuel)
  | .falsity, _, fuel + 1 => some (false, fuel)
  | .neg body, valuation, fuel + 1 =>
    match evalSteps lookup body valuation fuel with
    | none => none
    | some (value, left) => some (!value, left)
  | .pair .conj first second, valuation, fuel + 1 =>
    match evalSteps lookup first valuation fuel with
    | none => none
    | some (false, left) => some (false, left)
    | some (true, left) => evalSteps lookup second valuation left
  | .pair .disj first second, valuation, fuel + 1 =>
    match evalSteps lookup first valuation fuel with
    | none => none
    | some (true, left) => some (true, left)
    | some (false, left) => evalSteps lookup second valuation left
  | .pair .implies first second, valuation, fuel + 1 =>
    match evalSteps lookup first valuation fuel with
    | none => none
    | some (false, left) => some (true, left)
    | some (true, left) => evalSteps lookup second valuation left
  | .pair .reverse first second, valuation, fuel + 1 =>
    match evalSteps lookup second valuation fuel with
    | none => none
    | some (false, left) => some (true, left)
    | some (true, left) => evalSteps lookup first valuation left
  | .pair .nand first second, valuation, fuel + 1 =>
    match evalSteps lookup first valuation fuel with
    | none => none
    | some (false, left) => some (true, left)
    | some (true, left) =>
      match evalSteps lookup second valuation left with
      | none => none
      | some (value, rest) => some (!value, rest)
  | .pair .nor first second, valuation, fuel + 1 =>
    match evalSteps lookup first valuation fuel with
    | none => none
    | some (true, left) => some (false, left)
    | some (false, left) =>
      match evalSteps lookup second valuation left with
      | none => none
      | some (value, rest) => some (!value, rest)
  | .pair .iff first second, valuation, fuel + 1 =>
    match evalSteps lookup first valuation fuel with
    | none => none
    | some (one, left) =>
      match evalSteps lookup second valuation left with
      | none => none
      | some (other, rest) => some (one == other, rest)
  | .pair .xor first second, valuation, fuel + 1 =>
    match evalSteps lookup first valuation fuel with
    | none => none
    | some (one, left) =>
      match evalSteps lookup second valuation left with
      | none => none
      | some (other, rest) => some (one != other, rest)
  | .all name body, valuation, fuel + 1 =>
    allSteps (fun value left => evalSteps lookup body (update valuation name value) left)
      (List.finRange (lookup.size + 1)) fuel
  | .ex name body, valuation, fuel + 1 =>
    anySteps (fun value left => evalSteps lookup body (update valuation name value) left)
      (List.finRange (lookup.size + 1)) fuel

/-- A finished step-counted evaluation gives the value of `evalFormula`. -/
theorem evalSteps_value (lookup : Lookup) (formula : Formula) :
    ∀ (valuation : String → lookup.Element) (fuel : Nat) (result : Bool) (rest : Nat),
      evalSteps lookup formula valuation fuel = some (result, rest) →
        result = evalFormula lookup valuation formula := by
  induction formula with
  | atom name arguments =>
    intro valuation fuel result rest done
    cases fuel with
    | zero => simp [evalSteps] at done
    | succ fuel =>
      simp only [evalSteps, Option.some.injEq, Prod.mk.injEq] at done
      simp [evalFormula, ← done.1]
  | equal left right =>
    intro valuation fuel result rest done
    cases fuel with
    | zero => simp [evalSteps] at done
    | succ fuel =>
      simp only [evalSteps, Option.some.injEq, Prod.mk.injEq] at done
      simp [evalFormula, ← done.1]
  | truth =>
    intro valuation fuel result rest done
    cases fuel with
    | zero => simp [evalSteps] at done
    | succ fuel =>
      simp only [evalSteps, Option.some.injEq, Prod.mk.injEq] at done
      simp [evalFormula, ← done.1]
  | falsity =>
    intro valuation fuel result rest done
    cases fuel with
    | zero => simp [evalSteps] at done
    | succ fuel =>
      simp only [evalSteps, Option.some.injEq, Prod.mk.injEq] at done
      simp [evalFormula, ← done.1]
  | neg body ih =>
    intro valuation fuel result rest done
    cases fuel with
    | zero => simp [evalSteps] at done
    | succ fuel =>
      simp only [evalSteps] at done
      cases found : evalSteps lookup body valuation fuel with
      | none => simp [found] at done
      | some pair =>
        obtain ⟨value, left⟩ := pair
        simp only [found, Option.some.injEq, Prod.mk.injEq] at done
        simp [evalFormula, ← done.1, ih valuation fuel value left found]
  | pair operator first second ihFirst ihSecond =>
    intro valuation fuel result rest done
    cases fuel with
    | zero => simp [evalSteps] at done
    | succ fuel =>
      cases operator with
      | conj | disj | implies | nand | nor | iff | xor =>
        simp only [evalSteps] at done
        cases found : evalSteps lookup first valuation fuel with
        | none => simp [found] at done
        | some pair =>
          obtain ⟨one, left⟩ := pair
          have head := ihFirst valuation fuel one left found
          cases one <;> simp only [found] at done <;>
            first
            | (simp only [Option.some.injEq, Prod.mk.injEq] at done; simp [evalFormula, ← head, ← done.1])
            | (have tail := ihSecond valuation left result rest done; simp [evalFormula, ← head, ← tail])
            | (cases again : evalSteps lookup second valuation left with
               | none => simp [again] at done
               | some other =>
                 obtain ⟨two, final⟩ := other
                 have tail := ihSecond valuation left two final again
                 simp only [again, Option.some.injEq, Prod.mk.injEq] at done
                 simp [evalFormula, ← head, ← tail, ← done.1])
      | reverse =>
        simp only [evalSteps] at done
        cases found : evalSteps lookup second valuation fuel with
        | none => simp [found] at done
        | some pair =>
          obtain ⟨one, left⟩ := pair
          have head := ihSecond valuation fuel one left found
          cases one with
          | false =>
            simp only [found, Option.some.injEq, Prod.mk.injEq] at done
            simp [evalFormula, ← head, ← done.1]
          | true =>
            simp only [found] at done
            have tail := ihFirst valuation left result rest done
            simp [evalFormula, ← head, ← tail]
  | all name body ih =>
    intro valuation fuel result rest done
    cases fuel with
    | zero => simp [evalSteps] at done
    | succ fuel =>
      simp only [evalSteps] at done
      simp only [evalFormula]
      exact allSteps_value (fun value fuel result rest found => ih _ fuel result rest found) _ fuel result rest done
  | ex name body ih =>
    intro valuation fuel result rest done
    cases fuel with
    | zero => simp [evalSteps] at done
    | succ fuel =>
      simp only [evalSteps] at done
      simp only [evalFormula]
      exact anySteps_value (fun value fuel result rest found => ih _ fuel result rest found) _ fuel result rest done

/-! Universal closure. -/

/-- `∀ names, formula`, the first name outermost. -/
def closeAll : List String → Formula → Formula
  | [], formula => formula
  | name :: rest, formula => .all name (closeAll rest formula)

theorem closeAll_holds {D : Type} (model : Source.Interpretation D) (formula : Formula) :
    ∀ (names : List String) (valuation : String → D),
      (closeAll names formula).Holds model valuation ↔
        ∀ other : String → D, (∀ name, name ∉ names → other name = valuation name) →
          formula.Holds model other := by
  intro names
  induction names with
  | nil =>
    intro valuation
    simp only [closeAll]
    constructor
    · intro holds other same
      have equal : other = valuation := funext fun name => same name (by simp)
      subst equal
      exact holds
    · intro holds
      exact holds valuation (fun _ _ => rfl)
  | cons first rest ih =>
    intro valuation
    simp only [closeAll, Formula.Holds]
    constructor
    · intro holds other same
      refine (ih (update valuation first (other first))).mp (holds (other first)) other ?_
      intro name absent
      by_cases equal : name = first
      · subst equal
        simp [update]
      · simp only [update, equal, ↓reduceIte]
        exact same name (by simp [equal, absent])
    · intro holds value
      refine (ih (update valuation first value)).mpr ?_
      intro other same
      apply holds other
      intro name absent
      have different : name ≠ first := fun equal => absent (by simp [equal])
      have outside : name ∉ rest := fun member => absent (List.mem_cons_of_mem _ member)
      rw [same name outside]
      simp [update, different]

/-! Sentences and statement lists. -/

/-- Decide `∀ valuation, formula.Holds` on the rewritten universal closure, within `fuel` steps. -/
def sentenceSteps (lookup : Lookup) (formula : Formula) (fuel : Nat) : Decided :=
  if formulaWithin (freeVariables formula) formula then
    match evalSteps lookup (rewrite (closeAll (freeVariables formula) formula)) (fun _ => lookup.element 0) fuel with
    | some (result, rest) => .value result rest
    | none => .work
  else .scope

theorem sentenceSteps_iff {lookup : Lookup} {formula : Formula} {fuel : Nat} {result : Bool} {rest : Nat}
    (decided : sentenceSteps lookup formula fuel = .value result rest) :
    result = true ↔ ∀ valuation, formula.Holds lookup.interpretation valuation := by
  unfold sentenceSteps at decided
  split at decided
  · rename_i covered
    have within := (formulaWithin_iff _ formula).mp covered
    cases found : evalSteps lookup (rewrite (closeAll (freeVariables formula) formula))
        (fun _ => lookup.element 0) fuel with
    | none => simp [found] at decided
    | some pair =>
      obtain ⟨value, left⟩ := pair
      simp only [found, Decided.value.injEq] at decided
      obtain ⟨rfl, rfl⟩ := decided
      rw [evalSteps_value lookup _ _ fuel value left found, evalFormula_iff,
        rewrite_holds lookup.interpretation, closeAll_holds]
      constructor
      · intro holds valuation
        classical
        let base : String → lookup.Element := fun _ => lookup.element 0
        let joined : String → lookup.Element := fun name =>
          if name ∈ freeVariables formula then valuation name else base name
        have passes := holds joined (by
          intro name absent
          simp only [joined, base, absent, ↓reduceIte])
        refine (holds_agree lookup.interpretation formula ?_ within).mp passes
        intro name member
        simp only [joined, member, ↓reduceIte]
      · intro holds other _
        exact holds other
  · cases decided

/-- The scope test is the one of `ModelSteps`, made before any evaluation. -/
theorem sentenceSteps_scope (lookup : Lookup) (formula : Formula) (fuel : Nat) :
    sentenceSteps lookup formula fuel = .scope ↔ formulaWithin (freeVariables formula) formula = false := by
  unfold sentenceSteps
  by_cases covered : formulaWithin (freeVariables formula) formula = true
  · simp only [covered, ↓reduceIte, Bool.true_eq_false, iff_false]
    split <;> simp
  · simp [covered]

theorem old_sentenceSteps_scope (model : FiniteModel) (formula : Formula) (fuel : Nat) :
    Model.sentenceSteps model formula fuel = .scope ↔ formulaWithin (freeVariables formula) formula = false := by
  unfold Model.sentenceSteps
  by_cases covered : formulaWithin (freeVariables formula) formula = true
  · simp only [covered, ↓reduceIte, Bool.true_eq_false, iff_false]
    split <;> simp
  · simp [covered]

/-- Decide each statement in turn with one shared step budget; the steps left at the end. -/
def checkSteps (lookup : Lookup) : Nat → List Formula → Nat → Except StepFailure Nat
  | _, [], fuel => .ok fuel
  | index, formula :: rest, fuel =>
    match sentenceSteps lookup formula fuel with
    | .value true left => checkSteps lookup (index + 1) rest left
    | .value false _ => .error (.rejected (.statement index))
    | .scope => .error (.rejected (.scope index))
    | .work => .error .work

theorem checkSteps_sound (lookup : Lookup) :
    ∀ (formulas : List Formula) (index fuel left : Nat), checkSteps lookup index formulas fuel = .ok left →
      ∀ formula ∈ formulas, ∀ valuation, formula.Holds lookup.interpretation valuation := by
  intro formulas
  induction formulas with
  | nil => intro _ _ _ _ formula member; cases member
  | cons first others ih =>
    intro index fuel final accepted formula member
    simp only [checkSteps] at accepted
    split at accepted
    · rename_i rest decided
      rcases List.mem_cons.mp member with same | later
      · subst same
        exact (sentenceSteps_iff decided).mp rfl
      · exact ih (index + 1) rest final accepted formula later
    · cases accepted
    · cases accepted
    · cases accepted

/-! Agreement with the checker of `ModelSteps` on a model of `ModelSemantics`. -/

/-- Two decisions of one sentence agree: equal values, or both out of scope, or one ran out of steps. -/
theorem sentence_agree (model : FiniteModel) (formula : Formula) (fuel fuel' : Nat) :
    (∀ first left second right, Model.sentenceSteps model formula fuel = .value first left →
        sentenceSteps (ofModel model) formula fuel' = .value second right → first = second) ∧
      (Model.sentenceSteps model formula fuel = .scope ↔ sentenceSteps (ofModel model) formula fuel' = .scope) := by
  constructor
  · intro first left second right old new
    have one := Model.sentenceSteps_iff old
    have two := sentenceSteps_iff new
    rw [ofModel_interpretation] at two
    exact Bool.eq_iff_iff.mpr (one.trans two.symm)
  · rw [old_sentenceSteps_scope, sentenceSteps_scope]

/-- Results of two statement checks that agree unless one of them ran out of steps. -/
def Agree {α β : Type} (old : Except StepFailure α) (new : Except StepFailure β) : Prop :=
  old = .error .work ∨ new = .error .work ∨ (∃ a b, old = .ok a ∧ new = .ok b) ∨
    (∃ reason, old = .error (.rejected reason) ∧ new = .error (.rejected reason))

theorem checkSteps_agree (model : FiniteModel) :
    ∀ (formulas : List Formula) (index fuel fuel' : Nat),
      Agree (Model.checkSteps model index formulas fuel) (checkSteps (ofModel model) index formulas fuel') := by
  intro formulas
  induction formulas with
  | nil => intro index fuel fuel'; exact Or.inr (Or.inr (Or.inl ⟨fuel, fuel', rfl, rfl⟩))
  | cons formula rest ih =>
    intro index fuel fuel'
    obtain ⟨values, scopes⟩ := sentence_agree model formula fuel fuel'
    simp only [Model.checkSteps, checkSteps]
    cases old : Model.sentenceSteps model formula fuel with
    | work => exact Or.inl rfl
    | scope =>
      have new := scopes.mp old
      simp only [new]
      exact Or.inr (Or.inr (Or.inr ⟨.scope index, rfl, rfl⟩))
    | value first left =>
      cases new : sentenceSteps (ofModel model) formula fuel' with
      | work => exact Or.inr (Or.inl rfl)
      | scope => exact absurd (scopes.mpr new) (by simp [old])
      | value second right =>
        have same := values first left second right old new
        subst same
        cases first with
        | true => exact ih (index + 1) left right
        | false => exact Or.inr (Or.inr (Or.inr ⟨.statement index, rfl, rfl⟩))

end Fang.TptpCandidate.FullFof.Model.Fast
