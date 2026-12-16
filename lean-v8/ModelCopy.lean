/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Copies of element 0. In a model with folded tables (`ModelCompact`), an argument at or above its position's bound
   reads as element 0. `formulaBound model name formula` is a number K such that the formula has the same truth value
   whatever value at or above K the variable `name` takes, as with element 0 (`formula_copy`): every occurrence of the
   variable is an argument of a folded table at a position with bound at most K, or inside a term whose value does not
   change. A variable in an equation, or an argument of a table that is not folded, gives the bound of the whole
   domain, so nothing is skipped for it.

   The evaluator here is the one of `ModelFastEval` with each quantifier over the elements below a limit for its
   variable; `Covered` states that each limit is at least 1 and at least the bound of every body the variable is
   quantified over, so the restricted quantifier has the value of the full one (`evalStepsR_value`). For a model
   without folded tables every bound is the domain size and the evaluation is the one of `ModelFastEval`. This
   module imports no extracted code. -/
import ModelCompact

namespace Fang.TptpCandidate.FullFof.Model.Fast

open Fang.TptpCandidate.FullFof.Model
open NamedQuantified (update)

/-! Bounds. -/

mutual
/-- At or above this value of `name`, the term has the value it has with element 0. -/
def termBound (model : CModel) (name : String) : Source.Term → Nat
  | .var other => if other = name then model.base.size + 1 else 1
  | .app symbol arguments =>
    match model.functions[(symbol, arguments.length)]? with
    | some folded => foldedBound model name folded.bounds arguments
    | none => termsBound model name arguments
def termsBound (model : CModel) (name : String) : List Source.Term → Nat
  | [] => 1
  | term :: rest => max (termBound model name term) (termsBound model name rest)
/-- The arguments of a folded table: the variable itself at a position costs that position's bound. -/
def foldedBound (model : CModel) (name : String) : List Nat → List Source.Term → Nat
  | bound :: bounds, term :: rest =>
    max (match term with
      | .var other => if other = name then bound else 1
      | _ => termBound model name term) (foldedBound model name bounds rest)
  | [], _ => 1
  | _ :: _, [] => 1
end

def formulaBound (model : CModel) (name : String) : Formula → Nat
  | .atom symbol arguments =>
    match model.predicates[(symbol, arguments.length)]? with
    | some folded => foldedBound model name folded.bounds arguments
    | none => termsBound model name arguments
  | .equal left right => max (termBound model name left) (termBound model name right)
  | .truth | .falsity => 1
  | .neg body => formulaBound model name body
  | .pair _ left right => max (formulaBound model name left) (formulaBound model name right)
  | .all other body | .ex other body => if other = name then 1 else formulaBound model name body

/-! The copy argument. -/

theorem clamp_cons (bound : Nat) (bounds : List Nat) (value : Nat) (values : List Nat) :
    clamp (bound :: bounds) (value :: values) = (if value < bound then value else 0) :: clamp bounds values := rfl

theorem element_zero (model : CModel) : (model.lookup.element 0).val = 0 := by
  simp [Lookup.element]

mutual
theorem term_copy (model : CModel) (name : String) (valuation : String → model.lookup.Element)
    (value : model.lookup.Element) (term : Source.Term) (large : termBound model name term ≤ value.val) :
    term.eval model.lookup.interpretation (update valuation name value) =
      term.eval model.lookup.interpretation (update valuation name (model.lookup.element 0)) := by
  cases term with
  | var other =>
    by_cases same : other = name
    · simp only [termBound, same, ↓reduceIte] at large
      exact absurd value.isLt (by simp only [Lookup.Element, CModel.lookup] at value ⊢; omega)
    · simp [Source.Term.eval, update, same]
  | app symbol arguments =>
    simp only [Source.Term.eval]
    show model.function symbol _ = model.function symbol _
    unfold CModel.function
    simp only [foldedAt_eq]
    simp only [List.length_map]
    simp only [termBound] at large
    split at large
    · rename_i folded found
      rw [found]
      simp only [Folded.read, List.map_map]
      rw [folded_copy model name valuation value folded.bounds arguments large]
    · rename_i absent
      rw [absent]
      simp only
      rw [terms_copy model name valuation value arguments large]
theorem terms_copy (model : CModel) (name : String) (valuation : String → model.lookup.Element)
    (value : model.lookup.Element) (terms : List Source.Term) (large : termsBound model name terms ≤ value.val) :
    terms.map (Source.Term.eval model.lookup.interpretation (update valuation name value)) =
      terms.map (Source.Term.eval model.lookup.interpretation (update valuation name (model.lookup.element 0))) := by
  cases terms with
  | nil => rfl
  | cons term rest =>
    simp only [termsBound, Nat.max_le] at large
    simp only [List.map_cons, term_copy model name valuation value term large.1,
      terms_copy model name valuation value rest large.2]
theorem folded_copy (model : CModel) (name : String) (valuation : String → model.lookup.Element)
    (value : model.lookup.Element) (bounds : List Nat) (terms : List Source.Term)
    (large : foldedBound model name bounds terms ≤ value.val) :
    clamp bounds (terms.map (Fin.val ∘ Source.Term.eval model.lookup.interpretation (update valuation name value))) =
      clamp bounds (terms.map (Fin.val ∘
        Source.Term.eval model.lookup.interpretation (update valuation name (model.lookup.element 0)))) := by
  cases bounds with
  | nil => rfl
  | cons bound rest =>
    cases terms with
    | nil => rfl
    | cons term others =>
      simp only [foldedBound, Nat.max_le] at large
      simp only [List.map_cons, clamp_cons, Function.comp_apply]
      rw [folded_copy model name valuation value rest others large.2]
      congr 1
      cases term with
      | var other =>
        by_cases same : other = name
        · simp only [same, ↓reduceIte] at large
          subst same
          simp only [Source.Term.eval, update, ↓reduceIte, element_zero]
          have notBelow : ¬ value.val < bound := by omega
          simp [notBelow]
        · simp [Source.Term.eval, update, same]
      | app symbol arguments =>
        rw [term_copy model name valuation value (.app symbol arguments) large.1]
end

/-- At or above the bound, a value of `name` gives the formula the truth value of element 0. -/
theorem formula_copy (model : CModel) (name : String) (formula : Formula) :
    ∀ (valuation : String → model.lookup.Element) (value : model.lookup.Element),
      formulaBound model name formula ≤ value.val →
      (formula.Holds model.lookup.interpretation (update valuation name value) ↔
        formula.Holds model.lookup.interpretation (update valuation name (model.lookup.element 0))) := by
  induction formula with
  | atom symbol arguments =>
    intro valuation value large
    simp only [Formula.Holds]
    show model.predicate symbol _ = true ↔ model.predicate symbol _ = true
    unfold CModel.predicate
    simp only [foldedAt_eq]
    simp only [List.length_map]
    simp only [formulaBound] at large
    split at large
    · rename_i folded found
      rw [found]
      simp only [Folded.read, List.map_map]
      rw [folded_copy model name valuation value folded.bounds arguments large]
    · rename_i absent
      rw [absent]
      simp only
      rw [terms_copy model name valuation value arguments large]
  | equal left right =>
    intro valuation value large
    simp only [formulaBound, Nat.max_le] at large
    simp only [Formula.Holds, term_copy model name valuation value left large.1,
      term_copy model name valuation value right large.2]
  | truth => intro _ _ _; exact Iff.rfl
  | falsity => intro _ _ _; exact Iff.rfl
  | neg body ih =>
    intro valuation value large
    exact not_congr (ih valuation value large)
  | pair operator left right ihLeft ihRight =>
    intro valuation value large
    simp only [formulaBound, Nat.max_le] at large
    simp only [Formula.Holds]
    rw [ihLeft valuation value large.1, ihRight valuation value large.2]
  | all other body ih =>
    intro valuation value large
    simp only [Formula.Holds]
    by_cases same : other = name
    · subst same
      simp only [update_same]
    · simp only [formulaBound, same, ↓reduceIte] at large
      apply forall_congr'
      intro element
      rw [update_comm valuation (Ne.symm same) value element,
        update_comm valuation (Ne.symm same) (model.lookup.element 0) element]
      exact ih _ value large
  | ex other body ih =>
    intro valuation value large
    simp only [Formula.Holds]
    by_cases same : other = name
    · subst same
      simp only [update_same]
    · simp only [formulaBound, same, ↓reduceIte] at large
      apply exists_congr
      intro element
      rw [update_comm valuation (Ne.symm same) value element,
        update_comm valuation (Ne.symm same) (model.lookup.element 0) element]
      exact ih _ value large

/-! Restricted quantifiers. -/

/-- The elements below `limit`, in order. -/
def below (model : CModel) (limit : Nat) : List model.lookup.Element :=
  (List.finRange (model.lookup.size + 1)).filter fun element => element.val < limit

/-- A quantifier over the elements below a limit at least 1 and at least the body's bound has the value of the full
    quantifier. -/
theorem below_all (model : CModel) (limit : Nat) (positive : 1 ≤ limit)
    (test : model.lookup.Element → Bool)
    (copies : ∀ element : model.lookup.Element,
      limit ≤ element.val → test element = test (model.lookup.element 0)) :
    (below model limit).all test = (List.finRange (model.lookup.size + 1)).all test := by
  apply Bool.eq_iff_iff.mpr
  simp only [below, List.all_eq_true, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, true_implies]
  constructor
  · intro holds element
    by_cases small : element.val < limit
    · exact holds element small
    · rw [copies element (by omega)]
      exact holds _ (by rw [element_zero]; omega)
  · intro holds element _
    exact holds element

theorem below_any (model : CModel) (limit : Nat) (positive : 1 ≤ limit)
    (test : model.lookup.Element → Bool)
    (copies : ∀ element : model.lookup.Element,
      limit ≤ element.val → test element = test (model.lookup.element 0)) :
    (below model limit).any test = (List.finRange (model.lookup.size + 1)).any test := by
  apply Bool.eq_iff_iff.mpr
  simp only [below, List.any_eq_true, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨element, _, holds⟩
    exact ⟨element, holds⟩
  · rintro ⟨element, holds⟩
    by_cases small : element.val < limit
    · exact ⟨element, small, holds⟩
    · rw [copies element (by omega)] at holds
      exact ⟨_, by rw [element_zero]; omega, holds⟩

/-- `evalSteps` of `ModelFastEval` with each quantifier over the elements below its variable's limit. -/
def evalStepsR (model : CModel) (limit : String → Nat) :
    Formula → (String → model.lookup.Element) → Nat → Option (Bool × Nat)
  | _, _, 0 => none
  | .atom name arguments, valuation, fuel + 1 =>
    some (model.lookup.predicate name (arguments.map (Source.Term.eval model.lookup.interpretation valuation)), fuel)
  | .equal left right, valuation, fuel + 1 =>
    some (decide (left.eval model.lookup.interpretation valuation = right.eval model.lookup.interpretation valuation),
      fuel)
  | .truth, _, fuel + 1 => some (true, fuel)
  | .falsity, _, fuel + 1 => some (false, fuel)
  | .neg body, valuation, fuel + 1 =>
    match evalStepsR model limit body valuation fuel with
    | none => none
    | some (value, left) => some (!value, left)
  | .pair .conj first second, valuation, fuel + 1 =>
    match evalStepsR model limit first valuation fuel with
    | none => none
    | some (false, left) => some (false, left)
    | some (true, left) => evalStepsR model limit second valuation left
  | .pair .disj first second, valuation, fuel + 1 =>
    match evalStepsR model limit first valuation fuel with
    | none => none
    | some (true, left) => some (true, left)
    | some (false, left) => evalStepsR model limit second valuation left
  | .pair .implies first second, valuation, fuel + 1 =>
    match evalStepsR model limit first valuation fuel with
    | none => none
    | some (false, left) => some (true, left)
    | some (true, left) => evalStepsR model limit second valuation left
  | .pair .reverse first second, valuation, fuel + 1 =>
    match evalStepsR model limit second valuation fuel with
    | none => none
    | some (false, left) => some (true, left)
    | some (true, left) => evalStepsR model limit first valuation left
  | .pair .nand first second, valuation, fuel + 1 =>
    match evalStepsR model limit first valuation fuel with
    | none => none
    | some (false, left) => some (true, left)
    | some (true, left) =>
      match evalStepsR model limit second valuation left with
      | none => none
      | some (value, rest) => some (!value, rest)
  | .pair .nor first second, valuation, fuel + 1 =>
    match evalStepsR model limit first valuation fuel with
    | none => none
    | some (true, left) => some (false, left)
    | some (false, left) =>
      match evalStepsR model limit second valuation left with
      | none => none
      | some (value, rest) => some (!value, rest)
  | .pair .iff first second, valuation, fuel + 1 =>
    match evalStepsR model limit first valuation fuel with
    | none => none
    | some (one, left) =>
      match evalStepsR model limit second valuation left with
      | none => none
      | some (other, rest) => some (one == other, rest)
  | .pair .xor first second, valuation, fuel + 1 =>
    match evalStepsR model limit first valuation fuel with
    | none => none
    | some (one, left) =>
      match evalStepsR model limit second valuation left with
      | none => none
      | some (other, rest) => some (one != other, rest)
  | .all name body, valuation, fuel + 1 =>
    allSteps (fun value left => evalStepsR model limit body (update valuation name value) left)
      (below model (limit name)) fuel
  | .ex name body, valuation, fuel + 1 =>
    anySteps (fun value left => evalStepsR model limit body (update valuation name value) left)
      (below model (limit name)) fuel

/-- Each quantifier's limit is at least 1 and at least the bound of its body. -/
def Covered (model : CModel) (limit : String → Nat) : Formula → Prop
  | .all name body | .ex name body =>
    1 ≤ limit name ∧ formulaBound model name body ≤ limit name ∧ Covered model limit body
  | .neg body => Covered model limit body
  | .pair _ left right => Covered model limit left ∧ Covered model limit right
  | _ => True

/-- The copy argument for one quantifier, as a statement about `evalFormula`. -/
theorem eval_copy (model : CModel) (name : String) (body : Formula) (valuation : String → model.lookup.Element)
    (limit : Nat) (bounded : formulaBound model name body ≤ limit) :
    ∀ element : model.lookup.Element, limit ≤ element.val →
      evalFormula model.lookup (update valuation name element) body =
        evalFormula model.lookup (update valuation name (model.lookup.element 0)) body := by
  intro element large
  apply Bool.eq_iff_iff.mpr
  rw [evalFormula_iff, evalFormula_iff]
  exact formula_copy model name body valuation element (Nat.le_trans bounded large)

/-- A finished restricted evaluation gives the value of `evalFormula` when every limit covers its quantifier. -/
theorem evalStepsR_value (model : CModel) (limit : String → Nat) (formula : Formula) :
    Covered model limit formula → ∀ (valuation : String → model.lookup.Element) (fuel : Nat) (result : Bool)
      (rest : Nat), evalStepsR model limit formula valuation fuel = some (result, rest) →
        result = evalFormula model.lookup valuation formula := by
  induction formula with
  | atom name arguments =>
    intro _ valuation fuel result rest done
    cases fuel with
    | zero => simp [evalStepsR] at done
    | succ fuel =>
      simp only [evalStepsR, Option.some.injEq, Prod.mk.injEq] at done
      simp [evalFormula, ← done.1]
  | equal left right =>
    intro _ valuation fuel result rest done
    cases fuel with
    | zero => simp [evalStepsR] at done
    | succ fuel =>
      simp only [evalStepsR, Option.some.injEq, Prod.mk.injEq] at done
      simp [evalFormula, ← done.1]
  | truth =>
    intro _ valuation fuel result rest done
    cases fuel with
    | zero => simp [evalStepsR] at done
    | succ fuel =>
      simp only [evalStepsR, Option.some.injEq, Prod.mk.injEq] at done
      simp [evalFormula, ← done.1]
  | falsity =>
    intro _ valuation fuel result rest done
    cases fuel with
    | zero => simp [evalStepsR] at done
    | succ fuel =>
      simp only [evalStepsR, Option.some.injEq, Prod.mk.injEq] at done
      simp [evalFormula, ← done.1]
  | neg body ih =>
    intro covered valuation fuel result rest done
    cases fuel with
    | zero => simp [evalStepsR] at done
    | succ fuel =>
      simp only [evalStepsR] at done
      cases found : evalStepsR model limit body valuation fuel with
      | none => simp [found] at done
      | some pair =>
        obtain ⟨value, left⟩ := pair
        simp only [found, Option.some.injEq, Prod.mk.injEq] at done
        simp [evalFormula, ← done.1, ih covered valuation fuel value left found]
  | pair operator first second ihFirst ihSecond =>
    intro covered valuation fuel result rest done
    have coveredFirst : Covered model limit first := covered.1
    have coveredSecond : Covered model limit second := covered.2
    cases fuel with
    | zero => simp [evalStepsR] at done
    | succ fuel =>
      cases operator with
      | conj | disj | implies | nand | nor | iff | xor =>
        simp only [evalStepsR] at done
        cases found : evalStepsR model limit first valuation fuel with
        | none => simp [found] at done
        | some pair =>
          obtain ⟨one, left⟩ := pair
          have head := ihFirst coveredFirst valuation fuel one left found
          cases one <;> simp only [found] at done <;>
            first
            | (simp only [Option.some.injEq, Prod.mk.injEq] at done; simp [evalFormula, ← head, ← done.1])
            | (have tail := ihSecond coveredSecond valuation left result rest done
               simp [evalFormula, ← head, ← tail])
            | (cases again : evalStepsR model limit second valuation left with
               | none => simp [again] at done
               | some other =>
                 obtain ⟨two, final⟩ := other
                 have tail := ihSecond coveredSecond valuation left two final again
                 simp only [again, Option.some.injEq, Prod.mk.injEq] at done
                 simp [evalFormula, ← head, ← tail, ← done.1])
      | reverse =>
        simp only [evalStepsR] at done
        cases found : evalStepsR model limit second valuation fuel with
        | none => simp [found] at done
        | some pair =>
          obtain ⟨one, left⟩ := pair
          have head := ihSecond coveredSecond valuation fuel one left found
          cases one with
          | false =>
            simp only [found, Option.some.injEq, Prod.mk.injEq] at done
            simp [evalFormula, ← head, ← done.1]
          | true =>
            simp only [found] at done
            have tail := ihFirst coveredFirst valuation left result rest done
            simp [evalFormula, ← head, ← tail]
  | all name body ih =>
    intro covered valuation fuel result rest done
    obtain ⟨positive, bounded, inner⟩ := covered
    cases fuel with
    | zero => simp [evalStepsR] at done
    | succ fuel =>
      simp only [evalStepsR] at done
      simp only [evalFormula]
      rw [← below_all model (limit name) positive _ (eval_copy model name body valuation (limit name) bounded)]
      exact allSteps_value (fun value fuel result rest found => ih inner _ fuel result rest found) _ fuel result rest
        done
  | ex name body ih =>
    intro covered valuation fuel result rest done
    obtain ⟨positive, bounded, inner⟩ := covered
    cases fuel with
    | zero => simp [evalStepsR] at done
    | succ fuel =>
      simp only [evalStepsR] at done
      simp only [evalFormula]
      rw [← below_any model (limit name) positive _ (eval_copy model name body valuation (limit name) bounded)]
      exact anySteps_value (fun value fuel result rest found => ih inner _ fuel result rest found) _ fuel result rest
        done

/-! Limits for a whole formula. -/

/-- Every quantifier's variable with the bound of its body. -/
def quantified (model : CModel) : Formula → List (String × Nat)
  | .all name body | .ex name body => (name, formulaBound model name body) :: quantified model body
  | .neg body => quantified model body
  | .pair _ left right => quantified model left ++ quantified model right
  | _ => []

/-- The largest listed bound of a variable, and at least 1. -/
def limitOf (pairs : List (String × Nat)) (name : String) : Nat :=
  pairs.foldl (fun best pair => if pair.1 = name then max best pair.2 else best) 1

theorem limitOf_ge_from : ∀ (pairs : List (String × Nat)) (start : Nat) (name : String),
    start ≤ pairs.foldl (fun best pair => if pair.1 = name then max best pair.2 else best) start
  | [], _, _ => Nat.le_refl _
  | pair :: rest, start, name => by
    simp only [List.foldl_cons]
    refine Nat.le_trans ?_ (limitOf_ge_from rest _ name)
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_refl _

theorem limitOf_mem : ∀ (pairs : List (String × Nat)) (start : Nat) (name : String) (bound : Nat),
    (name, bound) ∈ pairs →
      bound ≤ pairs.foldl (fun best pair => if pair.1 = name then max best pair.2 else best) start
  | [], _, _, _, member => by cases member
  | pair :: rest, start, name, bound, member => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp member with same | later
    · subst same
      simp only [↓reduceIte]
      exact Nat.le_trans (Nat.le_max_right _ _) (limitOf_ge_from rest _ name)
    · exact limitOf_mem rest _ name bound later

theorem covered_of (model : CModel) (limit : String → Nat) (positive : ∀ name, 1 ≤ limit name) :
    ∀ formula : Formula,
      (∀ pair ∈ quantified model formula, pair.2 ≤ limit pair.1) → Covered model limit formula := by
  intro formula
  induction formula with
  | all name body ih =>
    intro listed
    exact ⟨positive name, listed _ (List.mem_cons_self ..),
      ih fun pair member => listed pair (List.mem_cons_of_mem _ member)⟩
  | ex name body ih =>
    intro listed
    exact ⟨positive name, listed _ (List.mem_cons_self ..),
      ih fun pair member => listed pair (List.mem_cons_of_mem _ member)⟩
  | neg body ih => exact ih
  | pair operator left right ihLeft ihRight =>
    intro listed
    exact ⟨ihLeft fun pair member => listed pair (List.mem_append_left _ member),
      ihRight fun pair member => listed pair (List.mem_append_right _ member)⟩
  | atom _ _ => intro _; trivial
  | equal _ _ => intro _; trivial
  | truth => intro _; trivial
  | falsity => intro _; trivial

theorem covered_limitOf (model : CModel) (formula : Formula) :
    Covered model (limitOf (quantified model formula)) formula :=
  covered_of model _ (fun name => limitOf_ge_from _ 1 name) formula
    (fun pair member => limitOf_mem _ 1 pair.1 pair.2 member)

/-! Sentences and statement lists on a model with folded tables. -/

/-- `sentenceSteps` of `ModelFastEval` with the copies of element 0 skipped. -/
def sentenceStepsC (model : CModel) (formula : Formula) (fuel : Nat) : Decided :=
  if formulaWithin (freeVariables formula) formula then
    let closed := rewrite (closeAll (freeVariables formula) formula)
    match evalStepsR model (limitOf (quantified model closed)) closed (fun _ => model.lookup.element 0) fuel with
    | some (result, rest) => .value result rest
    | none => .work
  else .scope

theorem sentenceStepsC_iff {model : CModel} {formula : Formula} {fuel : Nat} {result : Bool} {rest : Nat}
    (decided : sentenceStepsC model formula fuel = .value result rest) :
    result = true ↔ ∀ valuation, formula.Holds model.lookup.interpretation valuation := by
  unfold sentenceStepsC at decided
  split at decided
  · rename_i covered
    have within := (formulaWithin_iff _ formula).mp covered
    simp only at decided
    split at decided
    · rename_i value left found
      simp only [Decided.value.injEq] at decided
      obtain ⟨rfl, rfl⟩ := decided
      rw [evalStepsR_value model _ _ (covered_limitOf model _) _ fuel value left found, evalFormula_iff,
        rewrite_holds model.lookup.interpretation, closeAll_holds]
      constructor
      · intro holds valuation
        classical
        let base : String → model.lookup.Element := fun _ => model.lookup.element 0
        let joined : String → model.lookup.Element := fun name =>
          if name ∈ freeVariables formula then valuation name else base name
        have passes := holds joined (by
          intro name absent
          simp only [joined, base, absent, ↓reduceIte])
        refine (holds_agree model.lookup.interpretation formula ?_ within).mp passes
        intro name member
        simp only [joined, member, ↓reduceIte]
      · intro holds other _
        exact holds other
    · cases decided
  · cases decided

theorem sentenceStepsC_scope (model : CModel) (formula : Formula) (fuel : Nat) :
    sentenceStepsC model formula fuel = .scope ↔ formulaWithin (freeVariables formula) formula = false := by
  unfold sentenceStepsC
  by_cases covered : formulaWithin (freeVariables formula) formula = true
  · simp only [covered, ↓reduceIte, Bool.true_eq_false, iff_false]
    split <;> simp
  · simp [covered]

def checkStepsC (model : CModel) : Nat → List Formula → Nat → Except StepFailure Nat
  | _, [], fuel => .ok fuel
  | index, formula :: rest, fuel =>
    match sentenceStepsC model formula fuel with
    | .value true left => checkStepsC model (index + 1) rest left
    | .value false _ => .error (.rejected (.statement index))
    | .scope => .error (.rejected (.scope index))
    | .work => .error .work

theorem checkStepsC_sound (model : CModel) :
    ∀ (formulas : List Formula) (index fuel left : Nat), checkStepsC model index formulas fuel = .ok left →
      ∀ formula ∈ formulas, ∀ valuation, formula.Holds model.lookup.interpretation valuation := by
  intro formulas
  induction formulas with
  | nil => intro _ _ _ _ formula member; cases member
  | cons first others ih =>
    intro index fuel final accepted formula member
    simp only [checkStepsC] at accepted
    split at accepted
    · rename_i rest decided
      rcases List.mem_cons.mp member with same | later
      · subst same
        exact (sentenceStepsC_iff decided).mp rfl
      · exact ih (index + 1) rest final accepted formula later
    · cases accepted
    · cases accepted
    · cases accepted

/-! Agreement with the checker of `ModelSteps` on a model of `ModelSemantics`. -/

theorem sentence_agreeC (model : FiniteModel) (formula : Formula) (fuel fuel' : Nat) :
    (∀ first left second right, Model.sentenceSteps model formula fuel = .value first left →
        sentenceStepsC (embed model) formula fuel' = .value second right → first = second) ∧
      (Model.sentenceSteps model formula fuel = .scope ↔ sentenceStepsC (embed model) formula fuel' = .scope) := by
  constructor
  · intro first left second right old new
    have one := Model.sentenceSteps_iff old
    have two := sentenceStepsC_iff new
    rw [embed_lookup, ofModel_interpretation] at two
    exact Bool.eq_iff_iff.mpr (one.trans two.symm)
  · rw [old_sentenceSteps_scope, sentenceStepsC_scope]

theorem checkStepsC_agree (model : FiniteModel) :
    ∀ (formulas : List Formula) (index fuel fuel' : Nat),
      Agree (Model.checkSteps model index formulas fuel) (checkStepsC (embed model) index formulas fuel') := by
  intro formulas
  induction formulas with
  | nil => intro index fuel fuel'; exact Or.inr (Or.inr (Or.inl ⟨fuel, fuel', rfl, rfl⟩))
  | cons formula rest ih =>
    intro index fuel fuel'
    obtain ⟨values, scopes⟩ := sentence_agreeC model formula fuel fuel'
    simp only [Model.checkSteps, checkStepsC]
    cases old : Model.sentenceSteps model formula fuel with
    | work => exact Or.inl rfl
    | scope =>
      have new := scopes.mp old
      simp only [new]
      exact Or.inr (Or.inr (Or.inr ⟨.scope index, rfl, rfl⟩))
    | value first left =>
      cases new : sentenceStepsC (embed model) formula fuel' with
      | work => exact Or.inr (Or.inl rfl)
      | scope => exact absurd (scopes.mpr new) (by simp [old])
      | value second right =>
        have same := values first left second right old new
        subst same
        cases first with
        | true => exact ih (index + 1) left right
        | false => exact Or.inr (Or.inr (Or.inr ⟨.statement index, rfl, rfl⟩))

end Fang.TptpCandidate.FullFof.Model.Fast
