/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Deciding a statement from the true entries of its tables. The check of `ModelCopy` evaluates a statement under every
   assignment of its variables that the copies of element 0 do not rule out, so a clause with eleven variables over 35
   elements is out of reach even when its relations hold on a few dozen tuples. Here the universal closure is stripped
   of its leading binders, and the atoms whose falsity makes the body true (`sides`) are used as guards: for each guard
   in turn, the true entries of its table (`entriesOf`: a sparse table with default 0, plain or folded) are matched
   against its argument terms, binding the variables they determine and inverting plain sparse function tables; the
   body is then evaluated by the evaluator of `ModelFastEval` over the variables still unbound. An assignment that
   makes a guard false satisfies the body, and one that makes every guard true meets a matching entry at each guard, so
   the join decides the statement (`sentenceStepsJ_iff`, the statement of `sentenceStepsC_iff`).

   Every piece of work is charged to the check's budget before it is done, in proportion to it: the entries of each
   predicate are decoded once per statement after `decodeCost` (one step per counted entry and argument) is charged; a
   visit costs `visitCost` (the guard's term symbols and the function tables its inversions may scan); a leaf costs
   `leafCost` (its quantified names) besides the evaluator's own steps; the body is shared, never copied or rewritten
   per leaf. `sentenceStepsJ` first runs the evaluation of `ModelCopy` with at most the join's estimated steps and
   joins with the rest only if that runs out. The order affects the work, never the value. This module imports no
   extracted code. -/
import ModelWitness

namespace Fang.TptpCandidate.FullFof.Model.Fast

open Fang.TptpCandidate.FullFof.Model
open NamedQuantified (update)

/-! Guards. -/

structure Guard where
  name : String
  arguments : List Source.Term

def Guard.atom (guard : Guard) : Formula := .atom guard.name guard.arguments

/-- Atoms whose falsity makes the formula true (first), and atoms whose falsity makes it false (second). -/
def sides : Formula → List Guard × List Guard
  | .atom name arguments => ([], [⟨name, arguments⟩])
  | .neg body => ((sides body).2, (sides body).1)
  | .pair .disj left right => ((sides left).1 ++ (sides right).1, [])
  | .pair .implies left right => ((sides left).2 ++ (sides right).1, [])
  | .pair .reverse left right => ((sides left).1 ++ (sides right).2, [])
  | .pair .nand left right => ((sides left).2 ++ (sides right).2, [])
  | .pair .conj left right => ([], (sides left).2 ++ (sides right).2)
  | .pair .nor left right => ([], (sides left).1 ++ (sides right).1)
  | _ => ([], [])

theorem sides_spec {D : Type} (interpretation : Source.Interpretation D) (valuation : String → D) :
    ∀ formula : Formula,
      (∀ guard ∈ (sides formula).1, ¬ guard.atom.Holds interpretation valuation →
        formula.Holds interpretation valuation) ∧
      (∀ guard ∈ (sides formula).2, ¬ guard.atom.Holds interpretation valuation →
        ¬ formula.Holds interpretation valuation) := by
  intro formula
  induction formula with
  | atom name arguments =>
    refine ⟨fun guard member _ => by simp [sides] at member, fun guard member false => ?_⟩
    simp only [sides, List.mem_singleton] at member
    subst member
    exact false
  | neg body ih =>
    refine ⟨fun guard member false => ?_, fun guard member false => ?_⟩
    · simp only [sides] at member
      exact ih.2 guard member false
    · simp only [sides] at member
      simp only [Formula.Holds, Classical.not_not]
      exact ih.1 guard member false
  | pair operator left right ihl ihr =>
    cases operator with
    | conj =>
      refine ⟨fun guard member _ => by simp [sides] at member, fun guard member false holds => ?_⟩
      simp only [sides, List.mem_append] at member
      simp only [Formula.Holds, Binary.meaning] at holds
      rcases member with member | member
      · exact ihl.2 guard member false holds.1
      · exact ihr.2 guard member false holds.2
    | disj =>
      refine ⟨fun guard member false => ?_, fun guard member _ => by simp [sides] at member⟩
      simp only [sides, List.mem_append] at member
      simp only [Formula.Holds, Binary.meaning]
      rcases member with member | member
      · exact Or.inl (ihl.1 guard member false)
      · exact Or.inr (ihr.1 guard member false)
    | implies =>
      refine ⟨fun guard member false => ?_, fun guard member _ => by simp [sides] at member⟩
      simp only [sides, List.mem_append] at member
      simp only [Formula.Holds, Binary.meaning]
      rcases member with member | member
      · exact fun holds => absurd holds (ihl.2 guard member false)
      · exact fun _ => ihr.1 guard member false
    | reverse =>
      refine ⟨fun guard member false => ?_, fun guard member _ => by simp [sides] at member⟩
      simp only [sides, List.mem_append] at member
      simp only [Formula.Holds, Binary.meaning]
      rcases member with member | member
      · exact fun _ => ihl.1 guard member false
      · exact fun holds => absurd holds (ihr.2 guard member false)
    | nand =>
      refine ⟨fun guard member false => ?_, fun guard member _ => by simp [sides] at member⟩
      simp only [sides, List.mem_append] at member
      simp only [Formula.Holds, Binary.meaning]
      rcases member with member | member
      · exact fun holds => ihl.2 guard member false holds.1
      · exact fun holds => ihr.2 guard member false holds.2
    | nor =>
      refine ⟨fun guard member _ => by simp [sides] at member, fun guard member false holds => ?_⟩
      simp only [sides, List.mem_append] at member
      simp only [Formula.Holds, Binary.meaning] at holds
      rcases member with member | member
      · exact holds (Or.inl (ihl.1 guard member false))
      · exact holds (Or.inr (ihr.1 guard member false))
    | iff => exact ⟨fun guard member _ => by simp [sides] at member, fun guard member _ => by simp [sides] at member⟩
    | xor => exact ⟨fun guard member _ => by simp [sides] at member, fun guard member _ => by simp [sides] at member⟩
  | equal => exact ⟨fun guard member _ => by simp [sides] at member, fun guard member _ => by simp [sides] at member⟩
  | truth => exact ⟨fun guard member _ => by simp [sides] at member, fun guard member _ => by simp [sides] at member⟩
  | falsity => exact ⟨fun guard member _ => by simp [sides] at member, fun guard member _ => by simp [sides] at member⟩
  | all => exact ⟨fun guard member _ => by simp [sides] at member, fun guard member _ => by simp [sides] at member⟩
  | ex => exact ⟨fun guard member _ => by simp [sides] at member, fun guard member _ => by simp [sides] at member⟩

/-! The leading universal binders. -/

def strip : Formula → List String × Formula
  | .all name body => (name :: (strip body).1, (strip body).2)
  | formula => ([], formula)

theorem strip_closeAll (formula : Formula) : closeAll (strip formula).1 (strip formula).2 = formula := by
  induction formula with
  | all name body ih => simp only [strip, closeAll, ih]
  | atom => rfl
  | equal => rfl
  | truth => rfl
  | falsity => rfl
  | neg => rfl
  | pair => rfl
  | ex => rfl

/-- The universal closure over the free variables holds at one valuation exactly when the formula holds at every
    valuation, as in `sentenceStepsC_iff`. -/
theorem closed_iff {D : Type} (interpretation : Source.Interpretation D) (formula : Formula)
    (within : formula.Within (freeVariables formula)) (base : String → D) :
    (closeAll (freeVariables formula) formula).Holds interpretation base ↔
      ∀ valuation, formula.Holds interpretation valuation := by
  rw [closeAll_holds]
  constructor
  · intro holds valuation
    classical
    let joined : String → D := fun name => if name ∈ freeVariables formula then valuation name else base name
    have passes := holds joined (by
      intro name absent
      simp only [joined, absent, ↓reduceIte])
    refine (holds_agree interpretation formula ?_ within).mp passes
    intro name member
    simp only [joined, member, ↓reduceIte]
  · intro holds other _
    exact holds other

/-! Entries: the argument tuples a sparse table with default 0 holds on. -/

/-- One position per argument: `some a` for exactly `a`, `none` for any value. -/
abbrev Pattern := List (Option Nat)

def Fits : Pattern → List Nat → Prop
  | [], [] => True
  | position :: pattern, value :: values => (position = none ∨ position = some value) ∧ Fits pattern values
  | _, _ => False

theorem fits_some : ∀ values : List Nat, Fits (values.map some) values
  | [] => trivial
  | _ :: values => ⟨Or.inr rfl, fits_some values⟩

def plainEntries (base arity : Nat) (exceptions : Std.HashMap Nat Nat) : List Pattern :=
  exceptions.toList.filterMap fun pair => if pair.2 = 0 then none else some ((digits base arity pair.1).map some)

/-- A sparse map with default 0 that reads nonzero at a key holds that key in its list. -/
theorem nonzero_listed (exceptions : Std.HashMap Nat Nat) (key : Nat) (reads : exceptions.getD key 0 ≠ 0) :
    ∃ value, value ≠ 0 ∧ (key, value) ∈ exceptions.toList := by
  rw [Std.HashMap.getD_eq_getD_getElem?] at reads
  cases found : exceptions[key]? with
  | none => rw [found] at reads; exact absurd rfl reads
  | some value =>
    rw [found] at reads
    exact ⟨value, reads, Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found⟩

theorem plainEntries_complete (base : Nat) (exceptions : Std.HashMap Nat Nat) (values : List Nat)
    (small : ∀ value ∈ values, value < base) (reads : exceptions.getD (cellIndex base values) 0 ≠ 0) :
    ∃ pattern ∈ plainEntries base values.length exceptions, Fits pattern values := by
  obtain ⟨value, nonzero, listed⟩ := nonzero_listed exceptions _ reads
  refine ⟨values.map some, ?_, fits_some values⟩
  simp only [plainEntries, List.mem_filterMap]
  exact ⟨_, listed, by simp only [nonzero, ↓reduceIte, digits_cellIndex base values small]⟩

/-- Mixed-radix digits, least significant first, over bounds listed least significant first. -/
def digitsLow : List Nat → Nat → List Nat
  | [], _ => []
  | bound :: bounds, index => index % bound :: digitsLow bounds (index / bound)

/-- Mixed-radix digits over the bounds, first most significant: the inverse of `mixedIndex` below the bounds. One
    division per position. -/
def mixedDigits (bounds : List Nat) (index : Nat) : List Nat := (digitsLow bounds.reverse index).reverse

/-- Each value below its bound, and as many values as bounds. -/
def Below : List Nat → List Nat → Prop
  | [], [] => True
  | bound :: bounds, value :: values => value < bound ∧ Below bounds values
  | _, _ => False

theorem below_length : ∀ (bounds values : List Nat), Below bounds values → bounds.length = values.length
  | [], [], _ => rfl
  | _ :: bounds, _ :: values, within => by
    simp only [List.length_cons, below_length bounds values within.2]
  | [], _ :: _, within => absurd within id
  | _ :: _, [], within => absurd within id

theorem below_nil : ∀ values : List Nat, Below [] values → values = []
  | [], _ => rfl
  | _ :: _, within => absurd within id

theorem below_snoc : ∀ (bounds values : List Nat) (bound value : Nat),
    Below (bounds ++ [bound]) (values ++ [value]) → Below bounds values ∧ value < bound
  | [], [], _, _, within => ⟨trivial, within.1⟩
  | [], _ :: rest, _, _, within => by
    have empty := below_nil _ within.2
    simp at empty
  | _ :: bounds, [], _, _, within => by
    have tail := within.2
    cases bounds <;> exact absurd tail id
  | _ :: bounds, _ :: values, bound, value, within => by
    obtain ⟨rest, last⟩ := below_snoc bounds values bound value within.2
    exact ⟨⟨within.1, rest⟩, last⟩

theorem mixedIndex_snoc (bounds values : List Nat) (bound value : Nat) (same : bounds.length = values.length) :
    mixedIndex (bounds ++ [bound]) (values ++ [value]) = mixedIndex bounds values * bound + value := by
  unfold mixedIndex
  rw [List.zip_append same]
  simp [List.foldl_append]

theorem mixedDigits_mixedIndex (bounds : List Nat) :
    ∀ values : List Nat, Below bounds values → mixedDigits bounds (mixedIndex bounds values) = values := by
  rw [← List.reverse_reverse bounds]
  generalize bounds.reverse = reversed
  induction reversed with
  | nil =>
    intro values within
    rw [List.reverse_nil] at within ⊢
    rw [below_nil values within]
    rfl
  | cons bound rest ih =>
    intro values within
    rw [List.reverse_cons] at within ⊢
    have length := below_length _ _ within
    rcases List.eq_nil_or_concat values with empty | ⟨front, last, rfl⟩
    · subst empty
      simp at length
    · rw [List.concat_eq_append] at within ⊢
      obtain ⟨inner, small⟩ := below_snoc _ front bound last within
      rw [mixedIndex_snoc _ front bound last (below_length _ _ inner)]
      have positive : 0 < bound := Nat.lt_of_le_of_lt (Nat.zero_le _) small
      have remainder : (mixedIndex rest.reverse front * bound + last) % bound = last := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small]
      have quotient : (mixedIndex rest.reverse front * bound + last) / bound = mixedIndex rest.reverse front := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt small, Nat.zero_add]
      have previous := ih front inner
      simp only [mixedDigits, List.reverse_reverse] at previous
      simp only [mixedDigits, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.reverse_reverse, List.singleton_append, digitsLow, remainder, quotient, previous]

theorem clamp_below : ∀ (bounds values : List Nat), bounds.length = values.length → (∀ bound ∈ bounds, 1 ≤ bound) →
    Below bounds (clamp bounds values)
  | [], [], _, _ => trivial
  | bound :: bounds, value :: values, same, positive => by
    simp only [clamp, List.zipWith_cons_cons]
    refine ⟨?_, ?_⟩
    · have one := positive bound (List.mem_cons_self ..)
      split <;> omega
    · exact clamp_below bounds values (by simpa using same)
        (fun other member => positive other (List.mem_cons_of_mem _ member))
  | [], _ :: _, same, _ => by simp at same
  | _ :: _, [], same, _ => by simp at same

/-- The pattern of a folded cell: a 0 at a position whose bound is below the domain stands for 0 and every copy. -/
def foldPattern (base : Nat) : List Nat → List Nat → Pattern
  | bound :: bounds, value :: values =>
    (if value = 0 ∧ bound < base then none else some value) :: foldPattern base bounds values
  | _, _ => []

theorem foldPattern_fits (base : Nat) : ∀ (bounds values : List Nat), bounds.length = values.length →
    (∀ value ∈ values, value < base) → Fits (foldPattern base bounds (clamp bounds values)) values
  | [], [], _, _ => trivial
  | bound :: bounds, value :: values, same, small => by
    simp only [clamp, List.zipWith_cons_cons, foldPattern]
    refine ⟨?_, ?_⟩
    · have lt := small value (List.mem_cons_self ..)
      by_cases inside : value < bound
      · simp only [inside, ↓reduceIte]
        split
        · exact Or.inl rfl
        · exact Or.inr rfl
      · have wide : bound < base := by omega
        simp [inside, wide]
    · exact foldPattern_fits base bounds values (by simpa using same)
        (fun other member => small other (List.mem_cons_of_mem _ member))
  | [], _ :: _, same, _ => by simp at same
  | _ :: _, [], same, _ => by simp at same

def foldedEntries (base arity : Nat) (folded : Folded) : Option (List Pattern) :=
  match folded.inner with
  | .sparse 0 exceptions =>
    if folded.bounds.length = arity ∧ folded.bounds.all (fun bound => 1 ≤ bound) then
      some (exceptions.toList.filterMap fun pair =>
        if pair.2 = 0 then none else some (foldPattern base folded.bounds (mixedDigits folded.bounds pair.1)))
    else none
  | _ => none

theorem foldedEntries_complete (base : Nat) (folded : Folded) (values : List Nat) {entries : List Pattern}
    (found : foldedEntries base values.length folded = some entries) (small : ∀ value ∈ values, value < base)
    (reads : folded.read values ≠ 0) : ∃ pattern ∈ entries, Fits pattern values := by
  unfold foldedEntries at found
  split at found
  · rename_i exceptions inner
    split at found
    · rename_i shape
      cases found
      have positive : ∀ bound ∈ folded.bounds, 1 ≤ bound := by
        have all := shape.2
        simp only [List.all_eq_true, decide_eq_true_eq] at all
        exact all
      have within := clamp_below folded.bounds values shape.1 positive
      simp only [Folded.read, inner, Table.read] at reads
      obtain ⟨value, nonzero, listed⟩ := nonzero_listed exceptions _ reads
      refine ⟨foldPattern base folded.bounds (clamp folded.bounds values), ?_,
        foldPattern_fits base folded.bounds values shape.1 small⟩
      simp only [List.mem_filterMap]
      exact ⟨_, listed, by simp only [nonzero, ↓reduceIte, mixedDigits_mixedIndex _ _ within]⟩
    · cases found
  · cases found

/-- The entries of a predicate symbol: `none` when its table is not a sparse table with default 0 (or its folded
    bounds do not fit its arity); no entry when it has no table. -/
def entriesOf (model : CModel) (key : String × Nat) : Option (List Pattern) :=
  match foldedAt model.predicates key with
  | some folded => foldedEntries (model.base.size + 1) key.2 folded
  | none =>
    match model.base.predicates[key]? with
    | none => some []
    | some (.sparse 0 exceptions) => some (plainEntries (model.base.size + 1) key.2 exceptions)
    | some _ => none

theorem entriesOf_complete (model : CModel) (name : String) (arguments : List model.lookup.Element)
    {entries : List Pattern} (found : entriesOf model (name, arguments.length) = some entries)
    (reads : model.predicate name arguments = true) :
    ∃ pattern ∈ entries, Fits pattern (arguments.map Fin.val) := by
  have small : ∀ value ∈ arguments.map Fin.val, value < model.base.size + 1 := by
    intro value member
    obtain ⟨element, _, rfl⟩ := List.mem_map.mp member
    exact element.isLt
  have length : (arguments.map Fin.val).length = arguments.length := List.length_map ..
  unfold entriesOf at found
  unfold CModel.predicate at reads
  cases hit : foldedAt model.predicates (name, arguments.length) with
  | some folded =>
    rw [hit] at found reads
    simp only [bne_iff_ne, ne_eq] at reads
    rw [← length] at found
    exact foldedEntries_complete _ folded _ found small reads
  | none =>
    rw [hit] at found reads
    unfold FiniteModel.predicate at reads
    cases table : model.base.predicates[(name, arguments.length)]? with
    | none => rw [table] at reads; cases reads
    | some table' =>
      rw [table] at found reads
      cases table' with
      | dense cells => cases found
      | sparse fallback exceptions =>
        cases fallback with
        | succ _ => cases found
        | zero =>
          simp only [Option.some.injEq] at found
          subst found
          simp only [Table.read, bne_iff_ne, ne_eq] at reads
          rw [← length]
          exact plainEntries_complete _ exceptions _ small reads

/-! Matching argument terms against an entry. -/

/-- A name is known when it is bound or is not one of the quantified names. -/
def known (names bound : List String) (name : String) : Bool := bound.contains name || !names.contains name

def termKnown (names bound : List String) (term : Source.Term) : Bool := (termNames term).all (known names bound)

theorem contains_false {list : List String} {name : String} (absent : name ∉ list) : list.contains name = false :=
  Bool.eq_false_iff.mpr fun found => absent (List.contains_iff_mem.mp found)

theorem known_iff (names bound : List String) (name : String) :
    known names bound name = true ↔ name ∈ bound ∨ name ∉ names := by
  unfold known
  constructor
  · intro isKnown
    simp only [Bool.or_eq_true] at isKnown
    rcases isKnown with inBound | outside
    · exact Or.inl (List.contains_iff_mem.mp inBound)
    · right
      intro member
      rw [List.contains_iff_mem.mpr member] at outside
      simp at outside
  · intro either
    rcases either with inBound | outside
    · rw [List.contains_iff_mem.mpr inBound]
      rfl
    · rw [contains_false outside]
      simp

mutual
theorem term_agree {D : Type} (interpretation : Source.Interpretation D) {P : String → Prop} {left right : String → D}
    (same : ∀ name, P name → left name = right name) :
    ∀ term : Source.Term, (∀ name ∈ termNames term, P name) →
      term.eval interpretation left = term.eval interpretation right
  | .var name, within => by
    simp only [termNames, List.mem_singleton, forall_eq] at within
    simp only [Source.Term.eval]
    exact same name within
  | .app symbol arguments, within => by
    simp only [termNames] at within
    simp only [Source.Term.eval]
    rw [terms_agree interpretation same arguments within]
theorem terms_agree {D : Type} (interpretation : Source.Interpretation D) {P : String → Prop} {left right : String → D}
    (same : ∀ name, P name → left name = right name) :
    ∀ terms : List Source.Term, (∀ name ∈ termsNames terms, P name) →
      terms.map (Source.Term.eval interpretation left) = terms.map (Source.Term.eval interpretation right)
  | [], _ => rfl
  | term :: rest, within => by
    simp only [termsNames, List.mem_append] at within
    simp only [List.map_cons]
    rw [term_agree interpretation same term (fun name member => within name (Or.inl member)),
      terms_agree interpretation same rest (fun name member => within name (Or.inr member))]
end

/-- Bound names and a valuation that fixes them. -/
abbrev State (model : CModel) := List String × (String → model.lookup.Element)

/-- What the plain sparse table of a function says about the arguments that give a value other than its default: the
    one tuple that does, or that none does; `unknown` for any other table or value. -/
inductive Inverse where
  | unique : List Nat → Inverse
  | absent
  | unknown

def inverse (model : CModel) (name : String) (arity value : Nat) : Inverse :=
  match foldedAt model.functions (name, arity) with
  | some _ => .unknown
  | none =>
    match model.base.functions[(name, arity)]? with
    | some (.sparse fallback exceptions) =>
      if fallback % (model.base.size + 1) = value then .unknown
      else
        match exceptions.toList.filter (fun pair => pair.2 % (model.base.size + 1) == value) with
        | [] => .absent
        | [pair] => .unique (digits (model.base.size + 1) arity pair.1)
        | _ => .unknown
    | _ => .unknown

/-- Arguments that give a value are never declared absent, and are the unique tuple when there is one. -/
theorem inverse_spec (model : CModel) (name : String) (arguments : List model.lookup.Element) (value : Nat)
    (gives : (model.function name arguments).val = value) :
    inverse model name arguments.length value ≠ .absent ∧
      ∀ tuple, inverse model name arguments.length value = .unique tuple → tuple = arguments.map Fin.val := by
  unfold inverse
  unfold CModel.function at gives
  cases hit : foldedAt model.functions (name, arguments.length) with
  | some folded => simp
  | none =>
    rw [hit] at gives
    unfold FiniteModel.function at gives
    cases table : model.base.functions[(name, arguments.length)]? with
    | none => simp
    | some table' =>
      rw [table] at gives
      cases table' with
      | dense cells => simp
      | sparse fallback exceptions =>
        simp only [FiniteModel.element, Table.read] at gives
        simp only
        by_cases same : fallback % (model.base.size + 1) = value
        · simp [same]
        · simp only [same, ↓reduceIte]
          have small : ∀ item ∈ arguments.map Fin.val, item < model.base.size + 1 := by
            intro item member
            obtain ⟨element, _, rfl⟩ := List.mem_map.mp member
            exact element.isLt
          rw [Std.HashMap.getD_eq_getD_getElem?] at gives
          cases found : exceptions[cellIndex (model.base.size + 1) (arguments.map Fin.val)]? with
          | none =>
            rw [found] at gives
            exact absurd gives same
          | some result =>
            rw [found] at gives
            have listed : (cellIndex (model.base.size + 1) (arguments.map Fin.val), result) ∈
                exceptions.toList.filter (fun pair => pair.2 % (model.base.size + 1) == value) := by
              rw [List.mem_filter]
              exact ⟨Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found, by simpa using gives⟩
            split
            · rename_i empty
              rw [empty] at listed
              cases listed
            · rename_i pair single
              rw [single, List.mem_singleton] at listed
              subst listed
              refine ⟨by simp, fun tuple unique => ?_⟩
              simp only [Inverse.unique.injEq] at unique
              rw [← unique]
              have := digits_cellIndex (model.base.size + 1) (arguments.map Fin.val) small
              rwa [List.length_map] at this
            · simp

mutual
/-- Match a term against a value: compare a term whose names are known, bind an unbound variable, and match the
    arguments of a function application against the unique tuple its table gives that value. -/
def matchTerm (model : CModel) (names : List String) (state : State model) (term : Source.Term) (value : Nat) :
    Option (State model) :=
  if termKnown names state.1 term then
    if (term.eval model.lookup.interpretation state.2).val = value then some state else none
  else
    match term with
    | .var name =>
      if small : value < model.lookup.size + 1 then some (name :: state.1, update state.2 name ⟨value, small⟩)
      else none
    | .app symbol arguments =>
      match inverse model symbol arguments.length value with
      | .unique tuple => matchTerms model names state arguments tuple
      | .absent => none
      | .unknown => some state
def matchTerms (model : CModel) (names : List String) (state : State model) :
    List Source.Term → List Nat → Option (State model)
  | [], [] => some state
  | term :: terms, value :: values =>
    match matchTerm model names state term value with
    | some next => matchTerms model names next terms values
    | none => none
  | _, _ => none
end

def matchArgument (model : CModel) (names : List String) (state : State model) (term : Source.Term) :
    Option Nat → Option (State model)
  | none => some state
  | some value => matchTerm model names state term value

def matchArguments (model : CModel) (names : List String) :
    List Source.Term → Pattern → State model → Option (State model)
  | [], [], state => some state
  | term :: terms, position :: pattern, state =>
    match matchArgument model names state term position with
    | some next => matchArguments model names terms pattern next
    | none => none
  | _, _, _ => none

/-- The state's valuation agrees with `other` on every known name. -/
def Agrees {model : CModel} (names : List String) (state : State model) (other : String → model.lookup.Element) :
    Prop :=
  ∀ name, known names state.1 name = true → state.2 name = other name

/-- `next` keeps every known name of `state` known, with its value. -/
def Extends {model : CModel} (names : List String) (state next : State model) : Prop :=
  ∀ name, known names state.1 name = true → known names next.1 name = true ∧ next.2 name = state.2 name

theorem Extends.refl {model : CModel} (names : List String) (state : State model) : Extends names state state :=
  fun _ isKnown => ⟨isKnown, rfl⟩

theorem Extends.trans {model : CModel} {names : List String} {first second third : State model}
    (one : Extends names first second) (two : Extends names second third) : Extends names first third := by
  intro name isKnown
  obtain ⟨known₂, value₂⟩ := one name isKnown
  obtain ⟨known₃, value₃⟩ := two name known₂
  exact ⟨known₃, value₃.trans value₂⟩

/-- Binding a name that is not known keeps every known name and its value. -/
theorem bind_extends {model : CModel} (names : List String) (state : State model) (bindName : String)
    (unknown : known names state.1 bindName = false) (element : model.lookup.Element) :
    Extends names state (bindName :: state.1, update state.2 bindName element) := by
  intro other isKnown
  have different : other ≠ bindName := by
    intro same
    subst same
    rw [isKnown] at unknown
    cases unknown
  refine ⟨?_, ?_⟩
  · rw [known_iff] at isKnown ⊢
    rcases isKnown with inBound | absent
    · exact Or.inl (List.mem_cons_of_mem _ inBound)
    · exact Or.inr absent
  · simp [update, different]

mutual
theorem matchTerm_extends (model : CModel) (names : List String) :
    ∀ (state : State model) (term : Source.Term) (value : Nat) {next : State model},
      matchTerm model names state term value = some next → Extends names state next
  | state, .var bindName, value, next, matched => by
    simp only [matchTerm] at matched
    split at matched
    · split at matched
      · simp only [Option.some.injEq] at matched
        subst matched
        exact Extends.refl names state
      · cases matched
    · rename_i unknown
      split at matched
      · simp only [Option.some.injEq] at matched
        subst matched
        refine bind_extends names state bindName ?_ _
        simpa [termKnown, termNames] using unknown
      · cases matched
  | state, .app symbol arguments, value, next, matched => by
    simp only [matchTerm] at matched
    split at matched
    · split at matched
      · simp only [Option.some.injEq] at matched
        subst matched
        exact Extends.refl names state
      · cases matched
    · split at matched
      · exact matchTerms_extends model names state arguments _ matched
      · cases matched
      · simp only [Option.some.injEq] at matched
        subst matched
        exact Extends.refl names state
theorem matchTerms_extends (model : CModel) (names : List String) :
    ∀ (state : State model) (terms : List Source.Term) (values : List Nat) {next : State model},
      matchTerms model names state terms values = some next → Extends names state next
  | state, [], [], next, matched => by
    simp only [matchTerms, Option.some.injEq] at matched
    subst matched
    exact Extends.refl names state
  | state, term :: terms, value :: values, next, matched => by
    simp only [matchTerms] at matched
    split at matched
    · rename_i middle first
      exact (matchTerm_extends model names state term value first).trans
        (matchTerms_extends model names middle terms values matched)
    · cases matched
  | state, [], _ :: _, next, matched => by simp [matchTerms] at matched
  | state, _ :: _, [], next, matched => by simp [matchTerms] at matched
end

theorem matchArgument_extends (model : CModel) (names : List String) (state : State model) (term : Source.Term)
    (position : Option Nat) {next : State model} (matched : matchArgument model names state term position = some next) :
    Extends names state next := by
  cases position with
  | none =>
    simp only [matchArgument, Option.some.injEq] at matched
    subst matched
    exact Extends.refl names state
  | some value => exact matchTerm_extends model names state term value matched

theorem matchArguments_extends (model : CModel) (names : List String) :
    ∀ (terms : List Source.Term) (pattern : Pattern) (state : State model) {next : State model},
      matchArguments model names terms pattern state = some next → Extends names state next
  | [], [], state, next, matched => by
    simp only [matchArguments, Option.some.injEq] at matched
    subst matched
    exact Extends.refl names state
  | term :: terms, position :: pattern, state, next, matched => by
    simp only [matchArguments] at matched
    split at matched
    · rename_i middle first
      exact (matchArgument_extends model names state term position first).trans
        (matchArguments_extends model names terms pattern middle matched)
    · cases matched
  | [], _ :: _, _, _, matched => by simp [matchArguments] at matched
  | _ :: _, [], _, _, matched => by simp [matchArguments] at matched

theorem known_eval (model : CModel) (names : List String) {state : State model} {other : String → model.lookup.Element}
    (agrees : Agrees names state other) {term : Source.Term} (isKnown : termKnown names state.1 term = true) :
    term.eval model.lookup.interpretation state.2 = term.eval model.lookup.interpretation other := by
  apply term_agree model.lookup.interpretation (P := fun name => known names state.1 name = true) agrees
  intro name member
  simp only [termKnown, List.all_eq_true] at isKnown
  exact isKnown name member

mutual
theorem matchTerm_complete (model : CModel) (names : List String) {other : String → model.lookup.Element} :
    ∀ (state : State model) (term : Source.Term), Agrees names state other →
      ∃ next, matchTerm model names state term (term.eval model.lookup.interpretation other).val = some next ∧
        Agrees names next other
  | state, .var bindName, agrees => by
    simp only [matchTerm]
    split
    · rename_i isKnown
      rw [known_eval model names agrees isKnown]
      exact ⟨state, by simp, agrees⟩
    · have small : (Source.Term.eval model.lookup.interpretation other (.var bindName)).val < model.base.size + 1 :=
        Fin.isLt _
      refine ⟨(bindName :: state.1, update state.2 bindName ⟨_, small⟩), by simp only [small, ↓reduceDIte], ?_⟩
      intro name isKnown
      by_cases same : name = bindName
      · subst same
        simp [update, Source.Term.eval]
      · simp only [update, same, ↓reduceIte]
        apply agrees name
        rw [known_iff] at isKnown ⊢
        rcases isKnown with inBound | absent
        · exact Or.inl ((List.mem_cons.mp inBound).resolve_left same)
        · exact Or.inr absent
  | state, .app symbol arguments, agrees => by
    simp only [matchTerm]
    split
    · rename_i isKnown
      rw [known_eval model names agrees isKnown]
      exact ⟨state, by simp, agrees⟩
    · have gives : (model.function symbol (arguments.map (Source.Term.eval model.lookup.interpretation other))).val =
          (Source.Term.eval model.lookup.interpretation other (.app symbol arguments)).val := by
        simp only [Source.Term.eval]
        rfl
      obtain ⟨present, unique⟩ := inverse_spec model symbol _ _ gives
      rw [List.length_map] at present unique
      split
      · rename_i tuple found
        rw [unique tuple found]
        exact matchTerms_complete model names state arguments agrees
      · rename_i found
        exact absurd found present
      · exact ⟨state, rfl, agrees⟩
theorem matchTerms_complete (model : CModel) (names : List String) {other : String → model.lookup.Element} :
    ∀ (state : State model) (terms : List Source.Term), Agrees names state other →
      ∃ next, matchTerms model names state terms
          ((terms.map (Source.Term.eval model.lookup.interpretation other)).map Fin.val) = some next ∧
        Agrees names next other
  | state, [], agrees => ⟨state, by simp [matchTerms], agrees⟩
  | state, term :: terms, agrees => by
    obtain ⟨middle, first, agreesMiddle⟩ := matchTerm_complete model names state term agrees
    obtain ⟨next, rest, agreesNext⟩ := matchTerms_complete model names middle terms agreesMiddle
    exact ⟨next, by simp only [List.map_cons, matchTerms, first, rest], agreesNext⟩
end

theorem matchArgument_complete (model : CModel) (names : List String) {state : State model}
    {other : String → model.lookup.Element} (agrees : Agrees names state other) (term : Source.Term)
    (position : Option Nat)
    (fits : position = none ∨ position = some (term.eval model.lookup.interpretation other).val) :
    ∃ next, matchArgument model names state term position = some next ∧ Agrees names next other := by
  rcases fits with none | value
  · subst none
    exact ⟨state, rfl, agrees⟩
  · subst value
    exact matchTerm_complete model names state term agrees

theorem matchArguments_complete (model : CModel) (names : List String) :
    ∀ (terms : List Source.Term) (pattern : Pattern) (state : State model) (other : String → model.lookup.Element),
      Agrees names state other →
      Fits pattern ((terms.map (Source.Term.eval model.lookup.interpretation other)).map Fin.val) →
      ∃ next, matchArguments model names terms pattern state = some next ∧ Agrees names next other
  | [], [], state, _, agrees, _ => ⟨state, rfl, agrees⟩
  | term :: terms, position :: pattern, state, other, agrees, fits => by
    simp only [List.map_cons, Fits] at fits
    obtain ⟨middle, first, agreesMiddle⟩ := matchArgument_complete model names agrees term position fits.1
    obtain ⟨next, rest, agreesNext⟩ :=
      matchArguments_complete model names terms pattern middle other agreesMiddle fits.2
    exact ⟨next, by simp only [matchArguments, first, rest], agreesNext⟩
  | [], _ :: _, _, _, _, fits => by simp [Fits] at fits
  | _ :: _, [], _, _, _, fits => by simp [Fits] at fits

/-- Entries the inversions of a guard's argument terms may scan: the plain sparse tables of the functions applied. -/
def tableSize (model : CModel) (name : String) (arity : Nat) : Nat :=
  match model.base.functions[(name, arity)]? with
  | some (.sparse _ exceptions) => exceptions.size
  | _ => 0

mutual
def termCost (model : CModel) : Source.Term → Nat
  | .var _ => 0
  | .app symbol arguments => tableSize model symbol arguments.length + termsCost model arguments
def termsCost (model : CModel) : List Source.Term → Nat
  | [] => 0
  | term :: rest => termCost model term + termsCost model rest
end
/-- Steps to visit one entry of a guard: one, one per table entry its inversions may scan, and one per symbol of its
    argument terms, which the matching reads. -/
def visitCost (model : CModel) (guard : Guard) : Nat :=
  1 + termsCost model guard.arguments + termsSize guard.arguments

/-! The join. -/

/-- The body closed over the quantified names that are still unbound. The body is not copied or rewritten, so a
    leaf costs the unbound names, charged by `leafCost`, besides the evaluation. -/
def leafFormula (names bound : List String) (body : Formula) : Formula :=
  closeAll (names.filter fun name => !bound.contains name) body

/-- Steps charged at a leaf before its closure is built: one per quantified name, and one more. -/
def leafCost (names : List String) : Nat := 1 + names.length

/-- For each guard in turn, each entry, matched from the state at `visitCost` steps; at the end the body under
    the unbound names, by the evaluator of `ModelFastEval`. -/
def joinSteps (model : CModel) (names : List String) (body : Formula) :
    List (Guard × List Pattern) → State model → Nat → Option (Bool × Nat)
  | [], state, fuel =>
    if fuel < leafCost names then none
    else evalSteps model.lookup (leafFormula names state.1 body) state.2 (fuel - leafCost names)
  | (guard, entries) :: rest, state, fuel =>
    allSteps (fun pattern left =>
        if left < visitCost model guard then none
        else
          match matchArguments model names guard.arguments pattern state with
          | none => some (true, left - visitCost model guard)
          | some next => joinSteps model names body rest next (left - visitCost model guard))
      entries fuel

/-- A conjunction over a list decided by a test whose every finished run decides a proposition. -/
theorem allSteps_iff {α : Type} {test : α → Nat → Option (Bool × Nat)} {P : α → Prop}
    (sound : ∀ value fuel result rest, test value fuel = some (result, rest) → (result = true ↔ P value)) :
    ∀ (values : List α) (fuel : Nat) (result : Bool) (rest : Nat),
      allSteps test values fuel = some (result, rest) → (result = true ↔ ∀ value ∈ values, P value) := by
  intro values
  induction values with
  | nil =>
    intro fuel result rest done
    simp only [allSteps, Option.some.injEq, Prod.mk.injEq] at done
    simp [← done.1]
  | cons value others ih =>
    intro fuel result rest done
    simp only [allSteps] at done
    cases found : test value fuel with
    | none => simp [found] at done
    | some pair =>
      obtain ⟨first, left⟩ := pair
      have head := sound value fuel first left found
      cases first with
      | false =>
        simp only [found, Option.some.injEq, Prod.mk.injEq] at done
        rw [← done.1]
        simp only [Bool.false_eq_true, false_iff, List.mem_cons, forall_eq_or_imp, not_and]
        intro holds
        exact absurd (head.mpr holds) (by decide)
      | true =>
        simp only [found] at done
        rw [ih left result rest done]
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨fun rest => ⟨head.mp rfl, rest⟩, fun both => both.2⟩

theorem leaf_value (model : CModel) (names : List String) (body : Formula) (state : State model) (fuel : Nat)
    (result : Bool) (rest : Nat)
    (done : evalSteps model.lookup (leafFormula names state.1 body) state.2 fuel = some (result, rest)) :
    result = true ↔ ∀ other, Agrees names state other → body.Holds model.lookup.interpretation other := by
  rw [evalSteps_value model.lookup _ state.2 fuel result rest done, evalFormula_iff, leafFormula, closeAll_holds]
  have unbound : ∀ name, name ∉ names.filter (fun name => !state.1.contains name) ↔
      known names state.1 name = true := by
    intro name
    rw [known_iff, List.mem_filter]
    by_cases inNames : name ∈ names <;> by_cases inBound : name ∈ state.1
    · simp [inNames, inBound]
    · simp [inNames, inBound]
    · simp [inNames, inBound]
    · simp [inNames, inBound]
  constructor
  · intro holds other agrees
    exact holds other fun name absent => (agrees name ((unbound name).mp absent)).symm
  · intro holds other same
    exact holds other fun name isKnown => (same name ((unbound name).mpr isKnown)).symm

/-- A finished join decides the body at every valuation that agrees with the state on its known names, provided each
    joined guard is a guard of the body and its entries cover every tuple its table holds on. -/
theorem joinSteps_value (model : CModel) (names : List String) (body : Formula) :
    ∀ (joined : List (Guard × List Pattern)),
      (∀ pair ∈ joined, pair.1 ∈ (sides body).1 ∧
        ∀ arguments : List model.lookup.Element, arguments.length = pair.1.arguments.length →
          model.predicate pair.1.name arguments = true → ∃ pattern ∈ pair.2, Fits pattern (arguments.map Fin.val)) →
      ∀ (state : State model) (fuel : Nat) (result : Bool) (rest : Nat),
        joinSteps model names body joined state fuel = some (result, rest) →
          (result = true ↔ ∀ other, Agrees names state other → body.Holds model.lookup.interpretation other) := by
  intro joined
  induction joined with
  | nil =>
    intro _ state fuel result rest done
    simp only [joinSteps] at done
    split at done
    · cases done
    · exact leaf_value model names body state _ result rest done
  | cons pair others ih =>
    intro valid state fuel result rest done
    obtain ⟨guard, entries⟩ := pair
    have guardValid := valid (guard, entries) (List.mem_cons_self ..)
    have restValid := fun pair member => valid pair (List.mem_cons_of_mem _ member)
    simp only [joinSteps] at done
    rw [allSteps_iff (P := fun pattern => ∀ next, matchArguments model names guard.arguments pattern state = some next →
        ∀ other, Agrees names next other → body.Holds model.lookup.interpretation other) ?_ entries fuel result rest
        done]
    · constructor
      · intro all other agrees
        by_cases holds : guard.atom.Holds model.lookup.interpretation other
        · have reads : model.predicate guard.name (guard.arguments.map
              (Source.Term.eval model.lookup.interpretation other)) = true := holds
          obtain ⟨pattern, member, fits⟩ := guardValid.2 _ (List.length_map ..) reads
          obtain ⟨next, matched, agreesNext⟩ :=
            matchArguments_complete model names guard.arguments pattern state other agrees fits
          exact all pattern member next matched other agreesNext
        · exact (sides_spec model.lookup.interpretation other body).1 guard guardValid.1 holds
      · intro holds pattern _ next matched other agreesNext
        apply holds other
        intro name isKnown
        obtain ⟨knownNext, same⟩ := matchArguments_extends model names _ _ _ matched name isKnown
        rw [← same]
        exact agreesNext name knownNext
    · intro pattern left value final run
      split at run
      · cases run
      · split at run
        · rename_i unmatched
          simp only [Option.some.injEq, Prod.mk.injEq] at run
          rw [← run.1]
          simp only [true_iff]
          intro next matched
          rw [unmatched] at matched
          cases matched
        · rename_i next matched
          rw [ih restValid next _ value final run]
          constructor
          · intro holds next' matched'
            rw [matched] at matched'
            cases matched'
            exact holds
          · intro holds
            exact holds next matched

/-! Deciding a statement. -/

/-- The distinct predicate keys of a list of guards. -/
def keysOf (guards : List Guard) : List (String × Nat) :=
  (guards.map fun guard => (guard.name, guard.arguments.length)).eraseDups

/-- Each key with its entries, decoded once for all the guards that use it. -/
def tableOf (model : CModel) (guards : List Guard) : List ((String × Nat) × Option (List Pattern)) :=
  (keysOf guards).map fun key => (key, entriesOf model key)

theorem lookup_map_some {β : Type} (decode : String × Nat → β) :
    ∀ (keys : List (String × Nat)) (key : String × Nat) (value : β),
      (keys.map fun item => (item, decode item)).lookup key = some value → value = decode key
  | [], _, _, found => by simp at found
  | first :: rest, key, value, found => by
    simp only [List.map_cons, List.lookup_cons] at found
    split at found
    · rename_i same
      simp only [Option.some.injEq] at found
      rw [← found, beq_iff_eq.mp same]
    · exact lookup_map_some decode rest key value found

/-- The joinable guards of a body, with their entries. -/
def joinedOf (model : CModel) (body : Formula) : List (Guard × List Pattern) :=
  let table := tableOf model (sides body).1
  (sides body).1.filterMap fun guard =>
    match table.lookup (guard.name, guard.arguments.length) with
    | some (some entries) => some (guard, entries)
    | _ => none

theorem joinedOf_valid (model : CModel) (body : Formula) :
    ∀ pair ∈ joinedOf model body, pair.1 ∈ (sides body).1 ∧
      ∀ arguments : List model.lookup.Element, arguments.length = pair.1.arguments.length →
        model.predicate pair.1.name arguments = true → ∃ pattern ∈ pair.2, Fits pattern (arguments.map Fin.val) := by
  intro pair member
  simp only [joinedOf, List.mem_filterMap] at member
  obtain ⟨guard, listed, chosen⟩ := member
  split at chosen
  · rename_i entries found
    simp only [Option.some.injEq] at chosen
    subst chosen
    have decoded := lookup_map_some (entriesOf model) _ _ _ found
    refine ⟨listed, fun arguments length reads => ?_⟩
    rw [← length] at decoded
    exact entriesOf_complete model guard.name arguments decoded.symm reads
  · cases chosen

/-- The true entries of a predicate's table, without decoding: `none` where `entriesOf` gives none or may. -/
def countOf (model : CModel) (key : String × Nat) : Option Nat :=
  match foldedAt model.predicates key with
  | some folded =>
    match folded.inner with
    | .sparse 0 exceptions => some exceptions.size
    | _ => none
  | none =>
    match model.base.predicates[key]? with
    | none => some 0
    | some (.sparse 0 exceptions) => some exceptions.size
    | some _ => none

/-- Steps charged before the entries are decoded: one per pair of guards for finding the distinct keys, and for each
    key one per counted entry and argument and one more per entry. -/
def decodeCost (model : CModel) (guards : List Guard) : Nat :=
  guards.length * guards.length +
    (keysOf guards).foldl (fun total key => total + (countOf model key).getD 0 * (1 + key.2)) 0

/-- The join's steps if no entry is pruned: decoding, every visit and every leaf. No theorem depends on it. -/
def joinEstimate (model : CModel) (names : List String) (guards : List Guard) : Nat :=
  let walk := guards.foldl (fun (state : Nat × Nat) guard =>
    match countOf model (guard.name, guard.arguments.length) with
    | some count => (state.1 * count, state.2 + state.1 * count * visitCost model guard)
    | none => state) (1, 0)
  decodeCost model guards + walk.2 + walk.1 * (leafCost names + 1)

/-- Decide a statement. When some guard has a sparse table with default 0, the evaluation of `ModelCopy` runs first
    with at most the join's estimated steps, and the join runs with the steps left if that evaluation runs out; the
    entries are decoded only after their cost is charged. With no usable guard, try a witness for an existential
    conjunction before `sentenceStepsC`. All paths decide the same value (`sentenceStepsJ_iff`). -/
def sentenceStepsJ (model : CModel) (formula : Formula) (fuel : Nat) : Decided :=
  if formulaWithin (freeVariables formula) formula then
    let closed := closeAll (freeVariables formula) formula
    let guards := (sides (strip closed).2).1
    if guards.any (fun guard => (countOf model (guard.name, guard.arguments.length)).isSome) then
      let first := min fuel (joinEstimate model (strip closed).1 guards)
      match sentenceStepsC model formula first with
      | .value result rest => .value result (rest + (fuel - first))
      | .scope => .scope
      | .work =>
        if decodeCost model guards < fuel - first then
          match joinSteps model (strip closed).1 (strip closed).2 (joinedOf model (strip closed).2)
              ([], fun _ => model.lookup.element 0) (fuel - first - decodeCost model guards) with
          | some (result, rest) => .value result rest
          | none => .work
        else .work
    else Witness.decideSentence model formula fuel
  else .scope

theorem sentenceStepsJ_iff {model : CModel} {formula : Formula} {fuel : Nat} {result : Bool} {rest : Nat}
    (decided : sentenceStepsJ model formula fuel = .value result rest) :
    result = true ↔ ∀ valuation, formula.Holds model.lookup.interpretation valuation := by
  unfold sentenceStepsJ at decided
  split at decided
  · rename_i covered
    have within := (formulaWithin_iff _ formula).mp covered
    simp only at decided
    split at decided
    · try simp only at decided
      split at decided
      · rename_i value left copied
        simp only [Decided.value.injEq] at decided
        obtain ⟨rfl, _⟩ := decided
        exact sentenceStepsC_iff copied
      · cases decided
      · split at decided
        · split at decided
          · rename_i value left found
            simp only [Decided.value.injEq] at decided
            obtain ⟨rfl, rfl⟩ := decided
            rw [joinSteps_value model _ _ _ (joinedOf_valid model _) _ _ value left found,
              ← closed_iff model.lookup.interpretation formula within (fun _ => model.lookup.element 0),
              ← strip_closeAll (closeAll (freeVariables formula) formula), closeAll_holds, strip_closeAll]
            constructor
            · intro holds other same
              apply holds other
              intro name isKnown
              rcases (known_iff _ _ _).mp isKnown with inBound | absent
              · cases inBound
              · exact (same name absent).symm
            · intro holds other agrees
              apply holds other
              intro name absent
              exact (agrees name ((known_iff _ _ _).mpr (Or.inr absent))).symm
          · cases decided
        · cases decided
    · exact Witness.decideSentence_iff decided
  · cases decided

theorem sentenceStepsJ_scope (model : CModel) (formula : Formula) (fuel : Nat) :
    sentenceStepsJ model formula fuel = .scope ↔ formulaWithin (freeVariables formula) formula = false := by
  unfold sentenceStepsJ
  by_cases covered : formulaWithin (freeVariables formula) formula = true
  · simp only [covered, ↓reduceIte, Bool.true_eq_false, iff_false]
    try simp only
    split
    · try simp only
      split
      · simp
      · rename_i copied
        rw [sentenceStepsC_scope] at copied
        rw [covered] at copied
        cases copied
      · split
        · split <;> simp
        · simp
    · exact Witness.decideSentence_ne_scope model formula fuel covered
  · simp [covered]

def checkStepsJ (model : CModel) : Nat → List Formula → Nat → Except StepFailure Nat
  | _, [], fuel => .ok fuel
  | index, formula :: rest, fuel =>
    match sentenceStepsJ model formula fuel with
    | .value true left => checkStepsJ model (index + 1) rest left
    | .value false _ => .error (.rejected (.statement index))
    | .scope => .error (.rejected (.scope index))
    | .work => .error .work

theorem checkStepsJ_sound (model : CModel) :
    ∀ (formulas : List Formula) (index fuel left : Nat), checkStepsJ model index formulas fuel = .ok left →
      ∀ formula ∈ formulas, ∀ valuation, formula.Holds model.lookup.interpretation valuation := by
  intro formulas
  induction formulas with
  | nil => intro _ _ _ _ formula member; cases member
  | cons first others ih =>
    intro index fuel final accepted formula member
    simp only [checkStepsJ] at accepted
    split at accepted
    · rename_i rest decided
      rcases List.mem_cons.mp member with same | later
      · subst same
        exact (sentenceStepsJ_iff decided).mp rfl
      · exact ih (index + 1) rest final accepted formula later
    · cases accepted
    · cases accepted
    · cases accepted

/-! Agreement with the full evaluation. -/

/-- The join and the copy-skipping evaluation of `ModelCopy` decide every statement alike when both finish. -/
theorem sentence_agreeJC (model : CModel) (formula : Formula) (fuel fuel' : Nat) :
    (∀ first left second right, sentenceStepsC model formula fuel = .value first left →
        sentenceStepsJ model formula fuel' = .value second right → first = second) ∧
      (sentenceStepsC model formula fuel = .scope ↔ sentenceStepsJ model formula fuel' = .scope) := by
  constructor
  · intro first left second right old new
    exact Bool.eq_iff_iff.mpr ((sentenceStepsC_iff old).trans (sentenceStepsJ_iff new).symm)
  · rw [sentenceStepsC_scope, sentenceStepsJ_scope]

/-- The join and the evaluation of every assignment of `ModelSteps` decide every statement alike when both finish. -/
theorem sentence_agreeJ (model : FiniteModel) (formula : Formula) (fuel fuel' : Nat) :
    (∀ first left second right, Model.sentenceSteps model formula fuel = .value first left →
        sentenceStepsJ (embed model) formula fuel' = .value second right → first = second) ∧
      (Model.sentenceSteps model formula fuel = .scope ↔ sentenceStepsJ (embed model) formula fuel' = .scope) := by
  constructor
  · intro first left second right old new
    have one := Model.sentenceSteps_iff old
    have two := sentenceStepsJ_iff new
    rw [embed_lookup, ofModel_interpretation] at two
    exact Bool.eq_iff_iff.mpr (one.trans two.symm)
  · rw [old_sentenceSteps_scope, sentenceStepsJ_scope]

theorem checkStepsJ_agree (model : FiniteModel) :
    ∀ (formulas : List Formula) (index fuel fuel' : Nat),
      Agree (Model.checkSteps model index formulas fuel) (checkStepsJ (embed model) index formulas fuel') := by
  intro formulas
  induction formulas with
  | nil => intro index fuel fuel'; exact Or.inr (Or.inr (Or.inl ⟨fuel, fuel', rfl, rfl⟩))
  | cons formula rest ih =>
    intro index fuel fuel'
    obtain ⟨values, scopes⟩ := sentence_agreeJ model formula fuel fuel'
    simp only [Model.checkSteps, checkStepsJ]
    cases old : Model.sentenceSteps model formula fuel with
    | work => exact Or.inl rfl
    | scope =>
      have new := scopes.mp old
      simp only [new]
      exact Or.inr (Or.inr (Or.inr ⟨.scope index, rfl, rfl⟩))
    | value first left =>
      cases new : sentenceStepsJ (embed model) formula fuel' with
      | work => exact Or.inr (Or.inl rfl)
      | scope => exact absurd (scopes.mpr new) (by simp [old])
      | value second right =>
        have same := values first left second right old new
        subst same
        cases first with
        | true => exact ih (index + 1) left right
        | false => exact Or.inr (Or.inr (Or.inr ⟨.statement index, rfl, rfl⟩))

end Fang.TptpCandidate.FullFof.Model.Fast
