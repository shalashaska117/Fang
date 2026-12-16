/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Definitional splitting over ordered equality certificates. A definition names
   a clause, its body, by a predicate that occurs neither in the problem nor in
   any body. Every checked clause is valid in the extension of a model of the
   problem that reads each name as the universal closure of its body, so a
   checked empty clause still refutes the problem. -/
import OrderedTrace

namespace Fang.Equality.Split
open Fang.Equality

/-! Variables. -/

mutual
def termVars : Fang.Term → List Nat
  | .var x => [x]
  | .app _ arguments => termsVars arguments
def termsVars : List Fang.Term → List Nat
  | [] => []
  | term :: rest => termVars term ++ termsVars rest
end

def atomVars : Atom → List Nat
  | .predicate atom => termsVars atom.args
  | .equal left right => termVars left ++ termVars right

def literalVars (literal : Literal) : List Nat := atomVars literal.atom

def clauseVars : Clause → List Nat
  | [] => []
  | literal :: rest => literalVars literal ++ clauseVars rest

theorem mem_termsVars {x : Nat} {term : Fang.Term} :
    ∀ {terms : List Fang.Term}, term ∈ terms → x ∈ termVars term → x ∈ termsVars terms
  | [], member, _ => by cases member
  | head :: rest, member, inside => by
    simp only [termsVars, List.mem_append]
    rcases List.mem_cons.mp member with same | later
    · subst same
      exact Or.inl inside
    · exact Or.inr (mem_termsVars later inside)

theorem mem_clauseVars {x : Nat} {literal : Literal} :
    ∀ {clause : Clause}, literal ∈ clause → x ∈ literalVars literal → x ∈ clauseVars clause
  | [], member, _ => by cases member
  | head :: rest, member, inside => by
    simp only [clauseVars, List.mem_append]
    rcases List.mem_cons.mp member with same | later
    · subst same
      exact Or.inl inside
    · exact Or.inr (mem_clauseVars later inside)

/-! Agreement of valuations on the variables of a clause. -/

theorem eval_agree {D : Type} (model : Interpretation D) {first second : Nat → D} :
    ∀ term : Fang.Term, (∀ x ∈ termVars term, first x = second x) →
      term.eval model first = term.eval model second
  | .var x, agree => by
    simp only [Fang.Term.eval]
    exact agree x (by simp [termVars])
  | .app symbol arguments, agree => by
    simp only [Fang.Term.eval]
    congr 1
    apply List.map_congr_left
    intro term member
    exact eval_agree model term (fun x inside => agree x (by
      simp only [termVars]
      exact mem_termsVars member inside))

theorem atom_holds_agree {D : Type} (model : Interpretation D) {first second : Nat → D} :
    ∀ atom : Atom, (∀ x ∈ atomVars atom, first x = second x) →
      (atom.Holds model first ↔ atom.Holds model second)
  | .predicate atom, agree => by
    have same : atom.args.map (Fang.Term.eval model first) = atom.args.map (Fang.Term.eval model second) :=
      List.map_congr_left (fun term member =>
        eval_agree model term (fun x inside => agree x (mem_termsVars member inside)))
    simp only [Fang.Equality.Atom.Holds, Fang.Atom.Holds, same]
  | .equal left right, agree => by
    have leftSame := eval_agree model left (fun x inside => agree x (by
      simp only [atomVars, List.mem_append]
      exact Or.inl inside))
    have rightSame := eval_agree model right (fun x inside => agree x (by
      simp only [atomVars, List.mem_append]
      exact Or.inr inside))
    simp only [Fang.Equality.Atom.Holds, leftSame, rightSame]

theorem literal_holds_agree {D : Type} (model : Interpretation D) {first second : Nat → D}
    (literal : Literal) (agree : ∀ x ∈ literalVars literal, first x = second x) :
    (literal.Holds model first ↔ literal.Holds model second) := by
  have same := atom_holds_agree model literal.atom agree
  unfold Fang.Equality.Literal.Holds
  cases literal.positive <;> simp [same]

theorem clause_holds_agree {D : Type} (model : Interpretation D) {first second : Nat → D}
    (clause : Clause) (agree : ∀ x ∈ clauseVars clause, first x = second x) :
    (clauseHolds model first clause ↔ clauseHolds model second clause) := by
  constructor
  · rintro ⟨literal, member, holds⟩
    exact ⟨literal, member,
      (literal_holds_agree model literal (fun x inside => agree x (mem_clauseVars member inside))).mp holds⟩
  · rintro ⟨literal, member, holds⟩
    exact ⟨literal, member,
      (literal_holds_agree model literal (fun x inside => agree x (mem_clauseVars member inside))).mpr holds⟩

/-! A valid clause whose parts share no variables has a valid part. -/

def disjoint (first second : Clause) : Bool :=
  (clauseVars first).all (fun x => decide (x ∉ clauseVars second))

def pairwiseDisjoint : List Clause → Bool
  | [] => true
  | group :: rest => rest.all (disjoint group) && pairwiseDisjoint rest

/-- If at every valuation some part holds, and no two parts share a variable, then
    some part holds at every valuation. -/
theorem some_part_valid {D : Type} [Nonempty D] (model : Interpretation D) :
    ∀ (parts : List Clause), pairwiseDisjoint parts = true →
      (∀ valuation : Nat → D, ∃ part ∈ parts, clauseHolds model valuation part) →
      ∃ part ∈ parts, clauseValid model part
  | [], _, covered => by
    obtain ⟨value⟩ := (inferInstance : Nonempty D)
    obtain ⟨part, member, _⟩ := covered (fun _ => value)
    cases member
  | group :: rest, separated, covered => by
    simp only [pairwiseDisjoint, Bool.and_eq_true, List.all_eq_true] at separated
    obtain ⟨apart, restSeparated⟩ := separated
    by_cases valid : clauseValid model group
    · exact ⟨group, List.mem_cons.mpr (Or.inl rfl), valid⟩
    · obtain ⟨witness, failing⟩ :=
        Classical.not_forall.mp (show ¬ ∀ valuation : Nat → D, clauseHolds model valuation group from valid)
      have restCovered : ∀ valuation : Nat → D, ∃ part ∈ rest, clauseHolds model valuation part := by
        intro valuation
        let mixed : Nat → D := fun x => if x ∈ clauseVars group then witness x else valuation x
        obtain ⟨part, member, holds⟩ := covered mixed
        rcases List.mem_cons.mp member with same | later
        · subst same
          exact absurd ((clause_holds_agree model part (fun x inside => by simp [mixed, inside])).mp holds)
            failing
        · refine ⟨part, later, (clause_holds_agree model part (fun x inside => ?_)).mp holds⟩
          have outside : x ∉ clauseVars group := by
            intro inGroup
            have separate := apart part later
            simp only [disjoint, List.all_eq_true, decide_eq_true_eq] at separate
            exact separate x inGroup inside
          simp [mixed, outside]
      obtain ⟨found, member, foundValid⟩ := some_part_valid model rest restSeparated restCovered
      exact ⟨found, List.mem_cons.mpr (Or.inr member), foundValid⟩

/-! Definitions and the extended model. -/

structure Definition where
  name : Nat
  body : Clause
  deriving Repr, DecidableEq

def nameLiteral (name : Nat) (positive : Bool) : Literal := ⟨positive, .predicate ⟨name, []⟩⟩

def literalAvoids (name : Nat) (literal : Literal) : Bool :=
  match literal.atom with
  | .predicate atom => atom.pred != name
  | .equal _ _ => true

def clauseAvoids (name : Nat) (clause : Clause) : Bool := clause.all (literalAvoids name)

def bodyOf (definitions : List Definition) (name : Nat) : Option Clause :=
  (definitions.find? (fun definition => definition.name == name)).map Definition.body

/-- No name occurs in the problem or in any body. -/
def definitionsFresh (problem : Problem) (definitions : List Definition) : Bool :=
  definitions.all fun definition =>
    problem.all (clauseAvoids definition.name) &&
      definitions.all (fun other => clauseAvoids definition.name other.body)

/-- A name reads as the universal closure of its body; every other symbol keeps its meaning. -/
def extend {D : Type} (model : Interpretation D) (definitions : List Definition) : Interpretation D where
  function := model.function
  predicate := fun symbol arguments =>
    match bodyOf definitions symbol with
    | some body => clauseValid model body
    | none => model.predicate symbol arguments

theorem eval_extend {D : Type} (model : Interpretation D) (definitions : List Definition)
    (valuation : Nat → D) : ∀ term : Fang.Term,
      term.eval (extend model definitions) valuation = term.eval model valuation
  | .var _ => by simp only [Fang.Term.eval]
  | .app symbol arguments => by
    simp only [Fang.Term.eval, extend]
    congr 1
    apply List.map_congr_left
    intro term _
    exact eval_extend model definitions valuation term

theorem bodyOf_none {definitions : List Definition} {symbol : Nat}
    (absent : ∀ definition ∈ definitions, definition.name ≠ symbol) : bodyOf definitions symbol = none := by
  unfold bodyOf
  have none : definitions.find? (fun definition => definition.name == symbol) = none := by
    rw [List.find?_eq_none]
    intro definition member
    simpa using absent definition member
  rw [none]
  rfl

theorem bodyOf_mem {definitions : List Definition} {symbol : Nat} {body : Clause}
    (found : bodyOf definitions symbol = some body) : ∃ definition ∈ definitions, definition.body = body := by
  unfold bodyOf at found
  cases search : definitions.find? (fun definition => definition.name == symbol) with
  | none => simp [search] at found
  | some definition =>
    simp only [search, Option.map_some, Option.some.injEq] at found
    exact ⟨definition, List.mem_of_find?_eq_some search, found⟩

theorem literal_extend {D : Type} (model : Interpretation D) (definitions : List Definition)
    (literal : Literal) (avoids : ∀ definition ∈ definitions, literalAvoids definition.name literal = true)
    (valuation : Nat → D) :
    (literal.Holds (extend model definitions) valuation ↔ literal.Holds model valuation) := by
  have atomSame : literal.atom.Holds (extend model definitions) valuation ↔ literal.atom.Holds model valuation := by
    cases atomCase : literal.atom with
    | predicate atom =>
      have absent : ∀ definition ∈ definitions, definition.name ≠ atom.pred := by
        intro definition member
        have := avoids definition member
        simp only [literalAvoids, atomCase, bne_iff_ne, ne_eq] at this
        exact fun same => this same.symm
      have arguments : atom.args.map (Fang.Term.eval (extend model definitions) valuation) =
          atom.args.map (Fang.Term.eval model valuation) :=
        List.map_congr_left (fun term _ => eval_extend model definitions valuation term)
      simp only [Fang.Equality.Atom.Holds, Fang.Atom.Holds, arguments]
      simp only [extend, bodyOf_none absent]
    | equal left right =>
      simp only [Fang.Equality.Atom.Holds, eval_extend]
  unfold Fang.Equality.Literal.Holds
  cases literal.positive <;> simp [atomSame]

theorem clause_extend {D : Type} (model : Interpretation D) (definitions : List Definition)
    (clause : Clause) (avoids : ∀ definition ∈ definitions, clauseAvoids definition.name clause = true)
    (valuation : Nat → D) :
    (clauseHolds (extend model definitions) valuation clause ↔ clauseHolds model valuation clause) := by
  have each : ∀ literal ∈ clause, ∀ definition ∈ definitions, literalAvoids definition.name literal = true :=
    fun literal member definition inside => by
      have := avoids definition inside
      simp only [clauseAvoids, List.all_eq_true] at this
      exact this literal member
  constructor
  · rintro ⟨literal, member, holds⟩
    exact ⟨literal, member, (literal_extend model definitions literal (each literal member) valuation).mp holds⟩
  · rintro ⟨literal, member, holds⟩
    exact ⟨literal, member, (literal_extend model definitions literal (each literal member) valuation).mpr holds⟩

theorem name_holds {D : Type} (model : Interpretation D) (definitions : List Definition) {name : Nat}
    {body : Clause} (found : bodyOf definitions name = some body) (positive : Bool) (valuation : Nat → D) :
    ((nameLiteral name positive).Holds (extend model definitions) valuation ↔
      (if positive then clauseValid model body else ¬ clauseValid model body)) := by
  unfold Fang.Equality.Literal.Holds nameLiteral
  simp only [Fang.Equality.Atom.Holds, Fang.Atom.Holds, extend, found]

/-- The bodies of a fresh list avoid every name. -/
theorem body_avoids {problem : Problem} {definitions : List Definition}
    (fresh : definitionsFresh problem definitions = true) {name : Nat} {body : Clause}
    (found : bodyOf definitions name = some body) :
    ∀ definition ∈ definitions, clauseAvoids definition.name body = true := by
  obtain ⟨owner, ownerMember, ownerBody⟩ := bodyOf_mem found
  intro definition member
  simp only [definitionsFresh, List.all_eq_true, Bool.and_eq_true] at fresh
  have := (fresh definition member).2 owner ownerMember
  rwa [ownerBody] at this

theorem problem_extend {D : Type} (model : Interpretation D) {problem : Problem} {definitions : List Definition}
    (fresh : definitionsFresh problem definitions = true) (original : models model problem) :
    models (extend model definitions) problem := by
  intro clause member valuation
  have avoids : ∀ definition ∈ definitions, clauseAvoids definition.name clause = true := by
    intro definition inside
    simp only [definitionsFresh, List.all_eq_true, Bool.and_eq_true] at fresh
    exact (fresh definition inside).1 clause member
  exact (clause_extend model definitions clause avoids valuation).mpr (original clause member valuation)

/-! Component clauses. -/

def atomGround (atom : Atom) : Bool := (atomVars atom).isEmpty

/-- The atom of a body made of one positive ground literal. -/
def groundUnit (body : Clause) : Option Atom :=
  match body with
  | [⟨true, atom⟩] => if atomGround atom then some atom else none
  | _ => none

theorem groundUnit_spec {body : Clause} {atom : Atom} (found : groundUnit body = some atom) :
    body = [⟨true, atom⟩] ∧ atomGround atom = true := by
  unfold groundUnit at found
  split at found
  · split at found
    · rename_i ground
      simp only [Option.some.injEq] at found
      subst found
      exact ⟨rfl, ground⟩
    · cases found
  · cases found

/-- `¬P ∨ B` for a positive component, `P ∨ ¬L` for the complement of a ground body `L`. -/
def componentClause (body : Clause) (name : Nat) (positive : Bool) : Option Clause :=
  if positive then some (body ++ [nameLiteral name false])
  else (groundUnit body).map (fun atom => [⟨false, atom⟩, nameLiteral name true])

theorem ground_atom_holds {D : Type} (model : Interpretation D) {atom : Atom} (ground : atomGround atom = true)
    (first second : Nat → D) : (atom.Holds model first ↔ atom.Holds model second) := by
  apply atom_holds_agree model atom
  intro x inside
  simp only [atomGround, List.isEmpty_iff] at ground
  rw [ground] at inside
  cases inside

theorem component_valid {D : Type} (model : Interpretation D) {definitions : List Definition}
    {name : Nat} {body output : Clause} {positive : Bool}
    (avoids : ∀ definition ∈ definitions, clauseAvoids definition.name body = true)
    (found : bodyOf definitions name = some body)
    (built : componentClause body name positive = some output) :
    clauseValid (extend model definitions) output := by
  intro valuation
  cases positive with
  | true =>
    simp only [componentClause, ↓reduceIte, Option.some.injEq] at built
    subst built
    by_cases valid : clauseValid model body
    · obtain ⟨literal, member, holds⟩ :=
        (clause_extend model definitions body avoids valuation).mpr (valid valuation)
      exact ⟨literal, List.mem_append.mpr (Or.inl member), holds⟩
    · refine ⟨nameLiteral name false, List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), ?_⟩
      have named := name_holds model definitions found false valuation
      simp only [Bool.false_eq_true, ↓reduceIte] at named
      exact named.mpr valid
  | false =>
    simp only [componentClause, Bool.false_eq_true, ↓reduceIte] at built
    cases unit : groundUnit body with
    | none => simp [unit] at built
    | some atom =>
      simp only [unit, Option.map_some, Option.some.injEq] at built
      subst built
      obtain ⟨shape, ground⟩ := groundUnit_spec unit
      subst shape
      have unitAvoids : ∀ definition ∈ definitions, literalAvoids definition.name ⟨true, atom⟩ = true :=
        fun definition member => by
          have := avoids definition member
          simp only [clauseAvoids, List.all_cons, List.all_nil, Bool.and_true] at this
          exact this
      by_cases holds : atom.Holds model valuation
      · refine ⟨nameLiteral name true, List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr rfl)), ?_⟩
        have named := name_holds model definitions found true valuation
        simp only [↓reduceIte] at named
        apply named.mpr
        intro other
        refine ⟨⟨true, atom⟩, List.mem_singleton.mpr rfl, ?_⟩
        simp only [Fang.Equality.Literal.Holds, ↓reduceIte]
        exact (ground_atom_holds model ground valuation other).mp holds
      · refine ⟨⟨false, atom⟩, List.mem_cons.mpr (Or.inl rfl), ?_⟩
        have same := literal_extend model definitions ⟨true, atom⟩ unitAvoids valuation
        simp only [Fang.Equality.Literal.Holds, ↓reduceIte] at same
        simp only [Fang.Equality.Literal.Holds, Bool.false_eq_true, ↓reduceIte]
        exact fun extended => holds (same.mp extended)

/-! Split clauses. -/

structure Part where
  name : Nat
  positive : Bool
  positions : List Nat
  deriving Repr, DecidableEq

def pick (clause : Clause) (positions : List Nat) : Clause := positions.filterMap (fun index => clause[index]?)

def restFrom (positions : List Nat) : Nat → Clause → Clause
  | _, [] => []
  | index, literal :: more =>
    if index ∈ positions then restFrom positions (index + 1) more
    else literal :: restFrom positions (index + 1) more

/-- The literals at the positions outside every part, in order. -/
def rest (clause : Clause) (positions : List Nat) : Clause := restFrom positions 0 clause

theorem mem_restFrom {positions : List Nat} {literal : Literal} :
    ∀ (start : Nat) (clause : Clause) (index : Nat), clause[index]? = some literal →
      start + index ∉ positions → literal ∈ restFrom positions start clause
  | _, [], _, found, _ => by simp at found
  | start, head :: more, 0, found, outside => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found
    subst found
    simp only [Nat.add_zero] at outside
    simp only [restFrom, outside, ↓reduceIte]
    exact List.mem_cons.mpr (Or.inl rfl)
  | start, head :: more, index + 1, found, outside => by
    simp only [List.getElem?_cons_succ] at found
    have later := mem_restFrom (start + 1) more index found (by
      have : start + 1 + index = start + (index + 1) := by omega
      rw [this]
      exact outside)
    simp only [restFrom]
    split
    · exact later
    · exact List.mem_cons.mpr (Or.inr later)

theorem restFrom_sublist (positions : List Nat) :
    ∀ (start : Nat) (clause : Clause), ∀ literal ∈ restFrom positions start clause, literal ∈ clause
  | _, [] => by simp [restFrom]
  | start, head :: more => by
    intro literal member
    simp only [restFrom] at member
    split at member
    · exact List.mem_cons.mpr (Or.inr (restFrom_sublist positions (start + 1) more literal member))
    · rcases List.mem_cons.mp member with same | later
      · exact List.mem_cons.mpr (Or.inl same)
      · exact List.mem_cons.mpr (Or.inr (restFrom_sublist positions (start + 1) more literal later))

/-- Each variable renamed to its rank among the clause's variables by first occurrence. -/
def firstOccurrences : List Nat → List Nat
  | [] => []
  | x :: more => x :: (firstOccurrences more).filter (· != x)

def renumbering (clause : Clause) : Fang.Subst :=
  (firstOccurrences (clauseVars clause)).zipIdx.map (fun pair => (pair.1, Fang.Term.var pair.2))

def renumbered (clause : Clause) : Clause := clause.map (Literal.subst (renumbering clause))

/-- A negative part is the complement of a one-literal positive body. -/
def complementOf (group body : Clause) : Bool :=
  match group, body with
  | [⟨false, atom⟩], [⟨true, other⟩] => decide (atom = other)
  | _, _ => false

theorem complementOf_spec {group body : Clause} (matched : complementOf group body = true) :
    ∃ atom, group = [⟨false, atom⟩] ∧ body = [⟨true, atom⟩] := by
  unfold complementOf at matched
  split at matched
  · simp only [decide_eq_true_eq] at matched
    subst matched
    exact ⟨_, rfl, rfl⟩
  · cases matched

def partMatches (definitions : List Definition) (part : Part) (group : Clause) : Bool :=
  match bodyOf definitions part.name with
  | none => false
  | some body => if part.positive then decide (renumbered group = body) else complementOf group body

def splitClause (definitions : List Definition) (parent : Clause) (parts : List Part) : Option Clause :=
  let positions := parts.flatMap Part.positions
  let remaining := rest parent positions
  if parts.all (fun part => partMatches definitions part (pick parent part.positions)) &&
      pairwiseDisjoint (parts.map (fun part => pick parent part.positions) ++ [remaining]) &&
      positions.all (· < parent.length) && decide positions.Nodup then
    some (parts.map (fun part => nameLiteral part.name part.positive) ++ remaining)
  else none

theorem split_valid {D : Type} [Nonempty D] (model : Interpretation D) {problem : Problem}
    {definitions : List Definition} {parent output : Clause} {parts : List Part}
    (fresh : definitionsFresh problem definitions = true)
    (parentValid : clauseValid (extend model definitions) parent)
    (built : splitClause definitions parent parts = some output) :
    clauseValid (extend model definitions) output := by
  unfold splitClause at built
  simp only at built
  split at built
  · rename_i conditions
    simp only [Option.some.injEq] at built
    subst built
    simp only [Bool.and_eq_true] at conditions
    obtain ⟨⟨⟨matched, separated⟩, _⟩, _⟩ := conditions
    let groups := parts.map (fun part => pick parent part.positions) ++
      [rest parent (parts.flatMap Part.positions)]
    have covered : ∀ valuation : Nat → D, ∃ group ∈ groups,
        clauseHolds (extend model definitions) valuation group := by
      intro valuation
      obtain ⟨literal, member, holds⟩ := parentValid valuation
      obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
      by_cases chosen : index ∈ parts.flatMap Part.positions
      · obtain ⟨part, partMember, inside⟩ := List.mem_flatMap.mp chosen
        refine ⟨pick parent part.positions, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨part, partMember, rfl⟩)),
          literal, ?_, holds⟩
        exact List.mem_filterMap.mpr ⟨index, inside, found⟩
      · refine ⟨rest parent (parts.flatMap Part.positions),
          List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), literal, ?_, holds⟩
        exact mem_restFrom 0 parent index found (by simpa using chosen)
    obtain ⟨group, groupMember, groupValid⟩ := some_part_valid (extend model definitions) groups separated covered
    intro valuation
    rcases List.mem_append.mp groupMember with fromPart | isRest
    · obtain ⟨part, partMember, rfl⟩ := List.mem_map.mp fromPart
      have partMatched := (List.all_eq_true.mp matched) part partMember
      refine ⟨nameLiteral part.name part.positive,
        List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨part, partMember, rfl⟩)), ?_⟩
      unfold partMatches at partMatched
      cases found : bodyOf definitions part.name with
      | none => simp [found] at partMatched
      | some body =>
        simp only [found] at partMatched
        have avoids := body_avoids fresh found
        have named := name_holds model definitions found part.positive valuation
        cases positiveCase : part.positive with
        | true =>
          simp only [positiveCase, ↓reduceIte, decide_eq_true_eq] at partMatched named
          apply named.mpr
          intro other
          have instantiated : clauseValid (extend model definitions) (renumbered (pick parent part.positions)) :=
            clause_valid_subst (extend model definitions)
              (renumbering (pick parent part.positions)) (pick parent part.positions) groupValid
          rw [partMatched] at instantiated
          exact (clause_extend model definitions body avoids other).mp (instantiated other)
        | false =>
          simp only [positiveCase, Bool.false_eq_true, ↓reduceIte] at partMatched named
          apply named.mpr
          intro bodyValid
          obtain ⟨atom, pickShape, bodyShape⟩ := complementOf_spec partMatched
          subst bodyShape
          obtain ⟨value⟩ := (inferInstance : Nonempty D)
          have groupHolds := groupValid (fun _ => value)
          rw [pickShape] at groupHolds
          obtain ⟨literal, member, holds⟩ := groupHolds
          rw [List.mem_singleton] at member
          subst member
          obtain ⟨bodyLiteral, bodyMember, bodyLiteralHolds⟩ := bodyValid (fun _ => value)
          rw [List.mem_singleton] at bodyMember
          subst bodyMember
          have unitAvoids : ∀ definition ∈ definitions, literalAvoids definition.name ⟨true, atom⟩ = true :=
            fun definition inside => by
              have := avoids definition inside
              simp only [clauseAvoids, List.all_cons, List.all_nil, Bool.and_true] at this
              exact this
          have same := literal_extend model definitions ⟨true, atom⟩ unitAvoids (fun _ => value)
          have bodyAtom : atom.Holds model (fun _ => value) := by
            simpa [Fang.Equality.Literal.Holds] using bodyLiteralHolds
          have groupAtom : ¬ atom.Holds (extend model definitions) (fun _ => value) := by
            simpa [Fang.Equality.Literal.Holds] using holds
          exact groupAtom (same.mpr bodyAtom)
    · rw [List.mem_singleton] at isRest
      subst isRest
      obtain ⟨literal, member, holds⟩ := groupValid valuation
      exact ⟨literal, List.mem_append.mpr (Or.inr member), holds⟩
  · cases built

/-! Certificates. -/

inductive Step where
  | ordinary (step : Ordered.Step)
  | component (name : Nat) (positive : Bool) (claimed : Clause)
  | split (parent : Nat) (parts : List Part) (claimed : Clause)
  deriving Repr

structure Certificate where
  definitions : List Definition
  steps : List Step
  final : Nat
  deriving Repr

inductive Error where
  | trace : TraceError → Error
  | definitions
  | undefined : Nat → Error
  | component
  | split
  deriving Repr

def claim (result : Option Clause) (claimed : Clause) (error : Error) : Except Error Clause :=
  match result with
  | none => .error error
  | some actual => if actual = claimed then .ok actual else .error (.trace .claimedClause)

theorem claim_exact {result : Option Clause} {claimed output : Clause} {error : Error}
    (accepted : claim result claimed error = .ok output) : result = some output := by
  unfold claim at accepted
  cases result with
  | none => cases accepted
  | some actual =>
    simp only at accepted
    split at accepted
    · cases accepted
      rfl
    · cases accepted

def checkStep (problem : Problem) (definitions : List Definition) (checked : List Clause) :
    Step → Except Error Clause
  | .ordinary step => (Ordered.checkStep problem checked step).mapError .trace
  | .component name positive claimed =>
    match bodyOf definitions name with
    | none => .error (.undefined name)
    | some body => claim (componentClause body name positive) claimed .component
  | .split parent parts claimed =>
    match checked[parent]? with
    | none => .error (.trace (.parentIndex parent))
    | some clause => claim (splitClause definitions clause parts) claimed .split

def checkSteps (problem : Problem) (definitions : List Definition) :
    List Clause → List Step → Except Error (List Clause)
  | checked, [] => .ok checked
  | checked, step :: rest => do
    let output ← checkStep problem definitions checked step
    checkSteps problem definitions (checked ++ [output]) rest

def check (problem : Problem) (certificate : Certificate) : Except Error Unit :=
  if definitionsFresh problem certificate.definitions then
    match checkSteps problem certificate.definitions [] certificate.steps with
    | .error error => .error error
    | .ok checked =>
      if certificate.final + 1 = checked.length then
        if checked[certificate.final]? = some [] then .ok () else .error (.trace .finalNotEmpty)
      else .error (.trace .finalIndex)
  else .error .definitions

theorem checkStep_sound {D : Type} [Nonempty D] (model : Interpretation D) (problem : Problem)
    (definitions : List Definition) (checked : List Clause) (step : Step) (output : Clause)
    (fresh : definitionsFresh problem definitions = true)
    (original : models (extend model definitions) problem)
    (previous : ∀ clause ∈ checked, clauseValid (extend model definitions) clause)
    (accepted : checkStep problem definitions checked step = .ok output) :
    clauseValid (extend model definitions) output := by
  cases step with
  | ordinary step =>
    simp only [checkStep] at accepted
    cases ordered : Ordered.checkStep problem checked step with
    | error error => simp [ordered, Except.mapError] at accepted
    | ok clause =>
      simp only [ordered, Except.mapError] at accepted
      cases accepted
      exact Ordered.checkStep_sound (extend model definitions) problem checked step output original previous ordered
  | component name positive claimed =>
    simp only [checkStep] at accepted
    cases found : bodyOf definitions name with
    | none => simp [found] at accepted
    | some body =>
      simp only [found] at accepted
      exact component_valid model (body_avoids fresh found) found (claim_exact accepted)
  | split parent parts claimed =>
    simp only [checkStep] at accepted
    cases found : checked[parent]? with
    | none => simp [found] at accepted
    | some clause =>
      simp only [found] at accepted
      exact split_valid model fresh (previous clause (List.mem_of_getElem? found)) (claim_exact accepted)

theorem checkSteps_sound {D : Type} [Nonempty D] (model : Interpretation D) (problem : Problem)
    (definitions : List Definition) (fresh : definitionsFresh problem definitions = true)
    (original : models (extend model definitions) problem) :
    ∀ (steps : List Step) (checked result : List Clause),
      (∀ clause ∈ checked, clauseValid (extend model definitions) clause) →
      checkSteps problem definitions checked steps = .ok result →
      ∀ clause ∈ result, clauseValid (extend model definitions) clause
  | [], checked, result, previous, accepted => by
    simp only [checkSteps, Except.ok.injEq] at accepted
    subst accepted
    exact previous
  | step :: rest, checked, result, previous, accepted => by
    simp only [checkSteps] at accepted
    cases current : checkStep problem definitions checked step with
    | error error => simp [current, bind, Except.bind] at accepted
    | ok output =>
      simp only [current, bind, Except.bind] at accepted
      apply checkSteps_sound model problem definitions fresh original rest (checked ++ [output]) result ?_ accepted
      intro clause member
      rcases List.mem_append.mp member with old | new
      · exact previous clause old
      · rw [List.mem_singleton] at new
        subst new
        exact checkStep_sound model problem definitions checked step clause fresh original previous current

/-- An accepted split certificate refutes the problem. -/
theorem check_unsat (problem : Problem) (certificate : Certificate)
    (accepted : check problem certificate = .ok ()) : ¬ Satisfiable problem := by
  rintro ⟨D, nonempty, model, original⟩
  haveI := nonempty
  unfold check at accepted
  split at accepted
  · rename_i fresh
    cases checkedRun : checkSteps problem certificate.definitions [] certificate.steps with
    | error error => simp [checkedRun] at accepted
    | ok checked =>
      simp only [checkedRun] at accepted
      split at accepted
      · split at accepted
        · rename_i _ empty
          have valid := checkSteps_sound model problem certificate.definitions fresh
            (problem_extend model fresh original) certificate.steps [] checked (by simp) checkedRun
            [] (List.mem_of_getElem? empty)
          obtain ⟨value⟩ := nonempty
          have impossible := valid (fun _ => value)
          simp [clauseHolds] at impossible
        · cases accepted
      · cases accepted
  · cases accepted

/-! Legacy certificates. -/

def ofOrdered (certificate : Ordered.Certificate) : Certificate :=
  { definitions := [], steps := certificate.steps.map .ordinary, final := certificate.final }

theorem checkSteps_ordinary (problem : Problem) :
    ∀ (steps : List Ordered.Step) (checked : List Clause),
      checkSteps problem [] checked (steps.map .ordinary) =
        (Ordered.checkSteps problem checked steps).mapError .trace
  | [], checked => by simp [checkSteps, Ordered.checkSteps, Except.mapError]
  | step :: rest, checked => by
    simp only [List.map_cons, checkSteps, Ordered.checkSteps, checkStep]
    cases current : Ordered.checkStep problem checked step with
    | error error => simp [Except.mapError, bind, Except.bind]
    | ok output =>
      simp only [Except.mapError, bind, Except.bind]
      exact checkSteps_ordinary problem rest (checked ++ [output])

/-- On a legacy certificate the split checker gives the ordered checker's result. -/
theorem check_ofOrdered (problem : Problem) (certificate : Ordered.Certificate) :
    check problem (ofOrdered certificate) = (Ordered.check problem certificate).mapError .trace := by
  rw [Ordered.check_eq_list]
  have fresh : definitionsFresh problem [] = true := by simp [definitionsFresh]
  unfold check Ordered.checkList ofOrdered
  simp only [fresh, ↓reduceIte, checkSteps_ordinary]
  cases run : Ordered.checkSteps problem [] certificate.steps with
  | error error => simp [Except.mapError, bind, Except.bind]
  | ok checked =>
    simp only [Except.mapError, bind, Except.bind]
    split <;> split <;> simp_all

/-! Dense names, a linear freshness check and the array store. `checkBelow` is the checker the entries run;
    `checkBelow_eq` reduces it to `check` above. -/

/-- The names are `base`, `base + 1`, ... in definition order: no gap and no duplicate. -/
def denseFrom : Nat → List Definition → Bool
  | _, [] => true
  | next, definition :: rest => definition.name == next && denseFrom (next + 1) rest

def literalBelow (base : Nat) (literal : Literal) : Bool :=
  match literal.atom with
  | .predicate atom => decide (atom.pred < base)
  | .equal _ _ => true

def clauseBelow (base : Nat) (clause : Clause) : Bool := clause.all (literalBelow base)

/-- Dense names from `base` and, when there is a definition, every predicate of the problem and of the bodies
    below `base`. One pass over each. -/
def freshBelow (base : Nat) (problem : Problem) (definitions : List Definition) : Bool :=
  denseFrom base definitions &&
    (definitions.isEmpty ||
      (problem.all (clauseBelow base) && definitions.all (fun definition => clauseBelow base definition.body)))

theorem denseFrom_le : ∀ {next : Nat} {definitions : List Definition}, denseFrom next definitions = true →
    ∀ definition ∈ definitions, next ≤ definition.name
  | _, [], _, _, member => by cases member
  | next, head :: rest, dense, definition, member => by
    simp only [denseFrom, Bool.and_eq_true, beq_iff_eq] at dense
    rcases List.mem_cons.mp member with same | later
    · subst same
      omega
    · have := denseFrom_le dense.2 definition later
      omega

theorem below_avoids {base name : Nat} {clause : Clause} (below : clauseBelow base clause = true)
    (above : base ≤ name) : clauseAvoids name clause = true := by
  simp only [clauseBelow, clauseAvoids, List.all_eq_true] at below ⊢
  intro literal member
  have under := below literal member
  unfold literalBelow at under
  unfold literalAvoids
  split
  · rename_i atom shape
    simp only [shape, decide_eq_true_eq] at under
    simp only [bne_iff_ne, ne_eq]
    omega
  · rfl

/-- The linear check implies the freshness that `check` requires. -/
theorem freshBelow_fresh {base : Nat} {problem : Problem} {definitions : List Definition}
    (fresh : freshBelow base problem definitions = true) : definitionsFresh problem definitions = true := by
  simp only [freshBelow, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at fresh
  obtain ⟨dense, rest⟩ := fresh
  rcases rest with empty | ⟨problemBelow, bodiesBelow⟩
  · subst empty
    rfl
  · simp only [definitionsFresh, List.all_eq_true, Bool.and_eq_true]
    intro definition member
    have above := denseFrom_le dense definition member
    exact ⟨fun clause inside => below_avoids (List.all_eq_true.mp problemBelow clause inside) above,
      fun other inside => below_avoids (List.all_eq_true.mp bodiesBelow other inside) above⟩

/-- For dense names the body of `name` is at position `name - next`. -/
theorem bodyOf_dense : ∀ {next : Nat} {definitions : List Definition}, denseFrom next definitions = true →
    ∀ name, bodyOf definitions name =
      if next ≤ name then (definitions.map Definition.body)[name - next]? else none
  | next, [], _, name => by
    unfold bodyOf
    split <;> simp
  | next, head :: rest, dense, name => by
    simp only [denseFrom, Bool.and_eq_true, beq_iff_eq] at dense
    obtain ⟨first, later⟩ := dense
    have tail := bodyOf_dense later name
    unfold bodyOf at tail ⊢
    by_cases same : name = next
    · subst same
      simp [List.find?_cons, first]
    · have differs : (head.name == name) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        omega
      simp only [List.find?_cons, differs, List.map_cons]
      rw [tail]
      by_cases below : next + 1 ≤ name
      · have shifted : name - next = (name - (next + 1)) + 1 := by omega
        simp only [below, ↓reduceIte, show next ≤ name by omega, shifted, List.getElem?_cons_succ]
      · simp only [below, ↓reduceIte, show ¬ next ≤ name by omega]

/-- The body of `name` in the array of bodies of definitions named from `base`. -/
def bodyAt (base : Nat) (bodies : Array Clause) (name : Nat) : Option Clause :=
  if base ≤ name then bodies[name - base]? else none

theorem bodyAt_dense {base : Nat} {definitions : List Definition} (dense : denseFrom base definitions = true) :
    bodyAt base (definitions.map Definition.body).toArray = bodyOf definitions := by
  funext name
  rw [bodyOf_dense dense name]
  unfold bodyAt
  split <;> simp

def partMatchesWith (lookup : Nat → Option Clause) (part : Part) (group : Clause) : Bool :=
  match lookup part.name with
  | none => false
  | some body => if part.positive then decide (renumbered group = body) else complementOf group body

/-- `splitClause` with the bodies read through `lookup`. -/
def splitClauseWith (lookup : Nat → Option Clause) (parent : Clause) (parts : List Part) : Option Clause :=
  let positions := parts.flatMap Part.positions
  let remaining := rest parent positions
  if parts.all (fun part => partMatchesWith lookup part (pick parent part.positions)) &&
      pairwiseDisjoint (parts.map (fun part => pick parent part.positions) ++ [remaining]) &&
      positions.all (· < parent.length) && decide positions.Nodup then
    some (parts.map (fun part => nameLiteral part.name part.positive) ++ remaining)
  else none

theorem splitClauseWith_bodyOf (definitions : List Definition) :
    splitClauseWith (bodyOf definitions) = splitClause definitions := rfl

/-- One step over the array store, with the bodies of definitions named from `base`. -/
def arrayStep (problem : Equality.ArrayStore.Store) (base : Nat) (bodies : Array Clause)
    (checked : Equality.ArrayStore.Store) : Step → Except Error Clause
  | .ordinary step => (Ordered.arrayStep problem checked step).mapError .trace
  | .component name positive claimed =>
    match bodyAt base bodies name with
    | none => .error (.undefined name)
    | some body => claim (componentClause body name positive) claimed .component
  | .split parent parts claimed =>
    match checked[parent]? with
    | none => .error (.trace (.parentIndex parent))
    | some clause => claim (splitClauseWith (bodyAt base bodies) clause parts) claimed .split

theorem arrayStep_eq_list {base : Nat} {definitions : List Definition} (dense : denseFrom base definitions = true)
    (problem checked : Equality.ArrayStore.Store) (step : Step) :
    arrayStep problem base (definitions.map Definition.body).toArray checked step =
      checkStep problem.toList definitions checked.toList step := by
  cases step with
  | ordinary step => simp only [arrayStep, checkStep, Ordered.arrayStep_eq_list]
  | component name positive claimed => simp only [arrayStep, checkStep, bodyAt_dense dense]
  | split parent parts claimed =>
    simp only [arrayStep, checkStep, bodyAt_dense dense, splitClauseWith_bodyOf, Array.getElem?_toList]

def arraySteps (problem : Equality.ArrayStore.Store) (base : Nat) (bodies : Array Clause) :
    Equality.ArrayStore.Store → List Step → Except Error Equality.ArrayStore.Store
  | checked, [] => .ok checked
  | checked, step :: rest => do
    let output ← arrayStep problem base bodies checked step
    arraySteps problem base bodies (checked.push output) rest

theorem arraySteps_eq_list {base : Nat} {definitions : List Definition} (dense : denseFrom base definitions = true)
    (problem checked : Equality.ArrayStore.Store) (steps : List Step) :
    (arraySteps problem base (definitions.map Definition.body).toArray checked steps).map Array.toList =
      checkSteps problem.toList definitions checked.toList steps := by
  induction steps generalizing checked with
  | nil => rfl
  | cons step rest ih =>
    simp only [arraySteps, checkSteps, arrayStep_eq_list dense]
    cases result : checkStep problem.toList definitions checked.toList step with
    | error error => simp [bind, Except.bind, Except.map]
    | ok output =>
      simp only [bind, Except.bind]
      simpa only [Equality.ArrayStore.push_eq_append] using ih (checked.push output)

/-- The checker the entries run: dense names from `base` and the linear freshness check, then the steps over the
    array store and the endpoint guards of `check`. -/
def checkBelow (base : Nat) (problem : Problem) (certificate : Certificate) : Except Error Unit :=
  if freshBelow base problem certificate.definitions then
    match arraySteps problem.toArray base (certificate.definitions.map Definition.body).toArray #[]
        certificate.steps with
    | .error error => .error error
    | .ok checked =>
      if certificate.final + 1 = checked.size then
        if checked[certificate.final]? = some [] then .ok () else .error (.trace .finalNotEmpty)
      else .error (.trace .finalIndex)
  else .error .definitions

/-- `checkBelow` is `check` behind the dense-name and linear freshness check. -/
theorem checkBelow_eq (base : Nat) (problem : Problem) (certificate : Certificate) :
    checkBelow base problem certificate =
      if freshBelow base problem certificate.definitions then check problem certificate else .error .definitions := by
  unfold checkBelow
  split
  · rename_i fresh
    have dense : denseFrom base certificate.definitions = true := by
      simp only [freshBelow, Bool.and_eq_true] at fresh
      exact fresh.1
    have same := arraySteps_eq_list dense problem.toArray #[] certificate.steps
    simp only [List.toList_toArray, Array.toList_empty] at same
    unfold check
    simp only [freshBelow_fresh fresh, ↓reduceIte]
    cases result : arraySteps problem.toArray base (certificate.definitions.map Definition.body).toArray #[]
        certificate.steps with
    | error error =>
      simp only [result, Except.map] at same
      simp only [← same]
    | ok checked =>
      simp only [result, Except.map] at same
      simp only [← same, Array.length_toList, Array.getElem?_toList]
  · rfl

/-- An accepted certificate refutes the problem. -/
theorem checkBelow_unsat (base : Nat) (problem : Problem) (certificate : Certificate)
    (accepted : checkBelow base problem certificate = .ok ()) : ¬ Satisfiable problem := by
  rw [checkBelow_eq] at accepted
  split at accepted
  · exact check_unsat problem certificate accepted
  · cases accepted

/-- On a legacy certificate `checkBelow` gives the ordered checker's result. -/
theorem checkBelow_ofOrdered (base : Nat) (problem : Problem) (certificate : Ordered.Certificate) :
    checkBelow base problem (ofOrdered certificate) = (Ordered.check problem certificate).mapError .trace := by
  have fresh : freshBelow base problem (ofOrdered certificate).definitions = true := by
    simp [freshBelow, ofOrdered, denseFrom]
  rw [checkBelow_eq, fresh]
  exact check_ofOrdered problem certificate

end Fang.Equality.Split
