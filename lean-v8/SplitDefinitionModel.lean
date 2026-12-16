/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The definition rows of a split document extend every source model. `extended` reads each defined spelling as
   the universal closure of its body in the given model and keeps every function and every other predicate
   spelling. `definitions_extend` states that every definition row holds in the extension, while the group
   formula and every source formula that avoids the defined spellings keep their truth value. `derivation_valid`
   states that every checked clause then holds in the extension whenever the group formula holds in the model, so
   a model of the group row and the empty final clause cannot both exist (`group_refuted`). `defined_fresh` reads
   the export checks: no defined spelling is an original predicate name. -/
import SplitDocumentRows
import ExpandedSap
import NamedNames

namespace Fang.QuantifiedEqualityTstp.SplitExtension
open Fang.TstpText

/-! The extension. -/

/-- The printed spelling of predicate `key`. -/
def spelling (names : Body.Names) (key : Nat) : String := Frontend.tableName names.predicates key

/-- The spellings of the defined names. -/
def definedSpellings (names : Body.Names) (definitions : List Equality.Split.Definition) : List String :=
  definitions.map fun definition => spelling names definition.name

/-- The predicates of the extension: the closure of the body for a defined spelling, the model's reading
    otherwise. -/
def extendedPredicate (names : Body.Names) (definitions : List Equality.Split.Definition) {D : Type}
    (model : Source.Interpretation D) (symbol : String) (arguments : List D) : Prop :=
  match definitions.find? (fun definition => spelling names definition.name == symbol) with
  | some definition => Equality.clauseValid (tableModel names.view model) definition.body
  | none => model.predicate symbol arguments

/-- A defined spelling reads as the universal closure of its body in `model`; every function and every other
    predicate spelling keeps its meaning. -/
def extended (names : Body.Names) (definitions : List Equality.Split.Definition) {D : Type}
    (model : Source.Interpretation D) : Source.Interpretation D :=
  ⟨model.function, extendedPredicate names definitions model⟩

/-- What the documents check about the names: one table entry per prepared predicate and per definition,
    pairwise distinct spellings, and definitions named densely after the prepared predicates. -/
structure Fits (names : Body.Names) (base : Nat) (definitions : List Equality.Split.Definition) : Prop where
  length : names.predicates.length = base + definitions.length
  distinct : (names.predicates.map Frontend.Symbol.name).Nodup
  dense : Equality.Split.denseFrom base definitions = true

theorem dense_bounds : ∀ {next : Nat} {definitions : List Equality.Split.Definition},
    Equality.Split.denseFrom next definitions = true →
      ∀ definition ∈ definitions, next ≤ definition.name ∧ definition.name < next + definitions.length
  | _, [], _, _, member => by cases member
  | next, head :: rest, dense, definition, member => by
    simp only [Equality.Split.denseFrom, Bool.and_eq_true, beq_iff_eq] at dense
    obtain ⟨first, later⟩ := dense
    rcases List.mem_cons.mp member with same | inside
    · subst same
      simp only [List.length_cons]
      omega
    · have bounds := dense_bounds later definition inside
      simp only [List.length_cons]
      omega

theorem dense_unique : ∀ {next : Nat} {definitions : List Equality.Split.Definition},
    Equality.Split.denseFrom next definitions = true →
      ∀ first ∈ definitions, ∀ second ∈ definitions, first.name = second.name → first = second
  | _, [], _, _, member, _, _, _ => by cases member
  | next, head :: rest, dense, first, firstMember, second, secondMember, same => by
    simp only [Equality.Split.denseFrom, Bool.and_eq_true, beq_iff_eq] at dense
    obtain ⟨headName, later⟩ := dense
    rcases List.mem_cons.mp firstMember with firstHead | firstInside <;>
      rcases List.mem_cons.mp secondMember with secondHead | secondInside
    · rw [firstHead, secondHead]
    · have bounds := dense_bounds later second secondInside
      rw [firstHead] at same
      omega
    · have bounds := dense_bounds later first firstInside
      rw [secondHead] at same
      omega
    · exact dense_unique later first firstInside second secondInside same

theorem Fits.inside {names : Body.Names} {base : Nat} {definitions : List Equality.Split.Definition}
    (fits : Fits names base definitions) {definition : Equality.Split.Definition} (member : definition ∈ definitions) :
    base ≤ definition.name ∧ definition.name < names.predicates.length := by
  have bounds := dense_bounds fits.dense definition member
  rw [fits.length]
  exact bounds

theorem spelling_at {names : Body.Names} {key : Nat} (inside : key < names.predicates.length) :
    spelling names key = (names.predicates[key]'inside).name := by
  simp [spelling, Frontend.tableName, List.getElem?_eq_getElem inside]

theorem spelling_injective {names : Body.Names} (distinct : (names.predicates.map Frontend.Symbol.name).Nodup)
    {first second : Nat} (firstInside : first < names.predicates.length)
    (secondInside : second < names.predicates.length) (same : spelling names first = spelling names second) :
    first = second := by
  rw [spelling_at firstInside, spelling_at secondInside] at same
  have firstMapped : first < (names.predicates.map Frontend.Symbol.name).length := by simpa using firstInside
  have secondMapped : second < (names.predicates.map Frontend.Symbol.name).length := by simpa using secondInside
  exact (List.Nodup.getElem_inj (hi := firstMapped) (hj := secondMapped) distinct).mp (by simpa using same)

/-- A spelling that is not defined keeps its meaning. -/
theorem extended_other {names : Body.Names} {definitions : List Equality.Split.Definition} {D : Type}
    (model : Source.Interpretation D) {symbol : String} (absent : symbol ∉ definedSpellings names definitions)
    (arguments : List D) :
    (extended names definitions model).predicate symbol arguments = model.predicate symbol arguments := by
  have missing : definitions.find? (fun definition => spelling names definition.name == symbol) = none := by
    rw [List.find?_eq_none]
    intro definition member same
    exact absent (List.mem_map.mpr ⟨definition, member, by simpa using same⟩)
  show extendedPredicate names definitions model symbol arguments = model.predicate symbol arguments
  unfold extendedPredicate
  rw [missing]

/-- A defined spelling reads as the closure of its own body. -/
theorem extended_defined {names : Body.Names} {base : Nat} {definitions : List Equality.Split.Definition}
    (fits : Fits names base definitions) {D : Type} (model : Source.Interpretation D)
    {definition : Equality.Split.Definition} (member : definition ∈ definitions) (arguments : List D) :
    (extended names definitions model).predicate (spelling names definition.name) arguments =
      Equality.clauseValid (tableModel names.view model) definition.body := by
  have found : definitions.find? (fun other => spelling names other.name == spelling names definition.name) =
      some definition := by
    cases search : definitions.find? (fun other => spelling names other.name == spelling names definition.name) with
    | none =>
      rw [List.find?_eq_none] at search
      exact absurd (by simp) (search definition member)
    | some other =>
      have otherMember := List.mem_of_find?_eq_some search
      have same := List.find?_some search
      simp only [beq_iff_eq] at same
      have sameName := spelling_injective fits.distinct (fits.inside otherMember).2 (fits.inside member).2 same
      rw [dense_unique fits.dense other otherMember definition member sameName]
  show extendedPredicate names definitions model (spelling names definition.name) arguments = _
  unfold extendedPredicate
  rw [found]

/-- Below the defined names the table reading does not change. -/
theorem extended_below {names : Body.Names} {base : Nat} {definitions : List Equality.Split.Definition}
    (fits : Fits names base definitions) {D : Type} (model : Source.Interpretation D) {key : Nat}
    (below : key < base) (arguments : List D) :
    (tableModel names.view (extended names definitions model)).predicate key arguments ↔
      (tableModel names.view model).predicate key arguments := by
  show (extended names definitions model).predicate (spelling names key) arguments ↔
    model.predicate (spelling names key) arguments
  rw [extended_other model ?_ arguments]
  intro defined
  obtain ⟨definition, member, same⟩ := List.mem_map.mp defined
  have bounds := fits.inside member
  have equal := spelling_injective fits.distinct bounds.2 (show key < names.predicates.length by omega) same
  omega

/-- A clause well formed over the prepared tables has the same truth value in both readings. -/
theorem extended_clause {names : Body.Names} {definitions : List Equality.Split.Definition}
    {functions predicates : List Nat} (fits : Fits names predicates.length definitions) {D : Type}
    (model : Source.Interpretation D) {clause : Equality.Clause}
    (wellFormed : EqualityCertificateInput.clauseWellFormed functions predicates clause = true) :
    Equality.clauseValid (tableModel names.view (extended names definitions model)) clause ↔
      Equality.clauseValid (tableModel names.view model) clause :=
  Expanded.clause_agree (M := tableModel names.view (extended names definitions model))
    (N := tableModel names.view model) functions predicates (fun _ _ _ => rfl)
    (fun index arguments found => by
      have inside : index < predicates.length := by
        by_contra outside
        rw [List.getElem?_eq_none (by omega)] at found
        cases found
      exact extended_below fits model inside arguments)
    wellFormed

theorem extended_models {names : Body.Names} {definitions : List Equality.Split.Definition}
    {functions predicates : List Nat} (fits : Fits names predicates.length definitions) {D : Type}
    (model : Source.Interpretation D) {problem : Equality.Problem}
    (wellFormed : problem.all (EqualityCertificateInput.clauseWellFormed functions predicates) = true) :
    Equality.models (tableModel names.view (extended names definitions model)) problem ↔
      Equality.models (tableModel names.view model) problem := by
  constructor
  · intro holds clause member
    exact (extended_clause fits model (List.all_eq_true.mp wellFormed clause member)).mp (holds clause member)
  · intro holds clause member
    exact (extended_clause fits model (List.all_eq_true.mp wellFormed clause member)).mpr (holds clause member)

/-- In the table reading of the extension, every defined name means the closure of its body. -/
theorem extended_definition {names : Body.Names} {definitions : List Equality.Split.Definition}
    {functions predicates : List Nat} (fits : Fits names predicates.length definitions)
    (bodies : definitions.all
      (fun definition => EqualityCertificateInput.clauseWellFormed functions predicates definition.body) = true)
    {D : Type} (model : Source.Interpretation D) {definition : Equality.Split.Definition}
    (member : definition ∈ definitions) :
    (tableModel names.view (extended names definitions model)).predicate definition.name [] ↔
      Equality.clauseValid (tableModel names.view (extended names definitions model)) definition.body := by
  rw [extended_clause fits model (List.all_eq_true.mp bodies definition member)]
  show (extended names definitions model).predicate (spelling names definition.name) [] ↔ _
  rw [extended_defined fits model member []]

/-! Source formulas. -/

theorem term_extended (names : Body.Names) (definitions : List Equality.Split.Definition) {D : Type}
    (model : Source.Interpretation D) (valuation : String → D) :
    ∀ term : Source.Term, term.eval (extended names definitions model) valuation = term.eval model valuation
  | .var _ => by simp only [Source.Term.eval]
  | .app symbol arguments => by
    simp only [Source.Term.eval]
    show model.function symbol (arguments.map (Source.Term.eval (extended names definitions model) valuation)) =
      model.function symbol (arguments.map (Source.Term.eval model valuation))
    congr 1
    apply List.map_congr_left
    intro term _
    exact term_extended names definitions model valuation term

/-- A source formula whose predicate spellings avoid the defined ones keeps its truth value. -/
theorem formula_extended (names : Body.Names) (definitions : List Equality.Split.Definition) {D : Type}
    (model : Source.Interpretation D) :
    ∀ formula : TptpCandidate.FullFof.Formula,
      (∀ symbol ∈ formula.predicates, symbol.1 ∉ definedSpellings names definitions) →
      ∀ valuation, formula.Holds (extended names definitions model) valuation ↔ formula.Holds model valuation
  | .atom symbol arguments, avoids, valuation => by
    have absent : symbol ∉ definedSpellings names definitions :=
      avoids (symbol, arguments.length) (by simp [TptpCandidate.FullFof.Formula.predicates])
    have values : arguments.map (Source.Term.eval (extended names definitions model) valuation) =
        arguments.map (Source.Term.eval model valuation) :=
      List.map_congr_left fun term _ => term_extended names definitions model valuation term
    simp only [TptpCandidate.FullFof.Formula.Holds, values]
    rw [extended_other model absent]
  | .equal left right, _, valuation => by
    simp only [TptpCandidate.FullFof.Formula.Holds, term_extended]
  | .truth, _, _ => Iff.rfl
  | .falsity, _, _ => Iff.rfl
  | .neg body, avoids, valuation => by
    simp only [TptpCandidate.FullFof.Formula.Holds]
    exact not_congr (formula_extended names definitions model body
      (by simpa [TptpCandidate.FullFof.Formula.predicates] using avoids) valuation)
  | .pair operator left right, avoids, valuation => by
    have leftSame := formula_extended names definitions model left
      (fun symbol member => avoids symbol (by simp [TptpCandidate.FullFof.Formula.predicates, member])) valuation
    have rightSame := formula_extended names definitions model right
      (fun symbol member => avoids symbol (by simp [TptpCandidate.FullFof.Formula.predicates, member])) valuation
    simp only [TptpCandidate.FullFof.Formula.Holds]
    rw [propext leftSame, propext rightSame]
  | .all binder body, avoids, valuation => by
    simp only [TptpCandidate.FullFof.Formula.Holds]
    exact forall_congr' fun value => formula_extended names definitions model body
      (by simpa [TptpCandidate.FullFof.Formula.predicates] using avoids) _
  | .ex binder body, avoids, valuation => by
    simp only [TptpCandidate.FullFof.Formula.Holds]
    exact exists_congr fun value => formula_extended names definitions model body
      (by simpa [TptpCandidate.FullFof.Formula.predicates] using avoids) _

/-! The extension theorem. -/

/-- Every source model extends to one of the definition rows: the extension has the same functions and the same
    predicates on every spelling other than the defined ones, every definition row holds in it, and the group
    formula and every source formula that avoids the defined spellings keep their truth value. -/
theorem definitions_extend {names : Body.Names} {definitions : List Equality.Split.Definition}
    {problem : Equality.Problem} {functions predicates : List Nat}
    (fits : Fits names predicates.length definitions)
    (problemWellFormed : problem.all (EqualityCertificateInput.clauseWellFormed functions predicates) = true)
    (bodiesWellFormed : definitions.all
      (fun definition => EqualityCertificateInput.clauseWellFormed functions predicates definition.body) = true)
    {D : Type} [Nonempty D] (model : Source.Interpretation D) :
    (extended names definitions model).function = model.function ∧
      (∀ symbol arguments, symbol ∉ definedSpellings names definitions →
        (extended names definitions model).predicate symbol arguments = model.predicate symbol arguments) ∧
      (∀ definition ∈ definitions, ∀ formula, SplitRows.definitionFormula names definition = .ok formula →
        ∀ valuation, formula.Holds (extended names definitions model) valuation) ∧
      (∀ formula, Group.groupFormula names problem = .ok formula →
        ((∀ valuation, formula.Holds (extended names definitions model) valuation) ↔
          ∀ valuation, formula.Holds model valuation)) ∧
      (∀ formula : TptpCandidate.FullFof.Formula,
        (∀ symbol ∈ formula.predicates, symbol.1 ∉ definedSpellings names definitions) →
        ∀ valuation, formula.Holds (extended names definitions model) valuation ↔ formula.Holds model valuation) := by
  refine ⟨rfl, fun symbol arguments absent => extended_other model absent arguments, ?_, ?_,
    formula_extended names definitions model⟩
  · intro definition member formula built
    exact ((SplitRows.definitionFormula_spec built).2.2 (extended names definitions model)).mpr
      (extended_definition fits bodiesWellFormed model member)
  · intro formula built
    rw [(Group.groupFormula_spec built).2.2, (Group.groupFormula_spec built).2.2]
    exact extended_models fits model problemWellFormed

/-! The derivation. -/

/-- Every checked clause holds in a model of the problem in which every defined name means the closure of its
    body. -/
theorem steps_valid {D : Type} [Nonempty D] (model : Fang.Interpretation D) {problem : Equality.Problem}
    {definitions : List Equality.Split.Definition} (problemHolds : Equality.models model problem)
    (definitionsHold : ∀ definition ∈ definitions,
      (model.predicate definition.name [] ↔ Equality.clauseValid model definition.body)) :
    ∀ (steps : List Equality.Split.Step) (checked result : List Equality.Clause),
      (∀ clause ∈ checked, Equality.clauseValid model clause) →
      Equality.Split.checkSteps problem definitions checked steps = .ok result →
      ∀ clause ∈ result, Equality.clauseValid model clause
  | [], checked, result, previous, accepted => by
    simp only [Equality.Split.checkSteps, Except.ok.injEq] at accepted
    subst accepted
    exact previous
  | step :: rest, checked, result, previous, accepted => by
    simp only [Equality.Split.checkSteps] at accepted
    cases current : Equality.Split.checkStep problem definitions checked step with
    | error error => simp [current, bind, Except.bind] at accepted
    | ok output =>
      simp only [current, bind, Except.bind] at accepted
      apply steps_valid model problemHolds definitionsHold rest (checked ++ [output]) result ?_ accepted
      intro clause member
      rcases List.mem_append.mp member with old | new
      · exact previous clause old
      · rw [List.mem_singleton] at new
        subst new
        exact SplitRows.step_row_local model current
          (fun _ _ row found => previous row (List.mem_of_getElem? found)) definitionsHold
          (fun _ _ => problemHolds)

/-- When the group formula holds in a source model, every checked clause holds in its extension. -/
theorem derivation_valid {names : Body.Names} {definitions : List Equality.Split.Definition}
    {problem : Equality.Problem} {functions predicates : List Nat}
    (fits : Fits names predicates.length definitions)
    (problemWellFormed : problem.all (EqualityCertificateInput.clauseWellFormed functions predicates) = true)
    (bodiesWellFormed : definitions.all
      (fun definition => EqualityCertificateInput.clauseWellFormed functions predicates definition.body) = true)
    {steps : List Equality.Split.Step} {clauses : List Equality.Clause}
    (checked : Equality.Split.checkSteps problem definitions [] steps = .ok clauses)
    {formula : NamedQuantifiedEquality.Formula} (built : Group.groupFormula names problem = .ok formula)
    {D : Type} [Nonempty D] (model : Source.Interpretation D) (group : ∀ valuation, formula.Holds model valuation) :
    ∀ clause ∈ clauses, Equality.clauseValid (tableModel names.view (extended names definitions model)) clause := by
  have problemHolds : Equality.models (tableModel names.view (extended names definitions model)) problem :=
    (extended_models fits model problemWellFormed).mpr ((Group.groupFormula_spec built).2.2 model |>.mp group)
  exact steps_valid _ problemHolds (fun definition member => extended_definition fits bodiesWellFormed model member)
    steps [] clauses (by simp) checked

/-- The group row has no model when the checked clauses end in the empty clause. -/
theorem group_refuted {names : Body.Names} {definitions : List Equality.Split.Definition}
    {problem : Equality.Problem} {functions predicates : List Nat}
    (fits : Fits names predicates.length definitions)
    (problemWellFormed : problem.all (EqualityCertificateInput.clauseWellFormed functions predicates) = true)
    (bodiesWellFormed : definitions.all
      (fun definition => EqualityCertificateInput.clauseWellFormed functions predicates definition.body) = true)
    {steps : List Equality.Split.Step} {clauses : List Equality.Clause}
    (checked : Equality.Split.checkSteps problem definitions [] steps = .ok clauses) {final : Nat}
    (empty : clauses[final]? = some [])
    {formula : NamedQuantifiedEquality.Formula} (built : Group.groupFormula names problem = .ok formula) :
    ¬ ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation := by
  rintro ⟨D, nonempty, model, group⟩
  have valid := derivation_valid fits problemWellFormed bodiesWellFormed checked built model group []
    (List.mem_of_getElem? empty)
  obtain ⟨value⟩ := nonempty
  obtain ⟨_, member, _⟩ := valid (fun _ => value)
  cases member

/-! Printed rows. -/

/-- The printed form of `SplitRows.step_row_local`: in a source model where the printed parent rows, every
    definition row and, for an input step, the group row hold, the printed clause of a checked step holds. -/
theorem step_row_printed {D : Type} [Nonempty D] (model : Source.Interpretation D) {names : Body.Names}
    {problem : Equality.Problem} {definitions : List Equality.Split.Definition} {checked : List Equality.Clause}
    {step : Equality.Split.Step} {clause : Equality.Clause}
    (accepted : Equality.Split.checkStep problem definitions checked step = .ok clause)
    {named : List EqualitySource.Literal} (same : Body.NamedClause names clause named) (label : String)
    (parents : ∀ parent ∈ SplitRows.stepParents step, ∀ row, checked[parent]? = some row →
      ∃ parentNamed, Body.NamedClause names row parentNamed ∧ (EqualitySource.Clause.mk "" parentNamed).Valid model)
    (definitionRows : ∀ definition ∈ definitions, ∃ formula, SplitRows.definitionFormula names definition = .ok formula ∧
      ∀ valuation, formula.Holds model valuation)
    (group : ∀ index, step = .ordinary (.input index) → ∃ formula, Group.groupFormula names problem = .ok formula ∧
      ∀ valuation, formula.Holds model valuation) :
    (EqualitySource.Clause.mk label named).Valid model := by
  rw [Group.namedClause_valid_iff same model label]
  apply SplitRows.step_row_local (tableModel names.view model) accepted
  · intro parent member row found
    obtain ⟨parentNamed, parentSame, valid⟩ := parents parent member row found
    exact (Group.namedClause_valid_iff parentSame model "").mp valid
  · intro definition member
    obtain ⟨formula, built, holds⟩ := definitionRows definition member
    exact ((SplitRows.definitionFormula_spec built).2.2 model).mp holds
  · intro index isInput
    obtain ⟨formula, built, holds⟩ := group index isInput
    exact ((Group.groupFormula_spec built).2.2 model).mp holds

/-- What the extension gives for a printed split document whose source and negated rows read as `sources` and
    whose group row reads as `group`: the same functions, the same predicates on every spelling other than the
    defined ones, every definition row, the group row and every source row with their truth value, and, when the
    group row holds in the model, every printed rendering of a checked clause. -/
structure Extends (names : Body.Names) (definitions : List Equality.Split.Definition)
    (clauses : List Equality.Clause) (sources : List TptpCandidate.FullFof.Formula)
    (group : NamedQuantifiedEquality.Formula) {D : Type} (model extension : Source.Interpretation D) : Prop where
  functions : extension.function = model.function
  predicates : ∀ symbol arguments, symbol ∉ definedSpellings names definitions →
    extension.predicate symbol arguments = model.predicate symbol arguments
  definitionRows : ∀ definition ∈ definitions, ∀ formula, SplitRows.definitionFormula names definition = .ok formula →
    ∀ valuation, formula.Holds extension valuation
  groupRow : (∀ valuation, group.Holds extension valuation) ↔ ∀ valuation, group.Holds model valuation
  sourceRows : ∀ source ∈ sources, ∀ valuation, source.Holds extension valuation ↔ source.Holds model valuation
  stepRows : (∀ valuation, group.Holds model valuation) → ∀ clause ∈ clauses, ∀ named,
    Body.NamedClause names clause named → ∀ label, (EqualitySource.Clause.mk label named).Valid extension

theorem extends_of {names : Body.Names} {definitions : List Equality.Split.Definition}
    {problem : Equality.Problem} {functions predicates : List Nat}
    (fits : Fits names predicates.length definitions)
    (problemWellFormed : problem.all (EqualityCertificateInput.clauseWellFormed functions predicates) = true)
    (bodiesWellFormed : definitions.all
      (fun definition => EqualityCertificateInput.clauseWellFormed functions predicates definition.body) = true)
    {steps : List Equality.Split.Step} {clauses : List Equality.Clause}
    (checked : Equality.Split.checkSteps problem definitions [] steps = .ok clauses)
    {group : NamedQuantifiedEquality.Formula} (built : Group.groupFormula names problem = .ok group)
    {sources : List TptpCandidate.FullFof.Formula}
    (avoid : ∀ source ∈ sources, ∀ symbol ∈ source.predicates, symbol.1 ∉ definedSpellings names definitions)
    {D : Type} [Nonempty D] (model : Source.Interpretation D) :
    Extends names definitions clauses sources group model (extended names definitions model) := by
  obtain ⟨functions, predicates, rows, groupSame, formulas⟩ :=
    definitions_extend fits problemWellFormed bodiesWellFormed model
  exact ⟨functions, predicates, rows, groupSame group built,
    fun source member => formulas source (avoid source member),
    fun holds clause member named same label => (Group.namedClause_valid_iff same _ label).mpr
      (derivation_valid fits problemWellFormed bodiesWellFormed checked built model holds clause member)⟩

/-! The export checks. -/

theorem fits_of_checked {originalFunctions originalPredicates : List (String × Nat)}
    {problem : Equality.Problem} {functionArities predicateArities : List Nat} {names : Body.Names}
    {definitions : List Equality.Split.Definition}
    (checked : NamedExport.Checked originalFunctions originalPredicates
      ⟨problem, functionArities, predicateArities ++ List.replicate definitions.length 0⟩ names)
    (distinct : (names.predicates.map Frontend.Symbol.name).Nodup)
    (dense : Equality.Split.denseFrom predicateArities.length definitions = true) :
    Fits names predicateArities.length definitions := by
  have lengths := congrArg List.length checked.predicateArities
  simp only [List.length_map, List.length_append, List.length_replicate] at lengths
  exact ⟨lengths, distinct, dense⟩

/-- No defined spelling is an original predicate name, when the defined names lie after the original table. -/
theorem defined_fresh {originalFunctions originalPredicates : List (String × Nat)}
    {prepared : FangQuantifiedEqualityReplay.Prepared} {names : Body.Names} {base : Nat}
    {definitions : List Equality.Split.Definition}
    (checked : NamedExport.Checked originalFunctions originalPredicates prepared names)
    (fits : Fits names base definitions) (above : originalPredicates.length ≤ base) :
    ∀ symbol ∈ definedSpellings names definitions, symbol ∉ originalPredicates.map Prod.fst := by
  intro symbol defined original
  obtain ⟨definition, member, same⟩ := List.mem_map.mp defined
  obtain ⟨lower, inside⟩ := fits.inside member
  obtain ⟨extra, split⟩ := QuantifiedTstp.Tables.prefix_append checked.predicatePrefix
  have symbolsLength : (Naming.symbols originalPredicates).length = originalPredicates.length := by
    simp [Naming.symbols]
  have dropped : names.predicates.drop originalPredicates.length = extra := by
    rw [split, ← symbolsLength]
    exact Naming.drop_prefix _ _
  have fresh := (Naming.fresh_spec checked.freshNames).2 symbol (by
    rw [List.map_append, List.mem_append]
    refine Or.inr ?_
    rw [dropped, ← same, spelling_at inside]
    have extraInside : definition.name - originalPredicates.length < extra.length := by
      have total := congrArg List.length split
      simp only [List.length_append, symbolsLength] at total
      omega
    have entry : names.predicates[definition.name]'inside = extra[definition.name - originalPredicates.length] := by
      simp only [split]
      rw [List.getElem_append_right (by simpa [symbolsLength] using (show originalPredicates.length ≤ definition.name by omega))]
      simp [symbolsLength]
    rw [entry]
    exact List.mem_map.mpr ⟨_, List.getElem_mem extraInside, rfl⟩)
  exact fresh (List.mem_append.mpr (Or.inr original))

/-- A source formula whose predicates lie in the original table avoids every defined spelling. -/
theorem covered_avoids {originalFunctions originalPredicates : List (String × Nat)}
    {prepared : FangQuantifiedEqualityReplay.Prepared} {names : Body.Names} {base : Nat}
    {definitions : List Equality.Split.Definition}
    (checked : NamedExport.Checked originalFunctions originalPredicates prepared names)
    (fits : Fits names base definitions) (above : originalPredicates.length ≤ base)
    {formula : TptpCandidate.FullFof.Formula} (covered : ∀ symbol ∈ formula.predicates, symbol ∈ originalPredicates) :
    ∀ symbol ∈ formula.predicates, symbol.1 ∉ definedSpellings names definitions := by
  intro symbol member defined
  exact defined_fresh checked fits above symbol.1 defined (List.mem_map.mpr ⟨symbol, covered symbol member, rfl⟩)

/-- Every predicate of a declaration lies in the predicate table of its declarations. -/
theorem table_covers {declarations : List TptpCandidate.FullFof.Declaration}
    {declaration : TptpCandidate.FullFof.Declaration} (member : declaration ∈ declarations) :
    ∀ symbol ∈ declaration.body.formula.predicates,
      symbol ∈ TptpCandidate.FullFof.predicateTable (TptpCandidate.FullFof.source declarations) := by
  intro symbol present
  exact (TptpCandidate.Arity.collect_mem [] _ _).mpr (Or.inr (List.mem_flatMap.mpr
    ⟨declaration.body.formula, List.mem_map.mpr ⟨declaration, member, rfl⟩, present⟩))

end Fang.QuantifiedEqualityTstp.SplitExtension
