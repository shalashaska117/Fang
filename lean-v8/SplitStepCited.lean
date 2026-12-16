/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Local soundness of a checked step from the definitions it cites only, as version-8 `goal_row_local` assumes only
   the rows a step cites. A component step cites the definition of its name and a split step the definitions of
   its parts' names, which are the definition rows its printed row cites (`SplitRows.componentRow`,
   `SplitRows.splitRow`); an ordinary step cites none. `step_row_cited` is `SplitRows.step_row_local` with that
   hypothesis, and `step_row_printed_cited` is its form for printed rows in a source model. -/
import SplitDefinitionModel

namespace Fang.QuantifiedEqualityTstp.SplitExtension
open Fang.TstpText Fang.Equality

/-- The names whose definitions a step cites. -/
def citedNames : Split.Step → List Nat
  | .ordinary _ => []
  | .component key _ _ => [key]
  | .split _ parts _ => parts.map Split.Part.name

/-- The clause of a checked step holds in any numeric interpretation of the extended signature in which its parent
    clauses hold, every name the step cites means the closure of its body and, for an input step, the prepared
    problem holds. -/
theorem step_row_cited {D : Type} [Nonempty D] (model : Fang.Interpretation D) {problem : Equality.Problem}
    {definitions : List Split.Definition} {checked : List Equality.Clause} {step : Split.Step}
    {clause : Equality.Clause} (accepted : Split.checkStep problem definitions checked step = .ok clause)
    (parents : ∀ parent ∈ SplitRows.stepParents step, ∀ row, checked[parent]? = some row →
      Equality.clauseValid model row)
    (cited : ∀ definition ∈ definitions, definition.name ∈ citedNames step →
      (model.predicate definition.name [] ↔ Equality.clauseValid model definition.body))
    (group : ∀ index, step = .ordinary (.input index) → Equality.models model problem) :
    Equality.clauseValid model clause := by
  cases step with
  | ordinary step =>
    simp only [Split.checkStep] at accepted
    cases ordered : Ordered.checkStep problem checked step with
    | error error => simp [ordered, Except.mapError] at accepted
    | ok output =>
      simp only [ordered, Except.mapError, Except.ok.injEq] at accepted
      subst accepted
      exact Local.step_local ordered model
        (fun parent member row found => parents parent (by simpa [SplitRows.stepParents] using member) row found)
        (fun index isInput row found => group index (by rw [isInput]) row (List.mem_of_getElem? found))
  | component key positive claimed =>
    simp only [Split.checkStep] at accepted
    cases found : Split.bodyOf definitions key with
    | none => simp [found] at accepted
    | some body =>
      simp only [found] at accepted
      obtain ⟨definition, member, named, same⟩ := SplitRows.bodyOf_named found
      have meaning := cited definition member (by simp [citedNames, named])
      rw [named, same] at meaning
      exact SplitRows.component_valid_of_iff model meaning (Split.claim_exact accepted)
  | split parent parts claimed =>
    simp only [Split.checkStep] at accepted
    cases found : checked[parent]? with
    | none => simp [found] at accepted
    | some row =>
      simp only [found] at accepted
      rw [← Split.splitClauseWith_bodyOf] at accepted
      refine SplitRows.split_valid_of_iff model ?_ (parents parent (by simp [SplitRows.stepParents]) row found)
        (Split.claim_exact accepted)
      intro part partMember body bodyFound
      obtain ⟨definition, member, named, same⟩ := SplitRows.bodyOf_named bodyFound
      have meaning := cited definition member (by
        rw [named]
        exact List.mem_map_of_mem partMember)
      rw [named, same] at meaning
      exact meaning

/-- The printed form of `step_row_cited`: in a source model where the printed parent rows, the definition rows the
    step cites and, for an input step, the group row hold, the printed clause of a checked step holds. -/
theorem step_row_printed_cited {D : Type} [Nonempty D] (model : Source.Interpretation D) {names : Body.Names}
    {problem : Equality.Problem} {definitions : List Split.Definition} {checked : List Equality.Clause}
    {step : Split.Step} {clause : Equality.Clause}
    (accepted : Split.checkStep problem definitions checked step = .ok clause)
    {named : List EqualitySource.Literal} (same : Body.NamedClause names clause named) (label : String)
    (parents : ∀ parent ∈ SplitRows.stepParents step, ∀ row, checked[parent]? = some row →
      ∃ parentNamed, Body.NamedClause names row parentNamed ∧ (EqualitySource.Clause.mk "" parentNamed).Valid model)
    (definitionRows : ∀ definition ∈ definitions, definition.name ∈ citedNames step →
      ∃ formula, SplitRows.definitionFormula names definition = .ok formula ∧ ∀ valuation, formula.Holds model valuation)
    (group : ∀ index, step = .ordinary (.input index) → ∃ formula, Group.groupFormula names problem = .ok formula ∧
      ∀ valuation, formula.Holds model valuation) :
    (EqualitySource.Clause.mk label named).Valid model := by
  rw [Group.namedClause_valid_iff same model label]
  apply step_row_cited (tableModel names.view model) accepted
  · intro parent member row found
    obtain ⟨parentNamed, parentSame, valid⟩ := parents parent member row found
    exact (Group.namedClause_valid_iff parentSame model "").mp valid
  · intro definition member citedName
    obtain ⟨formula, built, holds⟩ := definitionRows definition member citedName
    exact ((SplitRows.definitionFormula_spec built).2.2 model).mp holds
  · intro index isInput
    obtain ⟨formula, built, holds⟩ := group index isInput
    exact ((Group.groupFormula_spec built).2.2 model).mp holds

end Fang.QuantifiedEqualityTstp.SplitExtension
