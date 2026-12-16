/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   More steps change nothing for the checker of `ModelSteps`: a check that finishes within some steps finishes with
   any more, with the same result and the extra steps left (`checkSteps_more`). And the certificate parser of
   `ModelCertificate` does not read the step budget (`readCertificate_work`). The entries of `ModelFastEntries` use
   both to run the old check with the steps the new one left. -/
import ModelCompact

namespace Fang.TptpCandidate.FullFof.Model.Fast

open Fang.TptpCandidate.FullFof.Model
open NamedQuantified (update)

/-! Monotonicity in the steps. -/

theorem allSteps_more {α : Type} {test : α → Nat → Option (Bool × Nat)}
    (each : ∀ value fuel extra result rest, test value fuel = some (result, rest) →
      test value (fuel + extra) = some (result, rest + extra)) :
    ∀ (values : List α) (fuel extra : Nat) (result : Bool) (rest : Nat),
      allSteps test values fuel = some (result, rest) →
        allSteps test values (fuel + extra) = some (result, rest + extra)
  | [], fuel, extra, result, rest, done => by
    simp only [allSteps, Option.some.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, rfl⟩ := done
    rfl
  | value :: values, fuel, extra, result, rest, done => by
    simp only [allSteps] at done ⊢
    cases found : test value fuel with
    | none => simp [found] at done
    | some pair =>
      obtain ⟨one, left⟩ := pair
      rw [each value fuel extra one left found]
      rw [found] at done
      cases one with
      | false =>
        simp only [Option.some.injEq, Prod.mk.injEq] at done ⊢
        obtain ⟨rfl, rfl⟩ := done
        exact ⟨rfl, rfl⟩
      | true => exact allSteps_more each values left extra result rest done

theorem anySteps_more {α : Type} {test : α → Nat → Option (Bool × Nat)}
    (each : ∀ value fuel extra result rest, test value fuel = some (result, rest) →
      test value (fuel + extra) = some (result, rest + extra)) :
    ∀ (values : List α) (fuel extra : Nat) (result : Bool) (rest : Nat),
      anySteps test values fuel = some (result, rest) →
        anySteps test values (fuel + extra) = some (result, rest + extra)
  | [], fuel, extra, result, rest, done => by
    simp only [anySteps, Option.some.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, rfl⟩ := done
    rfl
  | value :: values, fuel, extra, result, rest, done => by
    simp only [anySteps] at done ⊢
    cases found : test value fuel with
    | none => simp [found] at done
    | some pair =>
      obtain ⟨one, left⟩ := pair
      rw [each value fuel extra one left found]
      rw [found] at done
      cases one with
      | true =>
        simp only [Option.some.injEq, Prod.mk.injEq] at done ⊢
        obtain ⟨rfl, rfl⟩ := done
        exact ⟨rfl, rfl⟩
      | false => exact anySteps_more each values left extra result rest done

theorem evalSteps_more (model : FiniteModel) (formula : Formula) :
    ∀ (valuation : String → model.Element) (fuel extra : Nat) (result : Bool) (rest : Nat),
      Model.evalSteps model formula valuation fuel = some (result, rest) →
        Model.evalSteps model formula valuation (fuel + extra) = some (result, rest + extra) := by
  induction formula with
  | atom name arguments =>
    intro valuation fuel extra result rest done
    cases fuel with
    | zero => simp [Model.evalSteps] at done
    | succ fuel =>
      rw [show fuel + 1 + extra = (fuel + extra) + 1 by omega]
      simp only [Model.evalSteps, Option.some.injEq, Prod.mk.injEq] at done ⊢
      obtain ⟨one, two⟩ := done
      exact ⟨one, by omega⟩
  | equal left right =>
    intro valuation fuel extra result rest done
    cases fuel with
    | zero => simp [Model.evalSteps] at done
    | succ fuel =>
      rw [show fuel + 1 + extra = (fuel + extra) + 1 by omega]
      simp only [Model.evalSteps, Option.some.injEq, Prod.mk.injEq] at done ⊢
      obtain ⟨one, two⟩ := done
      exact ⟨one, by omega⟩
  | truth =>
    intro valuation fuel extra result rest done
    cases fuel with
    | zero => simp [Model.evalSteps] at done
    | succ fuel =>
      rw [show fuel + 1 + extra = (fuel + extra) + 1 by omega]
      simp only [Model.evalSteps, Option.some.injEq, Prod.mk.injEq] at done ⊢
      obtain ⟨one, two⟩ := done
      exact ⟨one, by omega⟩
  | falsity =>
    intro valuation fuel extra result rest done
    cases fuel with
    | zero => simp [Model.evalSteps] at done
    | succ fuel =>
      rw [show fuel + 1 + extra = (fuel + extra) + 1 by omega]
      simp only [Model.evalSteps, Option.some.injEq, Prod.mk.injEq] at done ⊢
      obtain ⟨one, two⟩ := done
      exact ⟨one, by omega⟩
  | neg body ih =>
    intro valuation fuel extra result rest done
    cases fuel with
    | zero => simp [Model.evalSteps] at done
    | succ fuel =>
      rw [show fuel + 1 + extra = (fuel + extra) + 1 by omega]
      simp only [Model.evalSteps] at done ⊢
      cases found : Model.evalSteps model body valuation fuel with
      | none => simp [found] at done
      | some pair =>
        obtain ⟨value, left⟩ := pair
        rw [ih valuation fuel extra value left found]
        simp only [found, Option.some.injEq, Prod.mk.injEq] at done ⊢
        obtain ⟨one, two⟩ := done
        exact ⟨one, by omega⟩
  | pair operator first second ihFirst ihSecond =>
    intro valuation fuel extra result rest done
    cases fuel with
    | zero => simp [Model.evalSteps] at done
    | succ fuel =>
      rw [show fuel + 1 + extra = (fuel + extra) + 1 by omega]
      cases operator with
      | conj | disj | implies | nand | nor | iff | xor =>
        simp only [Model.evalSteps] at done ⊢
        cases found : Model.evalSteps model first valuation fuel with
        | none => simp [found] at done
        | some pair =>
          obtain ⟨one, left⟩ := pair
          rw [ihFirst valuation fuel extra one left found]
          cases one <;> simp only [found] at done ⊢ <;>
            first
            | (simp only [Option.some.injEq, Prod.mk.injEq] at done ⊢
               obtain ⟨p, q⟩ := done
               exact ⟨p, by omega⟩)
            | exact ihSecond valuation left extra result rest done
            | (cases again : Model.evalSteps model second valuation left with
               | none => simp [again] at done
               | some other =>
                 obtain ⟨two, final⟩ := other
                 rw [ihSecond valuation left extra two final again]
                 simp only [again, Option.some.injEq, Prod.mk.injEq] at done ⊢
                 obtain ⟨p, q⟩ := done
                 exact ⟨p, by omega⟩)
      | reverse =>
        simp only [Model.evalSteps] at done ⊢
        cases found : Model.evalSteps model second valuation fuel with
        | none => simp [found] at done
        | some pair =>
          obtain ⟨one, left⟩ := pair
          rw [ihSecond valuation fuel extra one left found]
          cases one with
          | false =>
            simp only [found, Option.some.injEq, Prod.mk.injEq] at done ⊢
            obtain ⟨p, q⟩ := done
            exact ⟨p, by omega⟩
          | true =>
            simp only [found] at done ⊢
            exact ihFirst valuation left extra result rest done
  | all name body ih =>
    intro valuation fuel extra result rest done
    cases fuel with
    | zero => simp [Model.evalSteps] at done
    | succ fuel =>
      rw [show fuel + 1 + extra = (fuel + extra) + 1 by omega]
      simp only [Model.evalSteps] at done ⊢
      exact allSteps_more (fun value fuel extra result rest found => ih _ fuel extra result rest found) _ fuel extra
        result rest done
  | ex name body ih =>
    intro valuation fuel extra result rest done
    cases fuel with
    | zero => simp [Model.evalSteps] at done
    | succ fuel =>
      rw [show fuel + 1 + extra = (fuel + extra) + 1 by omega]
      simp only [Model.evalSteps] at done ⊢
      exact anySteps_more (fun value fuel extra result rest found => ih _ fuel extra result rest found) _ fuel extra
        result rest done

theorem assignSteps_more (model : FiniteModel) (formula : Formula) :
    ∀ (names : List String) (valuation : String → model.Element) (fuel extra : Nat) (result : Bool) (rest : Nat),
      Model.assignSteps model formula names valuation fuel = some (result, rest) →
        Model.assignSteps model formula names valuation (fuel + extra) = some (result, rest + extra) := by
  intro names
  induction names with
  | nil =>
    intro valuation fuel extra result rest done
    exact evalSteps_more model formula valuation fuel extra result rest done
  | cons name others ih =>
    intro valuation fuel extra result rest done
    simp only [Model.assignSteps] at done ⊢
    exact allSteps_more (fun value fuel extra result rest found => ih _ fuel extra result rest found) _ fuel extra
      result rest done

theorem sentenceSteps_more (model : FiniteModel) (formula : Formula) (fuel extra : Nat) (result : Bool) (rest : Nat)
    (decided : Model.sentenceSteps model formula fuel = .value result rest) :
    Model.sentenceSteps model formula (fuel + extra) = .value result (rest + extra) := by
  unfold Model.sentenceSteps at decided ⊢
  by_cases covered : formulaWithin (freeVariables formula) formula = true
  · simp only [covered, ↓reduceIte] at decided ⊢
    cases found : Model.assignSteps model (rewrite formula) (freeVariables formula) (fun _ => model.element 0) fuel with
    | none => simp [found] at decided
    | some pair =>
      obtain ⟨value, left⟩ := pair
      simp only [found, Decided.value.injEq] at decided
      obtain ⟨rfl, rfl⟩ := decided
      rw [assignSteps_more model _ _ _ fuel extra value left found]
  · simp [covered] at decided

/-- A statement check that does not run out of steps returns, with more, the same result and the extra steps. -/
theorem checkSteps_more (model : FiniteModel) :
    ∀ (formulas : List Formula) (index fuel extra : Nat),
      Model.checkSteps model index formulas fuel ≠ .error .work →
      Model.checkSteps model index formulas (fuel + extra) =
        (Model.checkSteps model index formulas fuel).map (· + extra) := by
  intro formulas
  induction formulas with
  | nil => intro index fuel extra _; rfl
  | cons formula others ih =>
    intro index fuel extra finished
    simp only [Model.checkSteps] at finished ⊢
    cases decided : Model.sentenceSteps model formula fuel with
    | value result left =>
      rw [sentenceSteps_more model formula fuel extra result left decided]
      rw [decided] at finished
      cases result with
      | true => exact ih (index + 1) left extra finished
      | false => rfl
    | scope =>
      have scopes := (old_sentenceSteps_scope model formula (fuel + extra)).mpr
        ((old_sentenceSteps_scope model formula fuel).mp decided)
      rw [scopes]
      rfl
    | work => rw [decided] at finished; exact absurd rfl finished

/-! The parser does not read the step budget. -/

theorem parseTable_work (limits : Limits) (fuel base line : Nat) (tokens : List String) :
    parseTable { limits with maximumWork := fuel } base line tokens = parseTable limits base line tokens := rfl

theorem addTables_work (limits : Limits) (fuel base : Nat) (texts : List String) :
    ∀ (line : Nat) (parsed : Parsed),
      addTables { limits with maximumWork := fuel } base line texts parsed =
        addTables limits base line texts parsed := by
  induction texts with
  | nil => intro line parsed; simp only [addTables]
  | cons text rest ih =>
    intro line parsed
    cases rest with
    | nil => simp only [addTables]
    | cons next more => simp only [addTables, parseTable_work, ih]

theorem readCertificate_work (limits : Limits) (fuel : Nat) (text : String) (statements : List Formula) :
    readCertificate { limits with maximumWork := fuel } text statements = readCertificate limits text statements := by
  unfold readCertificate parseModel
  simp only [addTables_work]

end Fang.TptpCandidate.FullFof.Model.Fast
