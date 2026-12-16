/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Model acceptance with the compact certificate of `ModelCompact` and the sentence decision of `ModelCopy` (that of
   `ModelFastEval` with the copies of element 0 skipped), on the paths of `ModelEntries`. Each entry decodes the input
   and reads the certificate once (`readModelC`, whose parser has no recursion as deep as an arity), then `plan`
   decides which check runs on the model read, all within one budget of `maximumWork` steps:
   - with folded tables, the new check with `work` steps;
   - without, the old check of `ModelEntries` alone, with `maximumWork` steps, when `oldBound` (its steps if nothing
     short-circuits) is at most `maximumWork + work`, so that a check the bound puts near the budget keeps all of
     it; otherwise the new check with `work` steps and, when that runs out, the old check with the
     `maximumWork - work` steps left.
   The endpoints conclude the meanings of `ModelEntries` for the original bytes. For a certificate without folded
   tables, `accepts...V2_eq` states that the new entry returns exactly the result of the old one, errors included,
   whenever the old one finishes within `maximumWork - work` steps, and `accepts...V2_settle` that, whenever the old
   one finishes at all, the new one returns its result or runs out of steps. -/
import ModelEntries
import ModelCopy
import ModelMore

namespace Fang.TptpCandidate.FullFof.Model.Fast

open Fang.TptpCandidate.FullFof.Model

/-- Steps for the new check, by the decision-9 rule: the largest step count of a measured check that finished within
    the case limits of 60 s and 2 GiB (ALG328-1, 139,626,523 steps of `checkStepsC`), plus 10%. -/
def fastWork : Nat := 153589175

/-! Reading and checking. -/

def readModelC (limits : Limits) (certificate : String) (statements : List Formula) : Except ModelError CModel :=
  match readCertificateC limits certificate statements with
  | .error problem => .error (.certificate problem)
  | .ok model => .ok model

theorem readModelC_old {limits : Limits} {certificate : String} {statements : List Formula}
    (old : oldFormat certificate = true) :
    readModelC limits certificate statements = (readModel limits certificate statements).map embed := by
  unfold readModelC readModel
  rw [readCertificateC_old old]
  cases readCertificate limits certificate statements <;> rfl

theorem readModel_work (limits : Limits) (fuel : Nat) (certificate : String) (statements : List Formula) :
    readModel { limits with maximumWork := fuel } certificate statements = readModel limits certificate statements := by
  unfold readModel
  rw [readCertificate_work]

/-- The statements decided by the new check within `fuel` steps. -/
def checkAllF (fuel : Nat) (model : CModel) (formulas : List Formula) : Except ModelError Nat :=
  (checkStepsC model 0 formulas fuel).mapError stepFailure

theorem checkAllF_sound {fuel : Nat} {model : CModel} {formulas : List Formula} {left : Nat}
    (accepted : checkAllF fuel model formulas = .ok left) :
    ∀ formula ∈ formulas, ∀ valuation, formula.Holds model.lookup.interpretation valuation :=
  checkStepsC_sound model formulas 0 fuel left (mapError_ok accepted)

/-- The statements decided by the old check within `fuel` steps: `checkAll` with that budget. -/
def checkAllO (fuel : Nat) (model : FiniteModel) (formulas : List Formula) : Except ModelError Nat :=
  (Model.checkSteps model 0 formulas fuel).mapError stepFailure

theorem checkAllO_sound {fuel : Nat} {model : FiniteModel} {formulas : List Formula} {left : Nat}
    (accepted : checkAllO fuel model formulas = .ok left) :
    ∀ formula ∈ formulas, ∀ valuation, formula.Holds model.interpretation valuation :=
  Model.checkSteps_sound model formulas 0 fuel left (mapError_ok accepted)

theorem checkAllO_more (fuel extra : Nat) (model : FiniteModel) (formulas : List Formula)
    (finished : checkAllO fuel model formulas ≠ .error .work) :
    checkAllO (fuel + extra) model formulas = (checkAllO fuel model formulas).map (· + extra) := by
  unfold checkAllO at finished ⊢
  have checked : Model.checkSteps model 0 formulas fuel ≠ .error .work := by
    intro work
    rw [work] at finished
    exact finished rfl
  rw [checkSteps_more model formulas 0 fuel extra checked]
  cases Model.checkSteps model 0 formulas fuel <;> rfl

/-! Falling back, and agreement. -/

/-- The new check when it decides, else the old one. -/
def fallback {α : Type} (fast : Except ModelError α) (old : Unit → Except ModelError α) : Except ModelError α :=
  match fast with
  | .error .work => old ()
  | .error problem => .error problem
  | .ok value => .ok value

theorem fallback_ok {α : Type} {fast : Except ModelError α} {old : Unit → Except ModelError α} {value : α}
    (accepted : fallback fast old = .ok value) : fast = .ok value ∨ old () = .ok value := by
  cases fast with
  | ok inner => exact Or.inl accepted
  | error problem =>
    cases problem with
    | work => exact Or.inr accepted
    | _ => cases accepted

/-- Two results agree unless one of them ran out of steps: both succeed with related values, or both fail alike. -/
def Settle {α β : Type} (old : Except ModelError α) (new : Except ModelError β) (same : α → β → Prop) :
    Prop :=
  old = .error .work ∨ new = .error .work ∨ (∃ a b, old = .ok a ∧ new = .ok b ∧ same a b) ∨
    (∃ problem, old = .error problem ∧ new = .error problem)

theorem Settle.refl {α : Type} (value : Except ModelError α) : Settle value value Eq := by
  cases value with
  | ok inner => exact Or.inr (Or.inr (Or.inl ⟨inner, inner, rfl, rfl, rfl⟩))
  | error problem => exact Or.inr (Or.inr (Or.inr ⟨problem, rfl, rfl⟩))

theorem Settle.bind {α β γ δ : Type} {old : Except ModelError α} {new : Except ModelError β}
    {same : α → β → Prop} {next : α → Except ModelError γ} {next' : β → Except ModelError δ}
    {same' : γ → δ → Prop} (first : Settle old new same)
    (rest : ∀ a b, same a b → Settle (next a) (next' b) same') :
    Settle (old >>= next) (new >>= next') same' := by
  rcases first with work | work | ⟨a, b, oldOk, newOk, related⟩ | ⟨problem, oldError, newError⟩
  · left; rw [work]; rfl
  · right; left; rw [work]; rfl
  · rw [oldOk, newOk]; exact rest a b related
  · right; right; right; exact ⟨problem, by rw [oldError]; rfl, by rw [newError]; rfl⟩

/-- When the old result is not out of steps, the fallback returns it. -/
theorem fallback_eq {α : Type} {old fast : Except ModelError α} (settle : Settle old fast Eq)
    (finished : old ≠ .error .work) : fallback fast (fun _ => old) = old := by
  rcases settle with work | work | ⟨a, b, oldOk, fastOk, same⟩ | ⟨problem, oldError, fastError⟩
  · exact absurd work finished
  · rw [work]; rfl
  · subst same; rw [oldOk, fastOk]; rfl
  · rw [oldError, fastError]
    cases problem <;> rfl

theorem checkAll_settle (model : FiniteModel) (formulas : List Formula) (fuel fuel' : Nat) :
    Settle (checkAllO fuel model formulas) (checkAllF fuel' (embed model) formulas) (fun _ _ => True) := by
  unfold checkAllO checkAllF
  rcases checkStepsC_agree model formulas 0 fuel fuel' with
    work | work | ⟨a, b, oldOk, newOk⟩ | ⟨reason, oldError, newError⟩
  · left; rw [work]; rfl
  · right; left; rw [work]; rfl
  · right; right; left; exact ⟨a, b, by rw [oldOk]; rfl, by rw [newOk]; rfl, trivial⟩
  · right; right; right; exact ⟨.rejected reason, by rw [oldError]; rfl, by rw [newError]; rfl⟩

/-! Models without folded tables. -/

def CModel.plain (model : CModel) : Bool := model.functions.isEmpty && model.predicates.isEmpty

theorem plain_lookup {model : CModel} (plain : model.plain = true) : model.lookup = ofModel model.base := by
  simp only [CModel.plain, Bool.and_eq_true] at plain
  have function : model.function = model.base.function := by
    funext symbol arguments
    simp only [CModel.function, foldedAt_eq, Std.HashMap.getElem?_of_isEmpty plain.1]
  have predicate : model.predicate = model.base.predicate := by
    funext symbol arguments
    simp only [CModel.predicate, foldedAt_eq, Std.HashMap.getElem?_of_isEmpty plain.2]
  show Lookup.mk model.base.size model.function model.predicate =
    Lookup.mk model.base.size model.base.function model.base.predicate
  rw [function, predicate]

theorem plain_interpretation {model : CModel} (plain : model.plain = true) :
    model.lookup.interpretation = model.base.interpretation := by
  simp only [CModel.plain, Bool.and_eq_true] at plain
  have function : model.function = model.base.function := by
    funext symbol arguments
    simp only [CModel.function, foldedAt_eq, Std.HashMap.getElem?_of_isEmpty plain.1]
  have predicate : model.predicate = model.base.predicate := by
    funext symbol arguments
    simp only [CModel.predicate, foldedAt_eq, Std.HashMap.getElem?_of_isEmpty plain.2]
  show Source.Interpretation.mk model.function (fun symbol arguments => model.predicate symbol arguments = true) =
    Source.Interpretation.mk model.base.function (fun symbol arguments => model.base.predicate symbol arguments = true)
  rw [function, predicate]

theorem embed_plain (model : FiniteModel) : (embed model).plain = true := by
  simp [CModel.plain, embed, Std.HashMap.isEmpty_empty]

/-! The plan. -/

/-- Steps of `ModelSteps.evalSteps` on a formula if nothing short-circuits. No theorem depends on it. -/
def nodeBound (domain : Nat) : Formula → Nat
  | .neg body => nodeBound domain body + 1
  | .pair _ left right => nodeBound domain left + nodeBound domain right + 1
  | .all _ body | .ex _ body => domain * nodeBound domain body + 1
  | _ => 1

/-- Steps of the old check on these statements if nothing short-circuits: every assignment of each statement's free
    variables, each costing the nodes of its rewritten form. No theorem depends on it. -/
def oldBound (model : FiniteModel) (formulas : List Formula) : Nat :=
  formulas.foldl (fun total formula => total +
    (model.size + 1) ^ (freeVariables formula).length * nodeBound (model.size + 1) (rewrite formula)) 0

/-- Which check runs on the model read, within one budget of `limits.maximumWork` steps; see the module comment. -/
def plan {α : Type} (limits : Limits) (work : Nat) (model : CModel) (bound : Nat)
    (fast : Nat → Except ModelError α) (old : Nat → Except ModelError α) : Except ModelError α :=
  if model.plain then
    if bound ≤ limits.maximumWork + work then old limits.maximumWork
    else fallback (fast work) (fun _ => old (limits.maximumWork - work))
  else fast work

/-- What an accepted plan proves holds of the model's lookups whenever it holds for each check that can run. -/
theorem plan_sound {α : Type} {limits : Limits} {work : Nat} {model : CModel} {bound : Nat}
    {fast old : Nat → Except ModelError α} {value : α} {P : Source.Interpretation model.lookup.Element → Prop}
    (fastSound : ∀ fuel, fast fuel = .ok value → P model.lookup.interpretation)
    (oldSound : ∀ fuel, old fuel = .ok value → P model.base.interpretation)
    (accepted : plan limits work model bound fast old = .ok value) : P model.lookup.interpretation := by
  unfold plan at accepted
  split at accepted
  · rename_i plain
    rw [plain_interpretation plain]
    split at accepted
    · exact oldSound _ accepted
    · rcases fallback_ok accepted with fastOk | oldOk
      · rw [← plain_interpretation plain]
        exact fastSound _ fastOk
      · exact oldSound _ oldOk
  · exact fastSound _ accepted

/-- On a model without folded tables the plan returns the old check's result with the whole budget whenever the old
    check finishes within `maximumWork - work` steps. -/
theorem plan_embed {α : Type} (limits : Limits) (work : Nat) (model : FiniteModel) (bound : Nat)
    (fast : Nat → Except ModelError α) (old : Nat → Except ModelError α)
    (settle : Settle (old limits.maximumWork) (fast work) Eq)
    (more : ∀ fuel extra, old fuel ≠ .error .work → old (fuel + extra) = old fuel)
    (finished : old (limits.maximumWork - work) ≠ .error .work) :
    plan limits work (embed model) bound fast old = old limits.maximumWork := by
  have same : old limits.maximumWork = old (limits.maximumWork - work) := by
    have step := more (limits.maximumWork - work) (limits.maximumWork - (limits.maximumWork - work)) finished
    rwa [Nat.add_sub_cancel' (Nat.sub_le _ _)] at step
  simp only [plan, embed_plain, ↓reduceIte]
  split
  · rfl
  · rw [← same]
    exact fallback_eq settle (by rw [same]; exact finished)

/-- On a model without folded tables, whenever the old check finishes with the whole budget, the plan returns its
    result or runs out of steps. -/
theorem plan_settle {α : Type} (limits : Limits) (work : Nat) (model : FiniteModel) (bound : Nat)
    (fast : Nat → Except ModelError α) (old : Nat → Except ModelError α)
    (settle : Settle (old limits.maximumWork) (fast work) Eq)
    (more : ∀ fuel extra, old fuel ≠ .error .work → old (fuel + extra) = old fuel)
    (finished : old limits.maximumWork ≠ .error .work) :
    plan limits work (embed model) bound fast old = old limits.maximumWork ∨
      plan limits work (embed model) bound fast old = .error .work := by
  simp only [plan, embed_plain, ↓reduceIte]
  split
  · exact Or.inl rfl
  · rcases settle with stopped | stopped | ⟨a, b, oldOk, fastOk, same⟩ | ⟨problem, oldError, fastError⟩
    · exact absurd stopped finished
    · rw [stopped]
      show old (limits.maximumWork - work) = old limits.maximumWork ∨
        old (limits.maximumWork - work) = .error .work
      by_cases enough : old (limits.maximumWork - work) = .error .work
      · exact Or.inr enough
      · left
        have step := more (limits.maximumWork - work) (limits.maximumWork - (limits.maximumWork - work)) enough
        rw [Nat.add_sub_cancel' (Nat.sub_le _ _)] at step
        exact step.symm
    · subst same; rw [fastOk, oldOk]; exact Or.inl rfl
    · rw [fastError, oldError]
      cases problem with
      | work => exact absurd oldError finished
      | _ => exact Or.inl rfl

/-! The checks of each path on a model read from the certificate, new and old (the latter as in `ModelEntries`). -/

def singleFast (fuel : Nat) (model : CModel) (formulas : List Formula) : Except ModelError Unit := do
  let _ ← checkAllF fuel model formulas
  pure ()

def singleOld (fuel : Nat) (model : FiniteModel) (formulas : List Formula) : Except ModelError Unit := do
  let _ ← checkAllO fuel model formulas
  pure ()

def namedFast (fuel : Nat) (model : CModel) (formulas : List Formula) (names : List String) :
    Except ModelError Unit := do
  let _ ← checkAllF fuel model formulas
  if separatedL model.lookup names then pure () else .error .objects

def namedOld (fuel : Nat) (model : FiniteModel) (formulas : List Formula) (names : List String) :
    Except ModelError Unit := do
  let _ ← checkAllO fuel model formulas
  if separated model names then pure () else .error .objects

def goalFast (fuel : Nat) (model : CModel) (premises : List Formula) (goal : Formula) (names : List String)
    (item : Coverage.Item) : Except ModelError Coverage.Item := do
  let left ← checkAllF fuel model premises
  match sentenceStepsC model goal left with
  | .value false _ => if separatedL model.lookup names then pure item else .error .objects
  | .value true _ => .error .goalHolds
  | .scope => .error .goalScope
  | .work => .error .work

def goalOld (fuel : Nat) (model : FiniteModel) (premises : List Formula) (goal : Formula) (names : List String)
    (item : Coverage.Item) : Except ModelError Coverage.Item := do
  let left ← checkAllO fuel model premises
  match Model.sentenceSteps model goal left with
  | .value false _ => if separated model names then pure item else .error .objects
  | .value true _ => .error .goalHolds
  | .scope => .error .goalScope
  | .work => .error .work

/-- Separated names in an interpretation. -/
def Apart {D : Type} (interpretation : Source.Interpretation D) (names : List String) : Prop :=
  ∀ left ∈ names, ∀ right ∈ names, left ≠ right →
    interpretation.function left [] ≠ interpretation.function right []

theorem singleFast_holds {fuel : Nat} {model : CModel} {formulas : List Formula}
    (accepted : singleFast fuel model formulas = .ok ()) :
    ∀ formula ∈ formulas, ∀ valuation, formula.Holds model.lookup.interpretation valuation := by
  unfold singleFast at accepted
  obtain ⟨_, checked, _⟩ := bind_ok accepted
  exact checkAllF_sound checked

theorem singleOld_holds {fuel : Nat} {model : FiniteModel} {formulas : List Formula}
    (accepted : singleOld fuel model formulas = .ok ()) :
    ∀ formula ∈ formulas, ∀ valuation, formula.Holds model.interpretation valuation := by
  unfold singleOld at accepted
  obtain ⟨_, checked, _⟩ := bind_ok accepted
  exact checkAllO_sound checked

theorem namedFast_holds {fuel : Nat} {model : CModel} {formulas : List Formula} {names : List String}
    (accepted : namedFast fuel model formulas names = .ok ()) :
    (∀ formula ∈ formulas, ∀ valuation, formula.Holds model.lookup.interpretation valuation) ∧
      Apart model.lookup.interpretation names := by
  unfold namedFast at accepted
  obtain ⟨_, checked, final⟩ := bind_ok accepted
  split at final
  · rename_i apart
    exact ⟨checkAllF_sound checked, (separatedL_iff model.lookup _).mp apart⟩
  · cases final

theorem namedOld_holds {fuel : Nat} {model : FiniteModel} {formulas : List Formula} {names : List String}
    (accepted : namedOld fuel model formulas names = .ok ()) :
    (∀ formula ∈ formulas, ∀ valuation, formula.Holds model.interpretation valuation) ∧
      Apart model.interpretation names := by
  unfold namedOld at accepted
  obtain ⟨_, checked, final⟩ := bind_ok accepted
  split at final
  · rename_i apart
    exact ⟨checkAllO_sound checked, (separated_iff model _).mp apart⟩
  · cases final

theorem goalFast_holds {fuel : Nat} {model : CModel} {premises : List Formula} {goal : Formula}
    {names : List String} {item value : Coverage.Item}
    (accepted : goalFast fuel model premises goal names item = .ok value) :
    value = item ∧ (∀ formula ∈ premises, ∀ valuation, formula.Holds model.lookup.interpretation valuation) ∧
      Apart model.lookup.interpretation names ∧
      ¬ ∀ valuation, goal.Holds model.lookup.interpretation valuation := by
  unfold goalFast at accepted
  obtain ⟨_, checked, final⟩ := bind_ok accepted
  split at final
  · rename_i computed
    split at final
    · rename_i apart
      cases final
      exact ⟨rfl, checkAllF_sound checked, (separatedL_iff model.lookup _).mp apart,
        fun holds => absurd ((sentenceStepsC_iff computed).mpr holds) (by decide)⟩
    · cases final
  · cases final
  · cases final
  · cases final

theorem goalOld_holds {fuel : Nat} {model : FiniteModel} {premises : List Formula} {goal : Formula}
    {names : List String} {item value : Coverage.Item}
    (accepted : goalOld fuel model premises goal names item = .ok value) :
    value = item ∧ (∀ formula ∈ premises, ∀ valuation, formula.Holds model.interpretation valuation) ∧
      Apart model.interpretation names ∧ ¬ ∀ valuation, goal.Holds model.interpretation valuation := by
  unfold goalOld at accepted
  obtain ⟨_, checked, final⟩ := bind_ok accepted
  split at final
  · rename_i computed
    split at final
    · rename_i apart
      cases final
      exact ⟨rfl, checkAllO_sound checked, (separated_iff model _).mp apart,
        fun holds => absurd ((Model.sentenceSteps_iff computed).mpr holds) (by decide)⟩
    · cases final
  · cases final
  · cases final
  · cases final

theorem single_settle (model : FiniteModel) (formulas : List Formula) (fuel fuel' : Nat) :
    Settle (singleOld fuel model formulas) (singleFast fuel' (embed model) formulas) Eq := by
  unfold singleOld singleFast
  apply Settle.bind (checkAll_settle model formulas fuel fuel')
  intro _ _ _
  exact Settle.refl _

theorem named_settle (model : FiniteModel) (formulas : List Formula) (names : List String) (fuel fuel' : Nat) :
    Settle (namedOld fuel model formulas names) (namedFast fuel' (embed model) formulas names) Eq := by
  unfold namedOld namedFast
  apply Settle.bind (checkAll_settle model formulas fuel fuel')
  intro _ _ _
  rw [embed_lookup, separatedL_ofModel]
  exact Settle.refl _

/-- The goal decisions of the two checkers agree unless one runs out of steps. -/
theorem goal_tail_settle (model : FiniteModel) (formula : Formula) (objects : List String) (item : Coverage.Item)
    (left left' : Nat) :
    Settle
      (match Model.sentenceSteps model formula left with
        | .value false _ => if separated model objects then pure item else .error .objects
        | .value true _ => .error .goalHolds
        | .scope => .error .goalScope
        | .work => .error .work : Except ModelError Coverage.Item)
      (match sentenceStepsC (embed model) formula left' with
        | .value false _ => if separatedL (embed model).lookup objects then pure item else .error .objects
        | .value true _ => .error .goalHolds
        | .scope => .error .goalScope
        | .work => .error .work : Except ModelError Coverage.Item) Eq := by
  rw [embed_lookup, separatedL_ofModel]
  obtain ⟨values, scopes⟩ := sentence_agreeC model formula left left'
  cases old : Model.sentenceSteps model formula left with
  | work => exact Or.inl rfl
  | scope =>
    have new := scopes.mp old
    simp only [new]
    exact Settle.refl _
  | value first rest =>
    cases new : sentenceStepsC (embed model) formula left' with
    | work => exact Or.inr (Or.inl rfl)
    | scope => exact absurd (scopes.mpr new) (by simp [old])
    | value second rest' =>
      have same := values first rest second rest' old new
      subst same
      cases first <;> exact Settle.refl _

theorem goal_settle (model : FiniteModel) (premises : List Formula) (goal : Formula) (names : List String)
    (item : Coverage.Item) (fuel fuel' : Nat) :
    Settle (goalOld fuel model premises goal names item) (goalFast fuel' (embed model) premises goal names item)
      Eq := by
  unfold goalOld goalFast
  apply Settle.bind (checkAll_settle model premises fuel fuel')
  intro left left' _
  exact goal_tail_settle model goal names item left left'

theorem singleOld_more (model : FiniteModel) (formulas : List Formula) (fuel extra : Nat)
    (finished : singleOld fuel model formulas ≠ .error .work) :
    singleOld (fuel + extra) model formulas = singleOld fuel model formulas := by
  unfold singleOld at finished ⊢
  have checked : checkAllO fuel model formulas ≠ .error .work := by
    intro work
    rw [work] at finished
    exact finished rfl
  rw [checkAllO_more fuel extra model formulas checked]
  cases checkAllO fuel model formulas <;> rfl

theorem namedOld_more (model : FiniteModel) (formulas : List Formula) (names : List String) (fuel extra : Nat)
    (finished : namedOld fuel model formulas names ≠ .error .work) :
    namedOld (fuel + extra) model formulas names = namedOld fuel model formulas names := by
  unfold namedOld at finished ⊢
  have checked : checkAllO fuel model formulas ≠ .error .work := by
    intro work
    rw [work] at finished
    exact finished rfl
  rw [checkAllO_more fuel extra model formulas checked]
  cases checkAllO fuel model formulas <;> rfl

theorem goalOld_more (model : FiniteModel) (premises : List Formula) (goal : Formula) (names : List String)
    (item : Coverage.Item) (fuel extra : Nat)
    (finished : goalOld fuel model premises goal names item ≠ .error .work) :
    goalOld (fuel + extra) model premises goal names item = goalOld fuel model premises goal names item := by
  unfold goalOld at finished ⊢
  have checked : checkAllO fuel model premises ≠ .error .work := by
    intro work
    rw [work] at finished
    exact finished rfl
  rw [checkAllO_more fuel extra model premises checked]
  cases found : checkAllO fuel model premises with
  | error problem => rfl
  | ok left =>
    rw [found] at finished
    show (match Model.sentenceSteps model goal (left + extra) with
        | .value false _ => if separated model names then pure item else .error .objects
        | .value true _ => .error .goalHolds
        | .scope => .error .goalScope
        | .work => .error .work : Except ModelError Coverage.Item) =
      (match Model.sentenceSteps model goal left with
        | .value false _ => if separated model names then pure item else .error .objects
        | .value true _ => .error .goalHolds
        | .scope => .error .goalScope
        | .work => .error .work : Except ModelError Coverage.Item)
    cases decided : Model.sentenceSteps model goal left with
    | value result rest =>
      rw [sentenceSteps_more model goal left extra result rest decided]
      cases result <;> rfl
    | scope =>
      rw [(old_sentenceSteps_scope model goal (left + extra)).mpr
        ((old_sentenceSteps_scope model goal left).mp decided)]
    | work =>
      exfalso
      apply finished
      show (match Model.sentenceSteps model goal left with
        | .value false _ => if separated model names then pure item else .error .objects
        | .value true _ => .error .goalHolds
        | .scope => .error .goalScope
        | .work => .error .work : Except ModelError Coverage.Item) = .error .work
      rw [decided]

/-! Single file. -/

def acceptsSingleV2 (limits : Limits) (work : Nat) (declarationLimit : Nat) (bytes : List UInt8)
    (maximumBytes : Nat) (certificate : String) : Except ModelError Unit := do
  let values ← (Integration.decodeBytesLimited declarationLimit bytes maximumBytes).mapError .input
  let model ← readModelC limits certificate (source values)
  plan limits work model (oldBound model.base (source values)) (fun fuel => singleFast fuel model (source values))
    (fun fuel => singleOld fuel model.base (source values))

theorem acceptsSingleV2_holds {limits : Limits} {work : Nat} {declarationLimit : Nat} {bytes : List UInt8}
    {maximumBytes : Nat} {certificate : String} {values : List Declaration} {model : CModel}
    (accepted : acceptsSingleV2 limits work declarationLimit bytes maximumBytes certificate = .ok ())
    (decoded : Integration.decodeBytesLimited declarationLimit bytes maximumBytes = .ok values)
    (read : readModelC limits certificate (source values) = .ok model) :
    ∀ formula ∈ source values, ∀ valuation, formula.Holds model.lookup.interpretation valuation := by
  unfold acceptsSingleV2 at accepted
  obtain ⟨found, decodedRun, rest⟩ := bind_ok accepted
  have decodedOk := mapError_ok decodedRun
  rw [decoded] at decodedOk
  cases decodedOk
  obtain ⟨found, readRun, rest⟩ := bind_ok rest
  rw [read] at readRun
  cases readRun
  exact plan_sound (P := fun interpretation => ∀ formula ∈ source values, ∀ valuation,
      formula.Holds interpretation valuation)
    (fun _ fastOk => singleFast_holds fastOk) (fun _ oldOk => singleOld_holds oldOk) rest

theorem acceptsSingleV2_satisfiable {limits : Limits} {work : Nat} {declarationLimit : Nat} {bytes : List UInt8}
    {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsSingleV2 limits work declarationLimit bytes maximumBytes certificate = .ok ()) :
    CnfBoolean.BytesSatisfiable bytes maximumBytes := by
  have run := accepted
  unfold acceptsSingleV2 at run
  obtain ⟨values, decoded, rest⟩ := bind_ok run
  obtain ⟨model, read, _⟩ := bind_ok rest
  have parsed := mapError_ok decoded
  have holds := acceptsSingleV2_holds accepted parsed read
  rw [Integration.decodeBytesLimited_eq] at parsed
  exact (Integration.decodeUpTo_bytes_satisfiable parsed).mpr
    ⟨model.lookup.Element, inferInstance, model.lookup.interpretation, holds⟩

/-- Without folded tables, the new entry returns the old entry's result whenever the old check finishes within the
    steps the new one leaves. -/
theorem acceptsSingleV2_eq {limits : Limits} {work : Nat} {declarationLimit : Nat} {bytes : List UInt8}
    {maximumBytes : Nat} {certificate : String} (old : oldFormat certificate = true)
    (finished : acceptsSingle { limits with maximumWork := limits.maximumWork - work } declarationLimit bytes
      maximumBytes certificate ≠ .error .work) :
    acceptsSingleV2 limits work declarationLimit bytes maximumBytes certificate =
      acceptsSingle limits declarationLimit bytes maximumBytes certificate := by
  unfold acceptsSingleV2 acceptsSingle at *
  simp only [readModel_work] at finished
  simp only [readModelC_old old]
  generalize (Integration.decodeBytesLimited declarationLimit bytes maximumBytes).mapError ModelError.input = decoded
    at finished ⊢
  cases decoded with
  | error problem => rfl
  | ok values =>
    dsimp only [bind, Except.bind] at finished ⊢
    generalize readModel limits certificate (source values) = read at finished ⊢
    cases read with
    | error problem => rfl
    | ok model =>
      dsimp only [Except.map] at finished ⊢
      exact plan_embed limits work model _ _ (fun fuel => singleOld fuel model (source values))
        (single_settle model _ _ _) (fun fuel extra finished => singleOld_more model _ fuel extra finished) finished

theorem acceptsSingleV2_settle {limits : Limits} {work : Nat} {declarationLimit : Nat} {bytes : List UInt8}
    {maximumBytes : Nat} {certificate : String} (old : oldFormat certificate = true)
    (finished : acceptsSingle limits declarationLimit bytes maximumBytes certificate ≠ .error .work) :
    acceptsSingleV2 limits work declarationLimit bytes maximumBytes certificate =
        acceptsSingle limits declarationLimit bytes maximumBytes certificate ∨
      acceptsSingleV2 limits work declarationLimit bytes maximumBytes certificate = .error .work := by
  unfold acceptsSingleV2 acceptsSingle at *
  simp only [readModelC_old old]
  generalize (Integration.decodeBytesLimited declarationLimit bytes maximumBytes).mapError ModelError.input = decoded
    at finished ⊢
  cases decoded with
  | error problem => exact Or.inl rfl
  | ok values =>
    dsimp only [bind, Except.bind] at finished ⊢
    generalize readModel limits certificate (source values) = read at finished ⊢
    cases read with
    | error problem => exact Or.inl rfl
    | ok model =>
      dsimp only [Except.map] at finished ⊢
      exact plan_settle limits work model _ _ (fun fuel => singleOld fuel model (source values))
        (single_settle model _ _ _) (fun fuel extra finished => singleOld_more model _ fuel extra finished) finished

/-! Bundle without roles other than axiom. -/

def acceptsBundleV2 (limits : Limits) (work : Nat) (frame : Coverage.FramerLimit.Frame)
    (files : List (Coverage.Key × List UInt8)) (maximumBytes : Nat) (certificate : String) :
    Except ModelError Unit :=
  match frame files maximumBytes with
  | .error problem => .error (.input problem)
  | .ok bundle =>
    match Coverage.expand bundle Coverage.BundleV8.bundleFuel with
    | .error problem => .error (.expand problem)
    | .ok items =>
      if Coverage.FramerV2.wellShaped bundle Coverage.BundleV8.bundleFuel then do
        let model ← readModelC limits certificate (source (Coverage.declarationsOf bundle items))
        plan limits work model (oldBound model.base (source (Coverage.declarationsOf bundle items)))
          (fun fuel => namedFast fuel model (source (Coverage.declarationsOf bundle items))
            (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)))
          (fun fuel => namedOld fuel model.base (source (Coverage.declarationsOf bundle items))
            (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)))
      else .error .shape

theorem acceptsBundleV2_holds {limits : Limits} {work : Nat} {frame : Coverage.FramerLimit.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    {bundle : Coverage.Bundle} {items : List Coverage.Item} {model : CModel}
    (accepted : acceptsBundleV2 limits work frame files maximumBytes certificate = .ok ())
    (framed : frame files maximumBytes = .ok bundle)
    (expanded : Coverage.expand bundle Coverage.BundleV8.bundleFuel = .ok items)
    (read : readModelC limits certificate (source (Coverage.declarationsOf bundle items)) = .ok model) :
    (∀ formula ∈ source (Coverage.declarationsOf bundle items), ∀ valuation,
      formula.Holds model.lookup.interpretation valuation) ∧
      Apart model.lookup.interpretation (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)) := by
  unfold acceptsBundleV2 at accepted
  simp only [framed, expanded] at accepted
  split at accepted
  · obtain ⟨found, readRun, rest⟩ := bind_ok accepted
    rw [read] at readRun
    cases readRun
    exact plan_sound (P := fun interpretation =>
        (∀ formula ∈ source (Coverage.declarationsOf bundle items), ∀ valuation,
          formula.Holds interpretation valuation) ∧
        Apart interpretation (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)))
      (fun _ fastOk => namedFast_holds fastOk) (fun _ oldOk => namedOld_holds oldOk) rest
  · cases accepted

theorem acceptsBundleV2_satisfiable {limits : Limits} {work : Nat} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsBundleV2 limits work Coverage.BundleLimit.limited files maximumBytes certificate = .ok ()) :
    Coverage.FramerLimit.ByteBundleSatisfiable Coverage.BundleLimit.limitedSpecification files maximumBytes
      Coverage.BundleV8.bundleFuel := by
  rw [← Coverage.BundleLimit.limited_eq]
  have run := accepted
  unfold acceptsBundleV2 at run
  split at run
  · cases run
  · rename_i bundle framed
    split at run
    · cases run
    · rename_i items expanded
      split at run
      · rename_i shaped
        obtain ⟨model, read, _⟩ := bind_ok run
        obtain ⟨holds, apart⟩ := acceptsBundleV2_holds accepted framed expanded read
        exact ⟨bundle, items, framed, shaped, expanded, model.lookup.Element, inferInstance,
          model.lookup.interpretation, holds, apart⟩
      · cases run

theorem acceptsBundleV2_eq {limits : Limits} {work : Nat} {frame : Coverage.FramerLimit.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    (old : oldFormat certificate = true)
    (finished : acceptsBundle { limits with maximumWork := limits.maximumWork - work } frame files maximumBytes
      certificate ≠ .error .work) :
    acceptsBundleV2 limits work frame files maximumBytes certificate =
      acceptsBundle limits frame files maximumBytes certificate := by
  unfold acceptsBundleV2 acceptsBundle at *
  generalize frame files maximumBytes = framed at finished ⊢
  cases framed with
  | error problem => rfl
  | ok bundle =>
    dsimp only at finished ⊢
    generalize Coverage.expand bundle Coverage.BundleV8.bundleFuel = expanded at finished ⊢
    cases expanded with
    | error problem => rfl
    | ok items =>
      dsimp only at finished ⊢
      by_cases shaped : Coverage.FramerV2.wellShaped bundle Coverage.BundleV8.bundleFuel = true
      · simp only [shaped, ↓reduceIte] at finished ⊢
        simp only [readModel_work] at finished
        simp only [readModelC_old old]
        generalize readModel limits certificate (source (Coverage.declarationsOf bundle items)) = read at finished ⊢
        cases read with
        | error problem => rfl
        | ok model =>
          dsimp only [bind, Except.bind, Except.map] at finished ⊢
          exact plan_embed limits work model _ _
            (fun fuel => namedOld fuel model (source (Coverage.declarationsOf bundle items))
              (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)))
            (named_settle model _ _ _ _) (fun fuel extra finished => namedOld_more model _ _ fuel extra finished)
            finished
      · simp [shaped]

theorem acceptsBundleV2_settle {limits : Limits} {work : Nat} {frame : Coverage.FramerLimit.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    (old : oldFormat certificate = true)
    (finished : acceptsBundle limits frame files maximumBytes certificate ≠ .error .work) :
    acceptsBundleV2 limits work frame files maximumBytes certificate =
        acceptsBundle limits frame files maximumBytes certificate ∨
      acceptsBundleV2 limits work frame files maximumBytes certificate = .error .work := by
  unfold acceptsBundleV2 acceptsBundle at *
  generalize frame files maximumBytes = framed at finished ⊢
  cases framed with
  | error problem => exact Or.inl rfl
  | ok bundle =>
    dsimp only at finished ⊢
    generalize Coverage.expand bundle Coverage.BundleV8.bundleFuel = expanded at finished ⊢
    cases expanded with
    | error problem => exact Or.inl rfl
    | ok items =>
      dsimp only at finished ⊢
      by_cases shaped : Coverage.FramerV2.wellShaped bundle Coverage.BundleV8.bundleFuel = true
      · simp only [shaped, ↓reduceIte] at finished ⊢
        simp only [readModelC_old old]
        generalize readModel limits certificate (source (Coverage.declarationsOf bundle items)) = read at finished ⊢
        cases read with
        | error problem => exact Or.inl rfl
        | ok model =>
          dsimp only [bind, Except.bind, Except.map] at finished ⊢
          exact plan_settle limits work model _ _
            (fun fuel => namedOld fuel model (source (Coverage.declarationsOf bundle items))
              (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)))
            (named_settle model _ _ _ _) (fun fuel extra finished => namedOld_more model _ _ fuel extra finished)
            finished
      · left
        simp [shaped]

/-! Signed bundle without a selected conjecture. -/

def acceptsInputsV2 (limits : Limits) (work : Nat) (frame : Roles.Bundle.V3.Frame)
    (files : List (Coverage.Key × List UInt8)) (maximumBytes : Nat) (certificate : String) :
    Except ModelError Unit := do
  let read ← readRoles frame files maximumBytes
  if (Roles.Bundle.goalItems read.1 read.2).isEmpty then do
    let model ← readModelC limits certificate (roleStatements read.1 read.2)
    plan limits work model (oldBound model.base ((Roles.positiveInputs (Roles.Bytes.source
        (Roles.Bundle.entriesOf read.1 read.2))).map Roles.Declaration.original))
      (fun fuel => namedFast fuel model ((Roles.positiveInputs (Roles.Bytes.source
        (Roles.Bundle.entriesOf read.1 read.2))).map Roles.Declaration.original)
        (Roles.Bundle.V2.objectsOf read.1 read.2))
      (fun fuel => namedOld fuel model.base ((Roles.positiveInputs (Roles.Bytes.source
        (Roles.Bundle.entriesOf read.1 read.2))).map Roles.Declaration.original)
        (Roles.Bundle.V2.objectsOf read.1 read.2))
  else .error .goalsPresent

theorem acceptsInputsV2_holds {limits : Limits} {work : Nat} {frame : Roles.Bundle.V3.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    {read : Roles.Bundle.RoleBundle × List Coverage.Item} {model : CModel}
    (accepted : acceptsInputsV2 limits work frame files maximumBytes certificate = .ok ())
    (readRun : readRoles frame files maximumBytes = .ok read)
    (modelRun : readModelC limits certificate (roleStatements read.1 read.2) = .ok model) :
    (∀ formula ∈ (Roles.positiveInputs (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
      Roles.Declaration.original, ∀ valuation, formula.Holds model.lookup.interpretation valuation) ∧
      Apart model.lookup.interpretation (Roles.Bundle.V2.objectsOf read.1 read.2) := by
  unfold acceptsInputsV2 at accepted
  obtain ⟨found, readRun', rest⟩ := bind_ok accepted
  rw [readRun] at readRun'
  cases readRun'
  split at rest
  · obtain ⟨found, modelRun', rest⟩ := bind_ok rest
    rw [modelRun] at modelRun'
    cases modelRun'
    exact plan_sound (P := fun interpretation =>
        (∀ formula ∈ (Roles.positiveInputs (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
          Roles.Declaration.original, ∀ valuation, formula.Holds interpretation valuation) ∧
        Apart interpretation (Roles.Bundle.V2.objectsOf read.1 read.2))
      (fun _ fastOk => namedFast_holds fastOk) (fun _ oldOk => namedOld_holds oldOk) rest
  · cases rest

theorem acceptsInputsV2_satisfiable {limits : Limits} {work : Nat} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsInputsV2 limits work Roles.Bundle.V3.limited files maximumBytes certificate = .ok ()) :
    Roles.Bundle.V3.ByteInputsSatisfiable Roles.Bundle.V3.limitedSpecification files maximumBytes
      Roles.Bundle.bundleFuel := by
  rw [← Roles.Bundle.V3.limited_eq]
  have run := accepted
  unfold acceptsInputsV2 at run
  obtain ⟨read, readRun, rest⟩ := bind_ok run
  have expanded := readRoles_expanded readRun
  split at rest
  · rename_i empty
    obtain ⟨model, modelRun, _⟩ := bind_ok rest
    obtain ⟨holds, apart⟩ := acceptsInputsV2_holds accepted readRun modelRun
    refine ⟨read.1, read.2, expanded, List.isEmpty_iff.mp empty, model.lookup.Element, inferInstance,
      model.lookup.interpretation, apart, ?_⟩
    intro declaration member
    exact holds declaration.original (List.mem_map_of_mem member)
  · cases rest

theorem acceptsInputsV2_eq {limits : Limits} {work : Nat} {frame : Roles.Bundle.V3.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    (old : oldFormat certificate = true)
    (finished : acceptsInputs { limits with maximumWork := limits.maximumWork - work } frame files maximumBytes
      certificate ≠ .error .work) :
    acceptsInputsV2 limits work frame files maximumBytes certificate =
      acceptsInputs limits frame files maximumBytes certificate := by
  unfold acceptsInputsV2 acceptsInputs at *
  generalize readRoles frame files maximumBytes = roles at finished ⊢
  cases roles with
  | error problem => rfl
  | ok read =>
    dsimp only [bind, Except.bind] at finished ⊢
    by_cases empty : (Roles.Bundle.goalItems read.1 read.2).isEmpty = true
    · simp only [empty, ↓reduceIte] at finished ⊢
      simp only [readModel_work] at finished
      simp only [readModelC_old old]
      generalize readModel limits certificate (roleStatements read.1 read.2) = model at finished ⊢
      cases model with
      | error problem => rfl
      | ok model =>
        dsimp only [bind, Except.bind, Except.map] at finished ⊢
        exact plan_embed limits work model _ _
          (fun fuel => namedOld fuel model ((Roles.positiveInputs (Roles.Bytes.source
            (Roles.Bundle.entriesOf read.1 read.2))).map Roles.Declaration.original)
            (Roles.Bundle.V2.objectsOf read.1 read.2))
          (named_settle model _ _ _ _) (fun fuel extra finished => namedOld_more model _ _ fuel extra finished) finished
    · simp [empty]

theorem acceptsInputsV2_settle {limits : Limits} {work : Nat} {frame : Roles.Bundle.V3.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    (old : oldFormat certificate = true)
    (finished : acceptsInputs limits frame files maximumBytes certificate ≠ .error .work) :
    acceptsInputsV2 limits work frame files maximumBytes certificate =
        acceptsInputs limits frame files maximumBytes certificate ∨
      acceptsInputsV2 limits work frame files maximumBytes certificate = .error .work := by
  unfold acceptsInputsV2 acceptsInputs at *
  generalize readRoles frame files maximumBytes = roles at finished ⊢
  cases roles with
  | error problem => exact Or.inl rfl
  | ok read =>
    dsimp only [bind, Except.bind] at finished ⊢
    by_cases empty : (Roles.Bundle.goalItems read.1 read.2).isEmpty = true
    · simp only [empty, ↓reduceIte] at finished ⊢
      simp only [readModelC_old old]
      generalize readModel limits certificate (roleStatements read.1 read.2) = model at finished ⊢
      cases model with
      | error problem => exact Or.inl rfl
      | ok model =>
        dsimp only [bind, Except.bind, Except.map] at finished ⊢
        exact plan_settle limits work model _ _
          (fun fuel => namedOld fuel model ((Roles.positiveInputs (Roles.Bytes.source
            (Roles.Bundle.entriesOf read.1 read.2))).map Roles.Declaration.original)
            (Roles.Bundle.V2.objectsOf read.1 read.2))
          (named_settle model _ _ _ _) (fun fuel extra finished => namedOld_more model _ _ fuel extra finished) finished
    · left
      simp [empty]

/-! Signed bundle with selected conjectures: a countermodel for the conjecture with this index. -/

def acceptsGoalV2 (limits : Limits) (work : Nat) (frame : Roles.Bundle.V3.Frame)
    (files : List (Coverage.Key × List UInt8)) (maximumBytes index : Nat) (certificate : String) :
    Except ModelError Coverage.Item := do
  let read ← readRoles frame files maximumBytes
  match (Roles.Bundle.goalItems read.1 read.2)[index]? with
  | none => .error .noGoal
  | some pair => do
    let model ← readModelC limits certificate (roleStatements read.1 read.2)
    plan limits work model (oldBound model.base ((Roles.premises (Roles.Bytes.source
        (Roles.Bundle.entriesOf read.1 read.2))).map Roles.Declaration.original ++ [pair.2.original.body.formula]))
      (fun fuel => goalFast fuel model ((Roles.premises (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
        Roles.Declaration.original) pair.2.original.body.formula (Roles.Bundle.V2.objectsOf read.1 read.2) pair.1)
      (fun fuel => goalOld fuel model.base ((Roles.premises (Roles.Bytes.source
        (Roles.Bundle.entriesOf read.1 read.2))).map Roles.Declaration.original) pair.2.original.body.formula
        (Roles.Bundle.V2.objectsOf read.1 read.2) pair.1)

theorem acceptsGoalV2_holds {limits : Limits} {work : Nat} {frame : Roles.Bundle.V3.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String}
    {item : Coverage.Item} {read : Roles.Bundle.RoleBundle × List Coverage.Item}
    {pair : Coverage.Item × Roles.Bytes.Entry} {model : CModel}
    (accepted : acceptsGoalV2 limits work frame files maximumBytes index certificate = .ok item)
    (readRun : readRoles frame files maximumBytes = .ok read)
    (selected : (Roles.Bundle.goalItems read.1 read.2)[index]? = some pair)
    (modelRun : readModelC limits certificate (roleStatements read.1 read.2) = .ok model) :
    item = pair.1 ∧ (∀ formula ∈ (Roles.premises (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
      Roles.Declaration.original, ∀ valuation, formula.Holds model.lookup.interpretation valuation) ∧
      Apart model.lookup.interpretation (Roles.Bundle.V2.objectsOf read.1 read.2) ∧
      ¬ ∀ valuation, pair.2.original.body.formula.Holds model.lookup.interpretation valuation := by
  unfold acceptsGoalV2 at accepted
  obtain ⟨found, readRun', rest⟩ := bind_ok accepted
  rw [readRun] at readRun'
  cases readRun'
  rw [selected] at rest
  simp only at rest
  obtain ⟨found, modelRun', rest⟩ := bind_ok rest
  rw [modelRun] at modelRun'
  cases modelRun'
  exact plan_sound (P := fun interpretation => item = pair.1 ∧
      (∀ formula ∈ (Roles.premises (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
        Roles.Declaration.original, ∀ valuation, formula.Holds interpretation valuation) ∧
      Apart interpretation (Roles.Bundle.V2.objectsOf read.1 read.2) ∧
      ¬ ∀ valuation, pair.2.original.body.formula.Holds interpretation valuation)
    (fun _ fastOk => goalFast_holds fastOk) (fun _ oldOk => goalOld_holds oldOk) rest

theorem acceptsGoalV2_countermodel {limits : Limits} {work : Nat} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes index : Nat} {certificate : String} {item : Coverage.Item}
    (accepted : acceptsGoalV2 limits work Roles.Bundle.V3.limited files maximumBytes index certificate = .ok item) :
    Roles.Bundle.V3.GoalCountermodel Roles.Bundle.V3.limitedSpecification files maximumBytes
      Roles.Bundle.bundleFuel item := by
  rw [← Roles.Bundle.V3.limited_eq]
  have run := accepted
  unfold acceptsGoalV2 at run
  obtain ⟨read, readRun, rest⟩ := bind_ok run
  have expanded := readRoles_expanded readRun
  split at rest
  · cases rest
  · rename_i pair selected
    obtain ⟨model, modelRun, _⟩ := bind_ok rest
    obtain ⟨same, holds, apart, refuted⟩ := acceptsGoalV2_holds accepted readRun selected modelRun
    subst same
    refine ⟨read.1, read.2, pair.2, expanded, List.mem_of_getElem? selected, model.lookup.Element, inferInstance,
      model.lookup.interpretation, apart, ?_, refuted⟩
    intro declaration member
    exact holds declaration.original (List.mem_map_of_mem member)

/-- The SZS CounterSatisfiable statement from one accepted countermodel. -/
theorem acceptsGoalV2_counterSatisfiable {limits : Limits} {work : Nat} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes index : Nat} {certificate : String} {item : Coverage.Item}
    (accepted : acceptsGoalV2 limits work Roles.Bundle.V3.limited files maximumBytes index certificate = .ok item) :
    Roles.Bundle.V3.ByteCounterSatisfiable Roles.Bundle.V3.limitedSpecification files maximumBytes
      Roles.Bundle.bundleFuel :=
  ⟨item, acceptsGoalV2_countermodel accepted⟩

theorem acceptsGoalV2_eq {limits : Limits} {work : Nat} {frame : Roles.Bundle.V3.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String}
    (old : oldFormat certificate = true)
    (finished : acceptsGoal { limits with maximumWork := limits.maximumWork - work } frame files maximumBytes index
      certificate ≠ .error .work) :
    acceptsGoalV2 limits work frame files maximumBytes index certificate =
      acceptsGoal limits frame files maximumBytes index certificate := by
  unfold acceptsGoalV2 acceptsGoal at *
  generalize readRoles frame files maximumBytes = roles at finished ⊢
  cases roles with
  | error problem => rfl
  | ok read =>
    dsimp only [bind, Except.bind] at finished ⊢
    generalize (Roles.Bundle.goalItems read.1 read.2)[index]? = selected at finished ⊢
    cases selected with
    | none => rfl
    | some pair =>
      dsimp only at finished ⊢
      simp only [readModel_work] at finished
      simp only [readModelC_old old]
      generalize readModel limits certificate (roleStatements read.1 read.2) = model at finished ⊢
      cases model with
      | error problem => rfl
      | ok model =>
        dsimp only [bind, Except.bind, Except.map] at finished ⊢
        exact plan_embed limits work model _ _
          (fun fuel => goalOld fuel model ((Roles.premises (Roles.Bytes.source
            (Roles.Bundle.entriesOf read.1 read.2))).map Roles.Declaration.original) pair.2.original.body.formula
            (Roles.Bundle.V2.objectsOf read.1 read.2) pair.1)
          (goal_settle model _ _ _ _ _ _) (fun fuel extra finished => goalOld_more model _ _ _ _ fuel extra finished)
          finished

theorem acceptsGoalV2_settle {limits : Limits} {work : Nat} {frame : Roles.Bundle.V3.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String}
    (old : oldFormat certificate = true)
    (finished : acceptsGoal limits frame files maximumBytes index certificate ≠ .error .work) :
    acceptsGoalV2 limits work frame files maximumBytes index certificate =
        acceptsGoal limits frame files maximumBytes index certificate ∨
      acceptsGoalV2 limits work frame files maximumBytes index certificate = .error .work := by
  unfold acceptsGoalV2 acceptsGoal at *
  generalize readRoles frame files maximumBytes = roles at finished ⊢
  cases roles with
  | error problem => exact Or.inl rfl
  | ok read =>
    dsimp only [bind, Except.bind] at finished ⊢
    generalize (Roles.Bundle.goalItems read.1 read.2)[index]? = selected at finished ⊢
    cases selected with
    | none => exact Or.inl rfl
    | some pair =>
      dsimp only at finished ⊢
      simp only [readModelC_old old]
      generalize readModel limits certificate (roleStatements read.1 read.2) = model at finished ⊢
      cases model with
      | error problem => exact Or.inl rfl
      | ok model =>
        dsimp only [bind, Except.bind, Except.map] at finished ⊢
        exact plan_settle limits work model _ _
          (fun fuel => goalOld fuel model ((Roles.premises (Roles.Bytes.source
            (Roles.Bundle.entriesOf read.1 read.2))).map Roles.Declaration.original) pair.2.original.body.formula
            (Roles.Bundle.V2.objectsOf read.1 read.2) pair.1)
          (goal_settle model _ _ _ _ _ _) (fun fuel extra finished => goalOld_more model _ _ _ _ fuel extra finished)
          finished

end Fang.TptpCandidate.FullFof.Model.Fast
