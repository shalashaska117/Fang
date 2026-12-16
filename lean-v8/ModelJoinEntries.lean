/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The entries of `ModelFastEntries` with the sentence decision of `ModelJoin` (`sentenceStepsJ`, which decides a
   statement from the true entries of its sparse tables when that is cheaper, and otherwise as `sentenceStepsC`) in place
   of that of `ModelCopy`, and with the certificate read by `readCertificateJ` of `ModelJoinTables`, which also reads
   predicate tables given by their entries. Everything else is unchanged: the certificate is read once, `plan` chooses
   the checks within one budget of `maximumWork` steps, and the old check of `ModelEntries` is the fallback for
   certificates without folded tables; an entries table is a folded table, so the old check never runs on it. The
   endpoints state for the V3 entries what `ModelFastEntries` states for the V2 entries: the meanings of `ModelEntries`
   for the original bytes (`_holds`, `_satisfiable`, `_countermodel`, `_counterSatisfiable`), and for a certificate
   without folded or entries tables the old entry's result whenever the old check finishes within the steps the new
   one leaves (`_eq`), or the old result or a resource refusal whenever it finishes at all (`_settle`). -/
import ModelFastEntries
import ModelJoin
import ModelJoinTables

namespace Fang.TptpCandidate.FullFof.Model.Fast

open Fang.TptpCandidate.FullFof.Model

/-- The certificate read with the entries layout. -/
def readModelJ (limits : Limits) (certificate : String) (statements : List Formula) : Except ModelError CModel :=
  match readCertificateJ limits certificate statements with
  | .error problem => .error (.certificate problem)
  | .ok model => .ok model

theorem readModelJ_old {limits : Limits} {certificate : String} {statements : List Formula}
    (old : oldFormatJ certificate = true) :
    readModelJ limits certificate statements = (readModel limits certificate statements).map embed := by
  unfold readModelJ readModel
  rw [readCertificateJ_old old]
  cases readCertificate limits certificate statements <;> rfl

/-- The model the exporter reads (`readModelC`) is the one this check reads. -/
theorem readModelJ_of_C {limits : Limits} {certificate : String} {statements : List Formula} {model : CModel}
    (read : readModelC limits certificate statements = .ok model) :
    readModelJ limits certificate statements = .ok model := by
  unfold readModelC at read
  unfold readModelJ
  split at read
  · cases read
  · rename_i found
    cases read
    rw [readCertificateJ_of_C found]

/-- The statements decided by the join check within `fuel` steps. -/
def checkAllJ (fuel : Nat) (model : CModel) (formulas : List Formula) : Except ModelError Nat :=
  (checkStepsJ model 0 formulas fuel).mapError stepFailure

theorem checkAllJ_sound {fuel : Nat} {model : CModel} {formulas : List Formula} {left : Nat}
    (accepted : checkAllJ fuel model formulas = .ok left) :
    ∀ formula ∈ formulas, ∀ valuation, formula.Holds model.lookup.interpretation valuation :=
  checkStepsJ_sound model formulas 0 fuel left (mapError_ok accepted)

theorem checkAll_settleJ (model : FiniteModel) (formulas : List Formula) (fuel fuel' : Nat) :
    Settle (checkAllO fuel model formulas) (checkAllJ fuel' (embed model) formulas) (fun _ _ => True) := by
  unfold checkAllO checkAllJ
  rcases checkStepsJ_agree model formulas 0 fuel fuel' with
    work | work | ⟨a, b, oldOk, newOk⟩ | ⟨reason, oldError, newError⟩
  · left; rw [work]; rfl
  · right; left; rw [work]; rfl
  · right; right; left; exact ⟨a, b, by rw [oldOk]; rfl, by rw [newOk]; rfl, trivial⟩
  · right; right; right; exact ⟨.rejected reason, by rw [oldError]; rfl, by rw [newError]; rfl⟩

/-! The checks of each path with the join, on a model read from the certificate. -/

def singleJoin (fuel : Nat) (model : CModel) (formulas : List Formula) : Except ModelError Unit := do
  let _ ← checkAllJ fuel model formulas
  pure ()

def namedJoin (fuel : Nat) (model : CModel) (formulas : List Formula) (names : List String) :
    Except ModelError Unit := do
  let _ ← checkAllJ fuel model formulas
  if separatedL model.lookup names then pure () else .error .objects

def goalJoin (fuel : Nat) (model : CModel) (premises : List Formula) (goal : Formula) (names : List String)
    (item : Coverage.Item) : Except ModelError Coverage.Item := do
  let left ← checkAllJ fuel model premises
  match sentenceStepsJ model goal left with
  | .value false _ => if separatedL model.lookup names then pure item else .error .objects
  | .value true _ => .error .goalHolds
  | .scope => .error .goalScope
  | .work => .error .work

theorem singleJoin_holds {fuel : Nat} {model : CModel} {formulas : List Formula}
    (accepted : singleJoin fuel model formulas = .ok ()) :
    ∀ formula ∈ formulas, ∀ valuation, formula.Holds model.lookup.interpretation valuation := by
  unfold singleJoin at accepted
  obtain ⟨_, checked, _⟩ := bind_ok accepted
  exact checkAllJ_sound checked

theorem namedJoin_holds {fuel : Nat} {model : CModel} {formulas : List Formula} {names : List String}
    (accepted : namedJoin fuel model formulas names = .ok ()) :
    (∀ formula ∈ formulas, ∀ valuation, formula.Holds model.lookup.interpretation valuation) ∧
      Apart model.lookup.interpretation names := by
  unfold namedJoin at accepted
  obtain ⟨_, checked, final⟩ := bind_ok accepted
  split at final
  · rename_i apart
    exact ⟨checkAllJ_sound checked, (separatedL_iff model.lookup _).mp apart⟩
  · cases final

theorem goalJoin_holds {fuel : Nat} {model : CModel} {premises : List Formula} {goal : Formula}
    {names : List String} {item value : Coverage.Item}
    (accepted : goalJoin fuel model premises goal names item = .ok value) :
    value = item ∧ (∀ formula ∈ premises, ∀ valuation, formula.Holds model.lookup.interpretation valuation) ∧
      Apart model.lookup.interpretation names ∧
      ¬ ∀ valuation, goal.Holds model.lookup.interpretation valuation := by
  unfold goalJoin at accepted
  obtain ⟨_, checked, final⟩ := bind_ok accepted
  split at final
  · rename_i computed
    split at final
    · rename_i apart
      cases final
      exact ⟨rfl, checkAllJ_sound checked, (separatedL_iff model.lookup _).mp apart,
        fun holds => absurd ((sentenceStepsJ_iff computed).mpr holds) (by decide)⟩
    · cases final
  · cases final
  · cases final
  · cases final

theorem single_settleJ (model : FiniteModel) (formulas : List Formula) (fuel fuel' : Nat) :
    Settle (singleOld fuel model formulas) (singleJoin fuel' (embed model) formulas) Eq := by
  unfold singleOld singleJoin
  apply Settle.bind (checkAll_settleJ model formulas fuel fuel')
  intro _ _ _
  exact Settle.refl _

theorem named_settleJ (model : FiniteModel) (formulas : List Formula) (names : List String) (fuel fuel' : Nat) :
    Settle (namedOld fuel model formulas names) (namedJoin fuel' (embed model) formulas names) Eq := by
  unfold namedOld namedJoin
  apply Settle.bind (checkAll_settleJ model formulas fuel fuel')
  intro _ _ _
  rw [embed_lookup, separatedL_ofModel]
  exact Settle.refl _

/-- The goal decisions of the two checkers agree unless one runs out of steps. -/
theorem goal_tail_settleJ (model : FiniteModel) (formula : Formula) (objects : List String) (item : Coverage.Item)
    (left left' : Nat) :
    Settle
      (match Model.sentenceSteps model formula left with
        | .value false _ => if separated model objects then pure item else .error .objects
        | .value true _ => .error .goalHolds
        | .scope => .error .goalScope
        | .work => .error .work : Except ModelError Coverage.Item)
      (match sentenceStepsJ (embed model) formula left' with
        | .value false _ => if separatedL (embed model).lookup objects then pure item else .error .objects
        | .value true _ => .error .goalHolds
        | .scope => .error .goalScope
        | .work => .error .work : Except ModelError Coverage.Item) Eq := by
  rw [embed_lookup, separatedL_ofModel]
  obtain ⟨values, scopes⟩ := sentence_agreeJ model formula left left'
  cases old : Model.sentenceSteps model formula left with
  | work => exact Or.inl rfl
  | scope =>
    have new := scopes.mp old
    simp only [new]
    exact Settle.refl _
  | value first rest =>
    cases new : sentenceStepsJ (embed model) formula left' with
    | work => exact Or.inr (Or.inl rfl)
    | scope => exact absurd (scopes.mpr new) (by simp [old])
    | value second rest' =>
      have same := values first rest second rest' old new
      subst same
      cases first <;> exact Settle.refl _

theorem goal_settleJ (model : FiniteModel) (premises : List Formula) (goal : Formula) (names : List String)
    (item : Coverage.Item) (fuel fuel' : Nat) :
    Settle (goalOld fuel model premises goal names item) (goalJoin fuel' (embed model) premises goal names item)
      Eq := by
  unfold goalOld goalJoin
  apply Settle.bind (checkAll_settleJ model premises fuel fuel')
  intro left left' _
  exact goal_tail_settleJ model goal names item left left'

/-! Single file. -/

def acceptsSingleV3 (limits : Limits) (work : Nat) (declarationLimit : Nat) (bytes : List UInt8)
    (maximumBytes : Nat) (certificate : String) : Except ModelError Unit := do
  let values ← (Integration.decodeBytesLimited declarationLimit bytes maximumBytes).mapError .input
  let model ← readModelJ limits certificate (source values)
  plan limits work model (oldBound model.base (source values)) (fun fuel => singleJoin fuel model (source values))
    (fun fuel => singleOld fuel model.base (source values))

theorem acceptsSingleV3_holds {limits : Limits} {work : Nat} {declarationLimit : Nat} {bytes : List UInt8}
    {maximumBytes : Nat} {certificate : String} {values : List Declaration} {model : CModel}
    (accepted : acceptsSingleV3 limits work declarationLimit bytes maximumBytes certificate = .ok ())
    (decoded : Integration.decodeBytesLimited declarationLimit bytes maximumBytes = .ok values)
    (read : readModelJ limits certificate (source values) = .ok model) :
    ∀ formula ∈ source values, ∀ valuation, formula.Holds model.lookup.interpretation valuation := by
  unfold acceptsSingleV3 at accepted
  obtain ⟨found, decodedRun, rest⟩ := bind_ok accepted
  have decodedOk := mapError_ok decodedRun
  rw [decoded] at decodedOk
  cases decodedOk
  obtain ⟨found, readRun, rest⟩ := bind_ok rest
  rw [read] at readRun
  cases readRun
  exact plan_sound (P := fun interpretation => ∀ formula ∈ source values, ∀ valuation,
      formula.Holds interpretation valuation)
    (fun _ fastOk => singleJoin_holds fastOk) (fun _ oldOk => singleOld_holds oldOk) rest

theorem acceptsSingleV3_satisfiable {limits : Limits} {work : Nat} {declarationLimit : Nat} {bytes : List UInt8}
    {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsSingleV3 limits work declarationLimit bytes maximumBytes certificate = .ok ()) :
    CnfBoolean.BytesSatisfiable bytes maximumBytes := by
  have run := accepted
  unfold acceptsSingleV3 at run
  obtain ⟨values, decoded, rest⟩ := bind_ok run
  obtain ⟨model, read, _⟩ := bind_ok rest
  have parsed := mapError_ok decoded
  have holds := acceptsSingleV3_holds accepted parsed read
  rw [Integration.decodeBytesLimited_eq] at parsed
  exact (Integration.decodeUpTo_bytes_satisfiable parsed).mpr
    ⟨model.lookup.Element, inferInstance, model.lookup.interpretation, holds⟩

/-- Without folded tables, the new entry returns the old entry's result whenever the old check finishes within the
    steps the new one leaves. -/
theorem acceptsSingleV3_eq {limits : Limits} {work : Nat} {declarationLimit : Nat} {bytes : List UInt8}
    {maximumBytes : Nat} {certificate : String} (old : oldFormatJ certificate = true)
    (finished : acceptsSingle { limits with maximumWork := limits.maximumWork - work } declarationLimit bytes
      maximumBytes certificate ≠ .error .work) :
    acceptsSingleV3 limits work declarationLimit bytes maximumBytes certificate =
      acceptsSingle limits declarationLimit bytes maximumBytes certificate := by
  unfold acceptsSingleV3 acceptsSingle at *
  simp only [readModel_work] at finished
  simp only [readModelJ_old old]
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
        (single_settleJ model _ _ _) (fun fuel extra finished => singleOld_more model _ fuel extra finished) finished

theorem acceptsSingleV3_settle {limits : Limits} {work : Nat} {declarationLimit : Nat} {bytes : List UInt8}
    {maximumBytes : Nat} {certificate : String} (old : oldFormatJ certificate = true)
    (finished : acceptsSingle limits declarationLimit bytes maximumBytes certificate ≠ .error .work) :
    acceptsSingleV3 limits work declarationLimit bytes maximumBytes certificate =
        acceptsSingle limits declarationLimit bytes maximumBytes certificate ∨
      acceptsSingleV3 limits work declarationLimit bytes maximumBytes certificate = .error .work := by
  unfold acceptsSingleV3 acceptsSingle at *
  simp only [readModelJ_old old]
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
        (single_settleJ model _ _ _) (fun fuel extra finished => singleOld_more model _ fuel extra finished) finished

/-! Bundle without roles other than axiom. -/

def acceptsBundleV3 (limits : Limits) (work : Nat) (frame : Coverage.FramerLimit.Frame)
    (files : List (Coverage.Key × List UInt8)) (maximumBytes : Nat) (certificate : String) :
    Except ModelError Unit :=
  match frame files maximumBytes with
  | .error problem => .error (.input problem)
  | .ok bundle =>
    match Coverage.expand bundle Coverage.BundleV8.bundleFuel with
    | .error problem => .error (.expand problem)
    | .ok items =>
      if Coverage.FramerV2.wellShaped bundle Coverage.BundleV8.bundleFuel then do
        let model ← readModelJ limits certificate (source (Coverage.declarationsOf bundle items))
        plan limits work model (oldBound model.base (source (Coverage.declarationsOf bundle items)))
          (fun fuel => namedJoin fuel model (source (Coverage.declarationsOf bundle items))
            (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)))
          (fun fuel => namedOld fuel model.base (source (Coverage.declarationsOf bundle items))
            (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)))
      else .error .shape

theorem acceptsBundleV3_holds {limits : Limits} {work : Nat} {frame : Coverage.FramerLimit.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    {bundle : Coverage.Bundle} {items : List Coverage.Item} {model : CModel}
    (accepted : acceptsBundleV3 limits work frame files maximumBytes certificate = .ok ())
    (framed : frame files maximumBytes = .ok bundle)
    (expanded : Coverage.expand bundle Coverage.BundleV8.bundleFuel = .ok items)
    (read : readModelJ limits certificate (source (Coverage.declarationsOf bundle items)) = .ok model) :
    (∀ formula ∈ source (Coverage.declarationsOf bundle items), ∀ valuation,
      formula.Holds model.lookup.interpretation valuation) ∧
      Apart model.lookup.interpretation (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)) := by
  unfold acceptsBundleV3 at accepted
  simp only [framed, expanded] at accepted
  split at accepted
  · obtain ⟨found, readRun, rest⟩ := bind_ok accepted
    rw [read] at readRun
    cases readRun
    exact plan_sound (P := fun interpretation =>
        (∀ formula ∈ source (Coverage.declarationsOf bundle items), ∀ valuation,
          formula.Holds interpretation valuation) ∧
        Apart interpretation (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)))
      (fun _ fastOk => namedJoin_holds fastOk) (fun _ oldOk => namedOld_holds oldOk) rest
  · cases accepted

theorem acceptsBundleV3_satisfiable {limits : Limits} {work : Nat} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsBundleV3 limits work Coverage.BundleLimit.limited files maximumBytes certificate = .ok ()) :
    Coverage.FramerLimit.ByteBundleSatisfiable Coverage.BundleLimit.limitedSpecification files maximumBytes
      Coverage.BundleV8.bundleFuel := by
  rw [← Coverage.BundleLimit.limited_eq]
  have run := accepted
  unfold acceptsBundleV3 at run
  split at run
  · cases run
  · rename_i bundle framed
    split at run
    · cases run
    · rename_i items expanded
      split at run
      · rename_i shaped
        obtain ⟨model, read, _⟩ := bind_ok run
        obtain ⟨holds, apart⟩ := acceptsBundleV3_holds accepted framed expanded read
        exact ⟨bundle, items, framed, shaped, expanded, model.lookup.Element, inferInstance,
          model.lookup.interpretation, holds, apart⟩
      · cases run

theorem acceptsBundleV3_eq {limits : Limits} {work : Nat} {frame : Coverage.FramerLimit.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    (old : oldFormatJ certificate = true)
    (finished : acceptsBundle { limits with maximumWork := limits.maximumWork - work } frame files maximumBytes
      certificate ≠ .error .work) :
    acceptsBundleV3 limits work frame files maximumBytes certificate =
      acceptsBundle limits frame files maximumBytes certificate := by
  unfold acceptsBundleV3 acceptsBundle at *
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
        simp only [readModelJ_old old]
        generalize readModel limits certificate (source (Coverage.declarationsOf bundle items)) = read at finished ⊢
        cases read with
        | error problem => rfl
        | ok model =>
          dsimp only [bind, Except.bind, Except.map] at finished ⊢
          exact plan_embed limits work model _ _
            (fun fuel => namedOld fuel model (source (Coverage.declarationsOf bundle items))
              (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)))
            (named_settleJ model _ _ _ _) (fun fuel extra finished => namedOld_more model _ _ fuel extra finished)
            finished
      · simp [shaped]

theorem acceptsBundleV3_settle {limits : Limits} {work : Nat} {frame : Coverage.FramerLimit.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    (old : oldFormatJ certificate = true)
    (finished : acceptsBundle limits frame files maximumBytes certificate ≠ .error .work) :
    acceptsBundleV3 limits work frame files maximumBytes certificate =
        acceptsBundle limits frame files maximumBytes certificate ∨
      acceptsBundleV3 limits work frame files maximumBytes certificate = .error .work := by
  unfold acceptsBundleV3 acceptsBundle at *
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
        simp only [readModelJ_old old]
        generalize readModel limits certificate (source (Coverage.declarationsOf bundle items)) = read at finished ⊢
        cases read with
        | error problem => exact Or.inl rfl
        | ok model =>
          dsimp only [bind, Except.bind, Except.map] at finished ⊢
          exact plan_settle limits work model _ _
            (fun fuel => namedOld fuel model (source (Coverage.declarationsOf bundle items))
              (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)))
            (named_settleJ model _ _ _ _) (fun fuel extra finished => namedOld_more model _ _ fuel extra finished)
            finished
      · left
        simp [shaped]

/-! Signed bundle without a selected conjecture. -/

def acceptsInputsV3 (limits : Limits) (work : Nat) (frame : Roles.Bundle.V3.Frame)
    (files : List (Coverage.Key × List UInt8)) (maximumBytes : Nat) (certificate : String) :
    Except ModelError Unit := do
  let read ← readRoles frame files maximumBytes
  if (Roles.Bundle.goalItems read.1 read.2).isEmpty then do
    let model ← readModelJ limits certificate (roleStatements read.1 read.2)
    plan limits work model (oldBound model.base ((Roles.positiveInputs (Roles.Bytes.source
        (Roles.Bundle.entriesOf read.1 read.2))).map Roles.Declaration.original))
      (fun fuel => namedJoin fuel model ((Roles.positiveInputs (Roles.Bytes.source
        (Roles.Bundle.entriesOf read.1 read.2))).map Roles.Declaration.original)
        (Roles.Bundle.V2.objectsOf read.1 read.2))
      (fun fuel => namedOld fuel model.base ((Roles.positiveInputs (Roles.Bytes.source
        (Roles.Bundle.entriesOf read.1 read.2))).map Roles.Declaration.original)
        (Roles.Bundle.V2.objectsOf read.1 read.2))
  else .error .goalsPresent

theorem acceptsInputsV3_holds {limits : Limits} {work : Nat} {frame : Roles.Bundle.V3.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    {read : Roles.Bundle.RoleBundle × List Coverage.Item} {model : CModel}
    (accepted : acceptsInputsV3 limits work frame files maximumBytes certificate = .ok ())
    (readRun : readRoles frame files maximumBytes = .ok read)
    (modelRun : readModelJ limits certificate (roleStatements read.1 read.2) = .ok model) :
    (∀ formula ∈ (Roles.positiveInputs (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
      Roles.Declaration.original, ∀ valuation, formula.Holds model.lookup.interpretation valuation) ∧
      Apart model.lookup.interpretation (Roles.Bundle.V2.objectsOf read.1 read.2) := by
  unfold acceptsInputsV3 at accepted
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
      (fun _ fastOk => namedJoin_holds fastOk) (fun _ oldOk => namedOld_holds oldOk) rest
  · cases rest

theorem acceptsInputsV3_satisfiable {limits : Limits} {work : Nat} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsInputsV3 limits work Roles.Bundle.V3.limited files maximumBytes certificate = .ok ()) :
    Roles.Bundle.V3.ByteInputsSatisfiable Roles.Bundle.V3.limitedSpecification files maximumBytes
      Roles.Bundle.bundleFuel := by
  rw [← Roles.Bundle.V3.limited_eq]
  have run := accepted
  unfold acceptsInputsV3 at run
  obtain ⟨read, readRun, rest⟩ := bind_ok run
  have expanded := readRoles_expanded readRun
  split at rest
  · rename_i empty
    obtain ⟨model, modelRun, _⟩ := bind_ok rest
    obtain ⟨holds, apart⟩ := acceptsInputsV3_holds accepted readRun modelRun
    refine ⟨read.1, read.2, expanded, List.isEmpty_iff.mp empty, model.lookup.Element, inferInstance,
      model.lookup.interpretation, apart, ?_⟩
    intro declaration member
    exact holds declaration.original (List.mem_map_of_mem member)
  · cases rest

theorem acceptsInputsV3_eq {limits : Limits} {work : Nat} {frame : Roles.Bundle.V3.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    (old : oldFormatJ certificate = true)
    (finished : acceptsInputs { limits with maximumWork := limits.maximumWork - work } frame files maximumBytes
      certificate ≠ .error .work) :
    acceptsInputsV3 limits work frame files maximumBytes certificate =
      acceptsInputs limits frame files maximumBytes certificate := by
  unfold acceptsInputsV3 acceptsInputs at *
  generalize readRoles frame files maximumBytes = roles at finished ⊢
  cases roles with
  | error problem => rfl
  | ok read =>
    dsimp only [bind, Except.bind] at finished ⊢
    by_cases empty : (Roles.Bundle.goalItems read.1 read.2).isEmpty = true
    · simp only [empty, ↓reduceIte] at finished ⊢
      simp only [readModel_work] at finished
      simp only [readModelJ_old old]
      generalize readModel limits certificate (roleStatements read.1 read.2) = model at finished ⊢
      cases model with
      | error problem => rfl
      | ok model =>
        dsimp only [bind, Except.bind, Except.map] at finished ⊢
        exact plan_embed limits work model _ _
          (fun fuel => namedOld fuel model ((Roles.positiveInputs (Roles.Bytes.source
            (Roles.Bundle.entriesOf read.1 read.2))).map Roles.Declaration.original)
            (Roles.Bundle.V2.objectsOf read.1 read.2))
          (named_settleJ model _ _ _ _) (fun fuel extra finished => namedOld_more model _ _ fuel extra finished) finished
    · simp [empty]

theorem acceptsInputsV3_settle {limits : Limits} {work : Nat} {frame : Roles.Bundle.V3.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    (old : oldFormatJ certificate = true)
    (finished : acceptsInputs limits frame files maximumBytes certificate ≠ .error .work) :
    acceptsInputsV3 limits work frame files maximumBytes certificate =
        acceptsInputs limits frame files maximumBytes certificate ∨
      acceptsInputsV3 limits work frame files maximumBytes certificate = .error .work := by
  unfold acceptsInputsV3 acceptsInputs at *
  generalize readRoles frame files maximumBytes = roles at finished ⊢
  cases roles with
  | error problem => exact Or.inl rfl
  | ok read =>
    dsimp only [bind, Except.bind] at finished ⊢
    by_cases empty : (Roles.Bundle.goalItems read.1 read.2).isEmpty = true
    · simp only [empty, ↓reduceIte] at finished ⊢
      simp only [readModelJ_old old]
      generalize readModel limits certificate (roleStatements read.1 read.2) = model at finished ⊢
      cases model with
      | error problem => exact Or.inl rfl
      | ok model =>
        dsimp only [bind, Except.bind, Except.map] at finished ⊢
        exact plan_settle limits work model _ _
          (fun fuel => namedOld fuel model ((Roles.positiveInputs (Roles.Bytes.source
            (Roles.Bundle.entriesOf read.1 read.2))).map Roles.Declaration.original)
            (Roles.Bundle.V2.objectsOf read.1 read.2))
          (named_settleJ model _ _ _ _) (fun fuel extra finished => namedOld_more model _ _ fuel extra finished) finished
    · left
      simp [empty]

/-! Signed bundle with selected conjectures: a countermodel for the conjecture with this index. -/

def acceptsGoalV3 (limits : Limits) (work : Nat) (frame : Roles.Bundle.V3.Frame)
    (files : List (Coverage.Key × List UInt8)) (maximumBytes index : Nat) (certificate : String) :
    Except ModelError Coverage.Item := do
  let read ← readRoles frame files maximumBytes
  match (Roles.Bundle.goalItems read.1 read.2)[index]? with
  | none => .error .noGoal
  | some pair => do
    let model ← readModelJ limits certificate (roleStatements read.1 read.2)
    plan limits work model (oldBound model.base ((Roles.premises (Roles.Bytes.source
        (Roles.Bundle.entriesOf read.1 read.2))).map Roles.Declaration.original ++ [pair.2.original.body.formula]))
      (fun fuel => goalJoin fuel model ((Roles.premises (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
        Roles.Declaration.original) pair.2.original.body.formula (Roles.Bundle.V2.objectsOf read.1 read.2) pair.1)
      (fun fuel => goalOld fuel model.base ((Roles.premises (Roles.Bytes.source
        (Roles.Bundle.entriesOf read.1 read.2))).map Roles.Declaration.original) pair.2.original.body.formula
        (Roles.Bundle.V2.objectsOf read.1 read.2) pair.1)

theorem acceptsGoalV3_holds {limits : Limits} {work : Nat} {frame : Roles.Bundle.V3.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String}
    {item : Coverage.Item} {read : Roles.Bundle.RoleBundle × List Coverage.Item}
    {pair : Coverage.Item × Roles.Bytes.Entry} {model : CModel}
    (accepted : acceptsGoalV3 limits work frame files maximumBytes index certificate = .ok item)
    (readRun : readRoles frame files maximumBytes = .ok read)
    (selected : (Roles.Bundle.goalItems read.1 read.2)[index]? = some pair)
    (modelRun : readModelJ limits certificate (roleStatements read.1 read.2) = .ok model) :
    item = pair.1 ∧ (∀ formula ∈ (Roles.premises (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
      Roles.Declaration.original, ∀ valuation, formula.Holds model.lookup.interpretation valuation) ∧
      Apart model.lookup.interpretation (Roles.Bundle.V2.objectsOf read.1 read.2) ∧
      ¬ ∀ valuation, pair.2.original.body.formula.Holds model.lookup.interpretation valuation := by
  unfold acceptsGoalV3 at accepted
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
    (fun _ fastOk => goalJoin_holds fastOk) (fun _ oldOk => goalOld_holds oldOk) rest

theorem acceptsGoalV3_countermodel {limits : Limits} {work : Nat} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes index : Nat} {certificate : String} {item : Coverage.Item}
    (accepted : acceptsGoalV3 limits work Roles.Bundle.V3.limited files maximumBytes index certificate = .ok item) :
    Roles.Bundle.V3.GoalCountermodel Roles.Bundle.V3.limitedSpecification files maximumBytes
      Roles.Bundle.bundleFuel item := by
  rw [← Roles.Bundle.V3.limited_eq]
  have run := accepted
  unfold acceptsGoalV3 at run
  obtain ⟨read, readRun, rest⟩ := bind_ok run
  have expanded := readRoles_expanded readRun
  split at rest
  · cases rest
  · rename_i pair selected
    obtain ⟨model, modelRun, _⟩ := bind_ok rest
    obtain ⟨same, holds, apart, refuted⟩ := acceptsGoalV3_holds accepted readRun selected modelRun
    subst same
    refine ⟨read.1, read.2, pair.2, expanded, List.mem_of_getElem? selected, model.lookup.Element, inferInstance,
      model.lookup.interpretation, apart, ?_, refuted⟩
    intro declaration member
    exact holds declaration.original (List.mem_map_of_mem member)

/-- The SZS CounterSatisfiable statement from one accepted countermodel. -/
theorem acceptsGoalV3_counterSatisfiable {limits : Limits} {work : Nat} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes index : Nat} {certificate : String} {item : Coverage.Item}
    (accepted : acceptsGoalV3 limits work Roles.Bundle.V3.limited files maximumBytes index certificate = .ok item) :
    Roles.Bundle.V3.ByteCounterSatisfiable Roles.Bundle.V3.limitedSpecification files maximumBytes
      Roles.Bundle.bundleFuel :=
  ⟨item, acceptsGoalV3_countermodel accepted⟩

theorem acceptsGoalV3_eq {limits : Limits} {work : Nat} {frame : Roles.Bundle.V3.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String}
    (old : oldFormatJ certificate = true)
    (finished : acceptsGoal { limits with maximumWork := limits.maximumWork - work } frame files maximumBytes index
      certificate ≠ .error .work) :
    acceptsGoalV3 limits work frame files maximumBytes index certificate =
      acceptsGoal limits frame files maximumBytes index certificate := by
  unfold acceptsGoalV3 acceptsGoal at *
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
      simp only [readModelJ_old old]
      generalize readModel limits certificate (roleStatements read.1 read.2) = model at finished ⊢
      cases model with
      | error problem => rfl
      | ok model =>
        dsimp only [bind, Except.bind, Except.map] at finished ⊢
        exact plan_embed limits work model _ _
          (fun fuel => goalOld fuel model ((Roles.premises (Roles.Bytes.source
            (Roles.Bundle.entriesOf read.1 read.2))).map Roles.Declaration.original) pair.2.original.body.formula
            (Roles.Bundle.V2.objectsOf read.1 read.2) pair.1)
          (goal_settleJ model _ _ _ _ _ _) (fun fuel extra finished => goalOld_more model _ _ _ _ fuel extra finished)
          finished

theorem acceptsGoalV3_settle {limits : Limits} {work : Nat} {frame : Roles.Bundle.V3.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String}
    (old : oldFormatJ certificate = true)
    (finished : acceptsGoal limits frame files maximumBytes index certificate ≠ .error .work) :
    acceptsGoalV3 limits work frame files maximumBytes index certificate =
        acceptsGoal limits frame files maximumBytes index certificate ∨
      acceptsGoalV3 limits work frame files maximumBytes index certificate = .error .work := by
  unfold acceptsGoalV3 acceptsGoal at *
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
      simp only [readModelJ_old old]
      generalize readModel limits certificate (roleStatements read.1 read.2) = model at finished ⊢
      cases model with
      | error problem => exact Or.inl rfl
      | ok model =>
        dsimp only [bind, Except.bind, Except.map] at finished ⊢
        exact plan_settle limits work model _ _
          (fun fuel => goalOld fuel model ((Roles.premises (Roles.Bytes.source
            (Roles.Bundle.entriesOf read.1 read.2))).map Roles.Declaration.original) pair.2.original.body.formula
            (Roles.Bundle.V2.objectsOf read.1 read.2) pair.1)
          (goal_settleJ model _ _ _ _ _ _) (fun fuel extra finished => goalOld_more model _ _ _ _ fuel extra finished)
          finished

end Fang.TptpCandidate.FullFof.Model.Fast
