/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Named signed goal documents with original roles, negated goal and SAP group. -/
import NamedSignedModelsDepth
import NamedGoalDocument
import NamedDocument
import FangFastWellFormed

namespace Fang.TptpCandidate.GoalDocument.NamedDepth
open Fang.TptpCandidate.FullFof Fang.TptpCandidate.Roles.Numeric Fang.TptpCandidate.Roles.Signed
open Fang.TptpCandidate.Roles.Signed.DepthNamed
open Fang.QuantifiedEqualityTstp Fang.TstpText
open FangQuantifiedEqualityReplay (bind_success mapError_success)

abbrev GoalOutput := Named.GoalOutput
abbrev GoalBuildError := Named.GoalBuildError

def GoalWellFormed (replay : Roles.Signed.SignedPrepared) (certificate : Fang.Equality.Ordered.Certificate) : Bool :=
  replay.problem.all (Fang.EqualityCertificateInput.clauseWellFormed replay.functionArities replay.predicateArities) &&
    Fang.EqualityOrderedCertificateInput.certificateWellFormed replay.functionArities replay.predicateArities certificate

/-- `GoalWellFormed` with the problem checked by `FangFastWellFormed.problemWellFormed`. -/
def GoalWellFormedFast (replay : Roles.Signed.SignedPrepared) (certificate : Fang.Equality.Ordered.Certificate) : Bool :=
  FangFastWellFormed.problemWellFormed replay.functionArities replay.predicateArities replay.problem &&
    Fang.EqualityOrderedCertificateInput.certificateWellFormed replay.functionArities replay.predicateArities certificate

/-- Compiled code calls `GoalWellFormedFast` for `GoalWellFormed`: equal on every argument. -/
@[csimp] theorem GoalWellFormed_eq_fast : @GoalWellFormed = @GoalWellFormedFast := by
  funext replay certificate
  simp only [GoalWellFormed, GoalWellFormedFast, FangFastWellFormed.problemWellFormed_eq]

/-- The signed prepare for goal `index`, then the envelope decoder, signature
    gate and ordered step checker of `DepthNamed.acceptsGoalNamed`, keeping the checked clauses. -/
def buildGoal (limit maxDepth : Nat) (bytes : List UInt8) (maximumBytes index : Nat) (proof : String) (limits : FangOriginalReplay.Limits)
    (threshold maximumPredicates maximumLiterals : Aeneas.Std.Usize) : Except GoalBuildError GoalOutput :=
  match DepthNamed.prepareGoalNamed limit maxDepth bytes maximumBytes index limits threshold maximumPredicates maximumLiterals with
  | .error reason => .error (.replay reason)
  | .ok prepared =>
    match Integration.decodeV8 proof with
    | .error reason => .error (.certificate reason)
    | .ok certificate =>
      if GoalWellFormed prepared.replay certificate then
        match retain prepared.replay.problem certificate with
        | .error reason => .error (.inference reason)
        | .ok clauses => .ok ⟨prepared, certificate, clauses⟩
      else .error .signature

theorem buildGoal_witness {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals output}
    (success : buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output) :
    DepthNamed.prepareGoalNamed limit maxDepth bytes maximumBytes index limits threshold maximumPredicates maximumLiterals = .ok output.prepared ∧
      Integration.decodeV8 proof = .ok output.certificate ∧
      GoalWellFormed output.prepared.replay output.certificate = true ∧
      retain output.prepared.replay.problem output.certificate = .ok output.clauses := by
  cases preparedRun : DepthNamed.prepareGoalNamed limit maxDepth bytes maximumBytes index limits threshold maximumPredicates maximumLiterals with
  | error reason => simp [buildGoal, preparedRun] at success
  | ok prepared =>
    cases decoded : Integration.decodeV8 proof with
    | error reason => simp [buildGoal, preparedRun, decoded] at success
    | ok certificate =>
      by_cases valid : GoalWellFormed prepared.replay certificate = true
      · cases retained : retain prepared.replay.problem certificate with
        | error reason => simp [buildGoal, preparedRun, decoded, valid, retained] at success
        | ok clauses =>
          simp [buildGoal, preparedRun, decoded, valid, retained] at success
          subst success
          exact ⟨rfl, rfl, valid, retained⟩
      · simp [buildGoal, preparedRun, decoded, valid] at success

theorem buildGoal_check {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals output}
    (success : buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output) :
    Fang.Equality.Ordered.check output.prepared.replay.problem output.certificate = .ok () := by
  rw [← retain_erases, (buildGoal_witness success).2.2.2]
  rfl

/-- A successful goal build is an accepted `DepthNamed.acceptsGoalNamed` pair. Only this direction is proved. -/
theorem buildGoal_accepts {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals output}
    (success : buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output) :
    DepthNamed.acceptsGoalNamed limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok () := by
  obtain ⟨preparedRun, decoded, wellFormed, _⟩ := buildGoal_witness success
  simp only [GoalWellFormed, Bool.and_eq_true] at wellFormed
  simp [DepthNamed.acceptsGoalNamed, Integration.checkProblem, preparedRun, decoded, wellFormed, buildGoal_check success,
    Except.mapError, bind, Except.bind]

/-- Entailment endpoint: the original premises entail the selected original conjecture. -/
theorem buildGoal_entails {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals output}
    (success : buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output) :
    ∃ values, Roles.Bytes.ByteParsed bytes maximumBytes values ∧ Roles.Bytes.Closed values ∧
      output.prepared.goal ∈ Roles.goals (Roles.Bytes.source values) ∧
      ∀ (D : Type) (_ : Nonempty D) (model : Fang.Source.Interpretation D),
        Roles.AllHold (Roles.Bytes.sentence (D := D)) (Roles.premises (Roles.Bytes.source values)) model →
          Roles.Bytes.sentence model output.prepared.goal.original := by
  obtain ⟨prepared, run, entails⟩ := DepthNamed.acceptsGoalNamed_entails (buildGoal_accepts success)
  have same : prepared = output.prepared := Except.ok.inj (run.symm.trans (buildGoal_witness success).1)
  subst same
  exact entails

/-! Clause rows. The row theorems take a successful `build`; these
    take a successful `buildGoal` and repeat the same proofs over `retain`. -/

/-- The derivation part reads the prepared problem and the retained rows. The
    original tables are the signed input's complete tables. -/
def expandedOutput (output : GoalOutput) : Expanded.Output :=
  ⟨⟨Roles.Signed.tables output.prepared.replay.input, output.prepared.replay.problem,
    output.prepared.replay.functionArities, output.prepared.replay.predicateArities⟩,
    output.certificate, output.clauses⟩

theorem goal_rows {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals output}
    (success : buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output) :
    Derivation.Checked output.prepared.replay.problem [] (Expanded.rows (expandedOutput output)) ∧
      (Expanded.rows (expandedOutput output)).map Prod.snd = output.clauses := by
  obtain ⟨checkedSteps, _, _, _⟩ := retain_witness (buildGoal_witness success).2.2.2
  obtain ⟨values, checked, sameSteps, sameClauses⟩ := Derivation.checkSteps_rows checkedSteps
  simp only [List.nil_append] at sameClauses
  have paired : Expanded.rows (expandedOutput output) = values := by
    show output.certificate.steps.zip output.clauses = values
    rw [← sameSteps, ← sameClauses, Derivation.zip_projections]
  exact ⟨paired.symm ▸ checked, by simpa [paired] using sameClauses⟩

theorem goal_row_checked {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals output}
    (success : buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output)
    {leading value rest} (position : Expanded.rows (expandedOutput output) = leading ++ value :: rest) :
    Fang.Equality.Ordered.checkStep output.prepared.replay.problem (leading.map Prod.snd) value.1 = .ok value.2 := by
  have checked := (goal_rows success).1
  rw [position] at checked
  simpa using checked.row

/-- The last retained row is the empty clause. -/
theorem goal_final_row_empty {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals output}
    (built : buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output) :
    ((Expanded.rows (expandedOutput output))[output.certificate.final]?).map Prod.snd = some [] ∧
      output.certificate.final + 1 = (Expanded.rows (expandedOutput output)).length := by
  obtain ⟨_, _, last, empty⟩ := retain_witness (buildGoal_witness built).2.2.2
  have clauses := (goal_rows built).2
  have clausesLength := congrArg List.length clauses
  simp only [List.length_map] at clausesLength
  refine ⟨?_, by rw [clausesLength]; exact last⟩
  rw [← clauses] at empty
  simpa using empty

/-- Each printed clause row follows from its parent rows; an input row from the
    prepared problem, which the group row states. -/
theorem goal_row_local {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals output}
    (built : buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output)
    {leading : List Derivation.Row} {value : Derivation.Row} {rest : List Derivation.Row}
    (position : Expanded.rows (expandedOutput output) = leading ++ value :: rest)
    {names : Fang.QuantifiedEqualityTstp.Body.Names} {named : List EqualitySource.Literal}
    (same : Fang.QuantifiedEqualityTstp.Body.NamedClause names value.2 named)
    {D : Type} (model : Fang.Source.Interpretation D) (label : String)
    (parentsPrinted : ∀ parent ∈ value.1.parents, ∀ row, leading[parent]? = some row →
      ∃ parentNamed, Fang.QuantifiedEqualityTstp.Body.NamedClause names row.2 parentNamed)
    (parents : ∀ parent ∈ value.1.parents, ∀ row, leading[parent]? = some row →
      ∀ parentNamed, Fang.QuantifiedEqualityTstp.Body.NamedClause names row.2 parentNamed →
        (EqualitySource.Clause.mk "" parentNamed).Valid model)
    (group : ∀ index, value.1 = .input index →
      Fang.Equality.models (tableModel names.view model) output.prepared.replay.problem) :
    (EqualitySource.Clause.mk label named).Valid model := by
  rw [Group.namedClause_valid_iff same model label]
  apply Local.step_local (goal_row_checked built position) (tableModel names.view model)
  · intro parent member clause found
    rw [List.getElem?_map] at found
    cases rowAt : leading[parent]? with
    | none => simp [rowAt] at found
    | some row =>
      simp only [rowAt, Option.map_some, Option.some.injEq] at found
      subst clause
      obtain ⟨parentNamed, parentSame⟩ := parentsPrinted parent member row rowAt
      exact (Group.namedClause_valid_iff parentSame model "").mp
        (parents parent member row rowAt parentNamed parentSame)
  · intro index isInput clause found
    exact group index isInput clause (List.mem_iff_getElem?.mpr ⟨index, found⟩)

/-! SAP for the goal task. -/

/-- The model direction of the signed replay: a model of the task gives a model
    of the prepared problem. The chain is the one in `replayTask_check_unsat`,
    stopped before the checker step. -/
def GoalCountermodel (bytes : List UInt8) (maximumBytes : Nat)
    (goal : Roles.Declaration Fang.TptpCandidate.Name FullFof.Formula) : Prop :=
  ∃ values, Roles.Bytes.ByteParsed bytes maximumBytes values ∧
    ∃ (D : Type) (_ : Nonempty D) (model : Fang.Source.Interpretation D),
      Roles.AllHold (Roles.Bytes.sentence (D := D)) (Roles.premises (Roles.Bytes.source values)) model ∧
        ¬ Roles.Bytes.sentence model goal.original

/-- SAP for the goal task: if some model of the original premises falsifies the
    selected goal, the printed group formula holds in some source model. -/
theorem goal_group_sap {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals output}
    (built : buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output)
    {functions names} (named : NamedExport.attach (expandedOutput output) functions = .ok names)
    {formula} (formulaRun : Group.groupFormula names output.prepared.replay.problem = .ok formula)
    (countermodel : GoalCountermodel bytes maximumBytes output.prepared.goal) :
    ∃ (D : Type) (_ : Nonempty D) (model : Fang.Source.Interpretation D),
      ∀ valuation, formula.Holds model valuation := by
  obtain ⟨preparedRun, _, wellFormed, _⟩ := buildGoal_witness built
  simp only [GoalWellFormed, Bool.and_eq_true] at wellFormed
  obtain ⟨D, nonempty, model, holds⟩ := DepthNamed.prepareGoalNamed_models preparedRun countermodel
  have namedHolds := NamedExport.namedModel_models (prepared := ⟨output.prepared.replay.problem,
    output.prepared.replay.functionArities, output.prepared.replay.predicateArities⟩)
    (NamedExport.attach_spec named) wellFormed.1 model holds
  exact ⟨D, nonempty, Expanded.namedModel names model,
    ((Group.groupFormula_spec formulaRun).2.2 (Expanded.namedModel names model)).mpr namedHolds⟩

/-! The negated goal and the countermodel hypothesis. -/

/-- The decoded entry of the selected goal: a FOF conjecture whose formula is the goal. -/
theorem goal_entry {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals output values}
    (built : buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output)
    (decoded : Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes = .ok values) :
    ∃ entry ∈ values, entry.role = .conjecture ∧ entry.original.name = output.prepared.goal.metadata ∧
      entry.original.body = .fof output.prepared.goal.original := by
  obtain ⟨other, parsed, _, member, _⟩ := buildGoal_entails built
  have sources := Roles.Bytes.byteParsed_source_unique parsed (Roles.Bytes.decodeUpToD_grammar decoded)
  rw [sources] at member
  obtain ⟨inSource, role⟩ := Roles.goal_member.mp member
  unfold Roles.Bytes.source at inSource
  obtain ⟨entry, present, same⟩ := List.mem_map.mp inSource
  have entryRole : entry.role = .conjecture := by
    rw [← same] at role
    exact role
  obtain ⟨formula, body⟩ := Roles.Bytes.decodeUpToD_goals_fof decoded entry present entryRole
  refine ⟨entry, present, entryRole, by rw [← same], ?_⟩
  rw [← same]
  show entry.original.body = .fof entry.original.body.formula
  simp only [body, FullFof.Body.formula]

/-- The selected goal is a closed formula. -/
theorem goal_closed {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals output}
    (built : buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output) :
    output.prepared.goal.original.Within [] := by
  obtain ⟨values, _, _, _, _, _, decoded, _⟩ := DepthNamed.prepareGoalNamed_witness (buildGoal_witness built).1
  obtain ⟨entry, present, _, _, body⟩ := goal_entry built decoded
  have closed := Roles.Bytes.decodeUpToD_closed decoded entry present
  rw [body] at closed
  exact closed

/-- The hypothesis of `goal_group_sap` says that some model of the original
    premises makes the formula of the printed negated row true: for the closed
    goal, failure of the goal is truth of its negation (`named_failure_iff`). -/
theorem goalCountermodel_negated {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals output}
    (built : buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output) :
    GoalCountermodel bytes maximumBytes output.prepared.goal ↔
      ∃ values, Roles.Bytes.ByteParsed bytes maximumBytes values ∧
        ∃ (D : Type) (_ : Nonempty D) (model : Fang.Source.Interpretation D),
          Roles.AllHold (Roles.Bytes.sentence (D := D)) (Roles.premises (Roles.Bytes.source values)) model ∧
            Roles.Bytes.sentence model (.neg output.prepared.goal.original) := by
  have closed := goal_closed built
  constructor
  · rintro ⟨values, parsed, D, inhabited, model, holds, fails⟩
    have := inhabited
    exact ⟨values, parsed, D, inhabited, model, holds, (named_failure_iff model closed).mp fails⟩
  · rintro ⟨values, parsed, D, inhabited, model, holds, negated⟩
    have := inhabited
    exact ⟨values, parsed, D, inhabited, model, holds, (named_failure_iff model closed).mpr negated⟩

/-! The document. -/

/-- The parents of the group row: the premise entries in source order, then the negated goal. -/
def groupParents (values : List Roles.Bytes.Entry) (negatedLabel : String) : List Fang.TptpCandidate.Name :=
  (GoalRows.premiseEntries values).map (fun entry => entry.original.name) ++ [.atom negatedLabel]

/-- The document text of a built goal task and its decoded declarations. -/
def goalDocumentOf (output : GoalOutput) (values : List Roles.Bytes.Entry) (file : String)
    (functions : Body.Names) (negatedLabel groupLabel : String) (labels : List String) :
    Except String String := do
  let names ← NamedExport.attach (expandedOutput output) functions
  if (GoalRows.goalNames (values.map (fun entry => entry.original.name)) negatedLabel groupLabel labels).Nodup then
    let rows ← values.mapM (GoalRows.entryRow file)
    let negated ← GoalRows.negatedRow negatedLabel output.prepared.goal.metadata output.prepared.goal.original
    let parents ← (groupParents values negatedLabel).mapM Expanded.parentText
    let group ← Expanded.sapRow names output.prepared.replay.problem groupLabel parents
    let rowTexts ← Rows.render names groupLabel labels (Expanded.rows (expandedOutput output))
    Expanded.capText (String.join (rows.map (· ++ "\n")) ++ negated ++ "\n" ++ group ++ String.join rowTexts)
  else .error "export-error: document names are not distinct"

/-- `goalDocumentOf` with the distinct-names test made by `FangFastNodup.nodupNames`. -/
def goalDocumentOfFast (output : GoalOutput) (values : List Roles.Bytes.Entry) (file : String)
    (functions : Body.Names) (negatedLabel groupLabel : String) (labels : List String) :
    Except String String := do
  let names ← NamedExport.attach (expandedOutput output) functions
  if FangFastNodup.nodupNames
      (GoalRows.goalNames (values.map (fun entry => entry.original.name)) negatedLabel groupLabel labels) then
    let rows ← values.mapM (GoalRows.entryRow file)
    let negated ← GoalRows.negatedRow negatedLabel output.prepared.goal.metadata output.prepared.goal.original
    let parents ← (groupParents values negatedLabel).mapM Expanded.parentText
    let group ← Expanded.sapRow names output.prepared.replay.problem groupLabel parents
    let rowTexts ← Rows.render names groupLabel labels (Expanded.rows (expandedOutput output))
    Expanded.capText (String.join (rows.map (· ++ "\n")) ++ negated ++ "\n" ++ group ++ String.join rowTexts)
  else .error "export-error: document names are not distinct"

/-- Compiled code calls `goalDocumentOfFast` for `goalDocumentOf`: equal on every argument. -/
@[csimp] theorem goalDocumentOf_eq_fast : @goalDocumentOf = @goalDocumentOfFast := by
  funext output values file functions negatedLabel groupLabel labels
  simp only [goalDocumentOf, goalDocumentOfFast, FangFastNodup.ite_nodupNames]

def goalDocument (limit maxDepth : Nat) (bytes : List UInt8) (maximumBytes index : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Aeneas.Std.Usize) (file : String)
    (functions : Body.Names) (negatedLabel groupLabel : String) (labels : List String) :
    Except String String := do
  let output ← (buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals).mapError
    (fun _ => "export-error: the goal task is not accepted")
  let values ← (Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes).mapError (fun _ => "export-error: input does not decode")
  goalDocumentOf output values file functions negatedLabel groupLabel labels

/-- The premise entries are the premises of the decoded source, in source order. -/
theorem premiseEntries_names (values : List Roles.Bytes.Entry) :
    (GoalRows.premiseEntries values).map (fun entry => entry.original.name) =
      (Roles.premises (Roles.Bytes.source values)).map Roles.Declaration.metadata := by
  simp [GoalRows.premiseEntries, Roles.premises, Roles.Bytes.source, List.filter_map, Function.comp_def]

/-- What a successful goal document is made of. -/
theorem goalDocument_spec {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals file functions
    negatedLabel groupLabel labels text}
    (success : goalDocument limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals file functions
      negatedLabel groupLabel labels = .ok text) :
    ∃ output values names rows negated parents group rowTexts,
      buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output ∧
      Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes = .ok values ∧
      NamedExport.attach (expandedOutput output) functions = .ok names ∧
      (GoalRows.goalNames (values.map (fun entry => entry.original.name)) negatedLabel groupLabel labels).Nodup ∧
      GoalRows.Paired (fun entry row => GoalRows.entryRow file entry = .ok row) values rows ∧
      GoalRows.negatedRow negatedLabel output.prepared.goal.metadata output.prepared.goal.original = .ok negated ∧
      (groupParents values negatedLabel).mapM Expanded.parentText = .ok parents ∧
      Expanded.sapRow names output.prepared.replay.problem groupLabel parents = .ok group ∧
      Rows.render names groupLabel labels (Expanded.rows (expandedOutput output)) = .ok rowTexts ∧
      text = String.join (rows.map (· ++ "\n")) ++ negated ++ "\n" ++ group ++ String.join rowTexts ∧
      text.utf8ByteSize ≤ Expanded.maximumDocumentBytes := by
  unfold goalDocument at success
  obtain ⟨output, outputRun, success⟩ := bind_success success
  obtain ⟨values, valuesRun, success⟩ := bind_success success
  unfold goalDocumentOf at success
  obtain ⟨names, namesRun, success⟩ := bind_success success
  split at success
  · rename_i distinct
    obtain ⟨rows, rowsRun, success⟩ := bind_success success
    obtain ⟨negated, negatedRun, success⟩ := bind_success success
    obtain ⟨parents, parentsRun, success⟩ := bind_success success
    obtain ⟨group, groupRun, success⟩ := bind_success success
    obtain ⟨rowTexts, renderRun, success⟩ := bind_success success
    obtain ⟨same, capped⟩ := Expanded.capText_ok success
    subst same
    exact ⟨output, values, names, rows, negated, parents, group, rowTexts, mapError_success outputRun,
      mapError_success valuesRun, namesRun, distinct, GoalRows.mapM_paired rowsRun, negatedRun, parentsRun,
      groupRun, renderRun, rfl, capped⟩
  · cases success

/-- A successful goal document: every decoded declaration is printed with its
    original role, all names of the document are distinct as TPTP names, the
    negated row reads as the negation of the selected conjecture's formula and
    cites that conjecture, the premises entail the conjecture, the last clause
    row is empty, and the text is at most 16 MiB. -/
theorem goalDocument_theorem {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals file functions
    negatedLabel groupLabel labels text}
    (success : goalDocument limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals file functions
      negatedLabel groupLabel labels = .ok text) :
    ∃ output values rows negated,
      buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output ∧
      Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes = .ok values ∧
      GoalRows.Paired (fun (entry : Roles.Bytes.Entry) row =>
        SourceRow.RowReads (GoalRows.roleWord entry.role) file row entry.original.name entry.original.body)
        values rows ∧
      (GoalRows.goalNames (values.map (fun entry => entry.original.name)) negatedLabel groupLabel labels).Nodup ∧
      (∃ entry ∈ values, entry.role = .conjecture ∧ entry.original.name = output.prepared.goal.metadata ∧
        entry.original.body = .fof output.prepared.goal.original) ∧
      GoalRows.NegatedReads negated (.atom negatedLabel) output.prepared.goal.metadata
        (.neg output.prepared.goal.original) ∧
      (∀ (D : Type) (_ : Nonempty D) (model : Fang.Source.Interpretation D),
        Roles.AllHold (Roles.Bytes.sentence (D := D)) (Roles.premises (Roles.Bytes.source values)) model →
          Roles.Bytes.sentence model output.prepared.goal.original) ∧
      ((Expanded.rows (expandedOutput output))[output.certificate.final]?).map Prod.snd = some [] ∧
      text.utf8ByteSize ≤ Expanded.maximumDocumentBytes := by
  obtain ⟨output, values, _, rows, negated, _, _, _, built, decoded, _, distinct, rowsRun, negatedRun, _, _, _,
    _, capped⟩ := goalDocument_spec success
  obtain ⟨other, parsed, _, _, entails⟩ := buildGoal_entails built
  have sameSource := Roles.Bytes.byteParsed_source_unique parsed (Roles.Bytes.decodeUpToD_grammar decoded)
  rw [sameSource] at entails
  exact ⟨output, values, rows, negated, built, decoded,
    GoalRows.Paired.imp (fun _ _ run => GoalRows.entryRow_reads run) rowsRun, distinct, goal_entry built decoded,
    GoalRows.negatedRow_reads negatedRun, entails, (goal_final_row_empty built).1, capped⟩

/-- The group row of a successful goal document: its parents are the premises of
    the decoded source in order, then the negated goal; its body has exactly one
    reading, a closed formula that holds in a source model exactly when the
    prepared problem holds in the model read through the printed names
    (`Group.groupFormula_spec`); and that reading has SAP for the goal task. -/
theorem goalDocument_group {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals file functions
    negatedLabel groupLabel labels text}
    (success : goalDocument limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals file functions
      negatedLabel groupLabel labels = .ok text) :
    ∃ output values names parents group quoted body formula,
      buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output ∧
      Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes = .ok values ∧
      NamedExport.attach (expandedOutput output) functions = .ok names ∧
      groupParents values negatedLabel =
        (Roles.premises (Roles.Bytes.source values)).map Roles.Declaration.metadata ++ [.atom negatedLabel] ∧
      Expanded.sapRow names output.prepared.replay.problem groupLabel parents = .ok group ∧
      group = Expanded.groupRowText quoted body (Expanded.groupAnnotation parents) ∧
      DataText (Expanded.groupAnnotation parents) (Expanded.sapDatum (groupParents values negatedLabel)) ∧
      Group.groupFormula names output.prepared.replay.problem = .ok formula ∧
      FormulaText.ParsesFormula (Source.Grammar.spelling body) formula ∧
      (∀ other, FormulaText.ParsesFormula (Source.Grammar.spelling body) other → other = formula) ∧
      formula.Within [] ∧
      (∀ {D : Type} (model : Fang.Source.Interpretation D),
        (∀ valuation, formula.Holds model valuation) ↔
          Fang.Equality.models (tableModel names.view model) output.prepared.replay.problem) ∧
      (GoalCountermodel bytes maximumBytes output.prepared.goal →
        ∃ (D : Type) (_ : Nonempty D) (model : Fang.Source.Interpretation D),
          ∀ valuation, formula.Holds model valuation) := by
  obtain ⟨output, values, names, _, _, parents, group, _, built, decoded, named, _, _, _, parentsRun, groupRun,
    _, _, _⟩ := goalDocument_spec success
  have printedGroup := groupRun
  unfold Expanded.sapRow at printedGroup
  obtain ⟨quoted, _, printedGroup⟩ := bind_success printedGroup
  obtain ⟨body, bodyRun, printedGroup⟩ := bind_success printedGroup
  obtain ⟨formula, formulaRun, parsed, _, unique, _⟩ := Group.groupText_spec bodyRun
  refine ⟨output, values, names, parents, group, quoted, body, formula, built, decoded, named, ?_, groupRun,
    (Except.ok.inj printedGroup).symm, Expanded.sap_annotation parentsRun, formulaRun, parsed, unique,
    (Group.groupFormula_spec formulaRun).2.1, (Group.groupFormula_spec formulaRun).2.2,
    goal_group_sap built named formulaRun⟩
  rw [groupParents, premiseEntries_names]

/-! The product entry. -/

/-- The negated-goal label, the group label and `count` clause-row labels, all
    starting with one stem that is a prefix of no taken name. -/
def goalLabels (taken : List String) (count : Nat) : String × String × List String :=
  let stem := Expanded.freshPrefix taken "f" "n"
  (stem ++ "0", stem ++ "1", (List.range count).map fun index => stem ++ toString (index + 2))

/-- The atom names of the decoded declarations. -/
def atomNames (values : List Roles.Bytes.Entry) : List String :=
  values.filterMap fun entry =>
    match entry.original.name with
    | .atom value => some value
    | .integer _ => none

def exportGoalLabels (values : List Roles.Bytes.Entry) (output : GoalOutput) : String × String × List String :=
  goalLabels (atomNames values) (Expanded.rows (expandedOutput output)).length

/-- The product entry for goal `index`: the linear lexer and role decoder, the
    original function table with fresh names for the added symbols
    (`NamedExport.outputNames`), generated labels, then `goalDocumentOf`. -/
def exportGoalDocument (limit maxDepth : Nat) (bytes : List UInt8) (maximumBytes index : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Aeneas.Std.Usize) (file : String) :
    Except String String :=
  match buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals with
  | .error _ => .error "export-error: the goal task is not accepted"
  | .ok output =>
    match Roles.Bytes.decodeBytesLimitedD limit maxDepth bytes maximumBytes with
    | .error _ => .error "export-error: input does not decode"
    | .ok values =>
      goalDocumentOf output values file (NamedExport.outputNames (expandedOutput output))
        (exportGoalLabels values output).1 (exportGoalLabels values output).2.1 (exportGoalLabels values output).2.2

/-- A product goal document is the `goalDocument` of the generated names, so
    `goalDocument_theorem` and `goalDocument_group` apply to it. -/
theorem exportGoalDocument_spec {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals file text}
    (success : exportGoalDocument limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals file =
      .ok text) :
    ∃ output values,
      buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output ∧
      Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes = .ok values ∧
      goalDocument limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals file
        (NamedExport.outputNames (expandedOutput output)) (exportGoalLabels values output).1
        (exportGoalLabels values output).2.1 (exportGoalLabels values output).2.2 = .ok text := by
  unfold exportGoalDocument at success
  rw [Roles.Bytes.decodeBytesLimitedD_eq] at success
  cases built : buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals with
  | error reason =>
    rw [built] at success
    cases success
  | ok output =>
    rw [built] at success
    cases decoded : Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes with
    | error reason =>
      rw [decoded] at success
      cases success
    | ok values =>
      rw [decoded] at success
      refine ⟨output, values, rfl, rfl, ?_⟩
      unfold goalDocument
      rw [built, decoded]
      exact success


theorem buildGoal_accepted (limit bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals) :
    buildGoal limit 64 bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals =
      Named.buildGoal limit bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals := by
  unfold buildGoal Named.buildGoal
  rw [DepthNamed.prepareGoalNamed_accepted]
  rfl

theorem exportGoalDocument_accepted (limit bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals file) :
    exportGoalDocument limit 64 bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals file =
      Named.exportGoalDocument limit bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals file := by
  unfold exportGoalDocument Named.exportGoalDocument
  rw [buildGoal_accepted, Roles.Bytes.decodeBytesLimitedD_accepted]
  rfl

end Fang.TptpCandidate.GoalDocument.NamedDepth
