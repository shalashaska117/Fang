/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Complete TSTP documents for version-9 split certificates on single-file signed tasks, the single-file modes of
   the signed exporter. The rows are those of the version-8 goal and inputs documents (every declaration with its
   original role, the negated goal for a goal task, the group row), then the split rows of `SplitDocumentRows`.
   Every text whose version token is not 9 goes to the version-8 exporter (`exportGoalDocument_not_nine`,
   `exportInputsDocument_not_nine`). `goalDocument_checked` and `inputsDocument_checked` state what a printed
   document is made of, in the form of the cited ones. `SplitDocumentSpec`, `SplitDocumentGroup` and
   `SplitDocumentExtend` give the text, the negated goal and group rows, and the soundness of the derivation. -/
import NamedInputsDocument
import SplitCitedDocument

namespace Fang.TptpCandidate.Roles.Signed.DepthNamed
open FullFof Numeric
open FangQuantifiedEqualityReplay (bind_success mapError_success)

/-- `prepareGoalNamed_check_entails` from a refutation of the prepared problem. -/
theorem prepareGoalNamed_entails_of_refuted {limit maxDepth bytes maximumBytes index limits threshold
    maximumPredicates maximumLiterals prepared}
    (success : prepareGoalNamed limit maxDepth bytes maximumBytes index limits threshold maximumPredicates
      maximumLiterals = .ok prepared)
    (refuted : ¬ Fang.Equality.Satisfiable prepared.replay.problem) :
    ∃ values, Bytes.ByteParsed bytes maximumBytes values ∧ Bytes.Closed values ∧
      prepared.goal ∈ Roles.goals (Bytes.source values) ∧
      ∀ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D),
        Roles.AllHold (Bytes.sentence (D := D)) (Roles.premises (Bytes.source values)) model →
          Bytes.sentence model prepared.goal.original := by
  obtain ⟨values, input, before, goal, after, task, decoded, read, selected, built, replayRun, goalSame⟩ :=
    prepareGoalNamed_witness success
  obtain ⟨split, role⟩ := goalSplits_member (List.mem_of_getElem? selected)
  have closed := Bytes.decodeUpToD_closed decoded
  have unsat := replayNamedTask_unsat_below_of_refuted
    (retained_below read (goalTask_fromRows split built)) replayRun refuted
  obtain ⟨_, _, _, sources⟩ := readSigned_exact read
  refine ⟨values, Bytes.decodeUpToD_grammar decoded, closed, ?_, ?_⟩
  · rw [goalSame, ← sources, split]
    exact Roles.goal_member.mpr ⟨List.mem_map_of_mem (f := RoleRow.declaration) (by simp), role⟩
  · rw [goalSame]
    exact goalTask_refuted_entails read closed split built unsat

/-- `prepareInputsNamed_check_unsat` from a refutation of the prepared problem. -/
theorem prepareInputsNamed_unsat_of_refuted {limit maxDepth bytes maximumBytes limits threshold maximumPredicates
    maximumLiterals prepared}
    (success : prepareInputsNamed limit maxDepth bytes maximumBytes limits threshold maximumPredicates
      maximumLiterals = .ok prepared)
    (refuted : ¬ Fang.Equality.Satisfiable prepared.problem) :
    ¬ Bytes.BytesInputsSatisfiable bytes maximumBytes := by
  obtain ⟨⟨values, input⟩, decodedRun, success⟩ := bind_success success
  obtain ⟨decoded, read⟩ := decodeSignedLimited_witness (mapError_success decodedRun)
  split at success
  · rename_i empty
    have noGoals : Roles.goals (Bytes.source values) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro goal member
      obtain ⟨before, row, after, split, role, rfl⟩ := goal_row read member
      have inside : (before, row, after) ∈ goalSplits input := by
        simp only [goalSplits, List.mem_filter, decide_eq_true_eq]
        exact ⟨mem_splits.mpr split, role⟩
      rw [List.isEmpty_iff.mp empty] at inside
      cases inside
    have closed := Bytes.decodeUpToD_closed decoded
    rw [Bytes.parsed_inputs_satisfiable (Bytes.decodeUpToD_grammar decoded) closed noGoals]
    rintro ⟨D, inhabited, model, holds⟩
    exact replayNamedTask_unsat_below_of_refuted (retained_below read (inputsTask_fromRows input)) success refuted
      ⟨D, inhabited, Arity.toNumeric model input.functions input.predicates,
        (inputsTask_models read closed (model_toNumeric model _ _)).mpr holds⟩
  · cases success

end Fang.TptpCandidate.Roles.Signed.DepthNamed

namespace Fang.TptpCandidate.SplitSingleDocument
open Aeneas.Std FullFof
open Fang.QuantifiedEqualityTstp Fang.TstpText
open FangQuantifiedEqualityReplay (bind_success mapError_success)

/-- Names over the extended table: the checks of the version-8 document, and pairwise distinct predicate names. -/
def attachNames (replay : Roles.Signed.SignedPrepared) (count : Nat) (proposed : Body.Names) :
    Except String Body.Names := do
  let tables := Roles.Signed.tables replay.input
  let names ← NamedExport.check tables.functions tables.predicates
    ⟨replay.problem, replay.functionArities, replay.predicateArities ++ List.replicate count 0⟩ proposed
  if (names.predicates.map Frontend.Symbol.name).Nodup then pure names
  else .error "export-error: predicate names are not distinct"

theorem attachNames_spec {replay count proposed names} (success : attachNames replay count proposed = .ok names) :
    NamedExport.Checked (Roles.Signed.tables replay.input).functions (Roles.Signed.tables replay.input).predicates
      ⟨replay.problem, replay.functionArities, replay.predicateArities ++ List.replicate count 0⟩ names ∧
      (names.predicates.map Frontend.Symbol.name).Nodup := by
  unfold attachNames at success
  obtain ⟨checked, checkedRun, success⟩ := bind_success success
  split at success
  · rename_i distinct
    cases success
    exact ⟨NamedExport.check_spec checkedRun, distinct⟩
  · cases success

def outputNames (replay : Roles.Signed.SignedPrepared) (count : Nat) : Body.Names :=
  NamedExport.exportNames (Roles.Signed.tables replay.input).functions (Roles.Signed.tables replay.input).predicates
    replay.functionArities (replay.predicateArities ++ List.replicate count 0)

/-! Goal tasks. -/

structure GoalOutput where
  prepared : Roles.Signed.GoalPrepared
  checked : SplitCitedDocument.Checked

def buildGoal (limit maxDepth : Nat) (bytes : List UInt8) (maximumBytes index : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) :
    Except String GoalOutput := do
  let prepared ← (Roles.Signed.DepthNamed.prepareGoalNamed limit maxDepth bytes maximumBytes index limits threshold
    maximumPredicates maximumLiterals).mapError (fun _ => "export-error: the goal task is not accepted")
  let checked ← SplitCitedDocument.buildSplit prepared.replay.problem prepared.replay.functionArities
    prepared.replay.predicateArities maximumPredicates.val proof
  pure ⟨prepared, checked⟩

theorem buildGoal_witness {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates
    maximumLiterals output}
    (success : buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates
      maximumLiterals = .ok output) :
    Roles.Signed.DepthNamed.prepareGoalNamed limit maxDepth bytes maximumBytes index limits threshold
        maximumPredicates maximumLiterals = .ok output.prepared ∧
      SplitCitedDocument.buildSplit output.prepared.replay.problem output.prepared.replay.functionArities
        output.prepared.replay.predicateArities maximumPredicates.val proof = .ok output.checked := by
  unfold buildGoal at success
  obtain ⟨prepared, preparedRun, success⟩ := bind_success success
  obtain ⟨checked, checkedRun, success⟩ := bind_success success
  cases success
  exact ⟨mapError_success preparedRun, checkedRun⟩

def goalDocumentOf (output : GoalOutput) (values : List Roles.Bytes.Entry) (file : String) (proposed : Body.Names)
    (negatedLabel groupLabel : String) (definitionLabels labels : List String) : Except String String := do
  let certificate := output.checked.certificate
  let names ← attachNames output.prepared.replay certificate.definitions.length proposed
  if (GoalRows.goalNames (values.map (fun entry => entry.original.name)) negatedLabel groupLabel
      (definitionLabels ++ labels)).Nodup then
    let rows ← values.mapM (GoalRows.entryRow file)
    let negated ← GoalRows.negatedRow negatedLabel output.prepared.goal.metadata output.prepared.goal.original
    let parents ← (GoalDocument.NamedDepth.groupParents values negatedLabel).mapM Expanded.parentText
    let group ← Expanded.sapRow names output.prepared.replay.problem groupLabel parents
    let definitions ← SplitRows.renderDefinitions names definitionLabels certificate.definitions
    let steps ← SplitRows.renderSteps names groupLabel output.prepared.replay.predicateArities.length
      definitionLabels labels (certificate.steps.zip output.checked.clauses)
    Expanded.capText (String.join (rows.map (· ++ "\n")) ++ negated ++ "\n" ++ group ++ String.join definitions ++
      String.join steps)
  else .error "export-error: document names are not distinct"

def goalDocument (limit maxDepth : Nat) (bytes : List UInt8) (maximumBytes index : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) (file : String)
    (proposed : Body.Names) (negatedLabel groupLabel : String) (definitionLabels labels : List String) :
    Except String String := do
  let output ← buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates
    maximumLiterals
  let values ← (Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes).mapError
    (fun _ => "export-error: input does not decode")
  goalDocumentOf output values file proposed negatedLabel groupLabel definitionLabels labels

/-- What a printed single-file split goal document is made of: the premises entail the selected conjecture,
    every declaration is printed with its original role, the names are checked over the extended table with
    distinct spellings, the definition rows read as introduced definitions, every step row corresponds to its
    checked step, the checked steps end in the empty clause, and the text is at most 16 MiB. -/
theorem goalDocument_checked {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates
    maximumLiterals file proposed negatedLabel groupLabel definitionLabels labels text}
    (success : goalDocument limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates
      maximumLiterals file proposed negatedLabel groupLabel definitionLabels labels = .ok text) :
    ∃ (output : GoalOutput) (values : List Roles.Bytes.Entry), ∃ names rows definitionRows steps,
      (∃ parsed, Roles.Bytes.ByteParsed bytes maximumBytes parsed ∧ Roles.Bytes.Closed parsed ∧
        output.prepared.goal ∈ Roles.goals (Roles.Bytes.source parsed) ∧
        ∀ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D),
          Roles.AllHold (Roles.Bytes.sentence (D := D)) (Roles.premises (Roles.Bytes.source parsed)) model →
            Roles.Bytes.sentence model output.prepared.goal.original) ∧
      Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes = .ok values ∧
      GoalRows.Paired (fun (entry : Roles.Bytes.Entry) row =>
        SourceRow.RowReads (GoalRows.roleWord entry.role) file row entry.original.name entry.original.body)
        values rows ∧
      NamedExport.Checked (Roles.Signed.tables output.prepared.replay.input).functions
        (Roles.Signed.tables output.prepared.replay.input).predicates
        ⟨output.prepared.replay.problem, output.prepared.replay.functionArities,
          output.prepared.replay.predicateArities ++
            List.replicate output.checked.certificate.definitions.length 0⟩ names ∧
      (names.predicates.map Frontend.Symbol.name).Nodup ∧
      Source.RelatedLists (fun pair row => SplitRows.DefinitionReads names row pair.1 pair.2)
        (definitionLabels.zip output.checked.certificate.definitions) definitionRows ∧
      Fang.Equality.Split.checkSteps output.prepared.replay.problem output.checked.certificate.definitions []
        output.checked.certificate.steps = .ok output.checked.clauses ∧
      Source.RelatedLists (fun pair row => SplitRows.StepCorrespondence names groupLabel
          output.prepared.replay.predicateArities.length definitionLabels labels pair.1 pair.2 row)
        (labels.zip (output.checked.certificate.steps.zip output.checked.clauses)) steps ∧
      output.checked.clauses[output.checked.certificate.final]? = some [] ∧
      Fang.Equality.Split.definitionsFresh output.prepared.replay.problem output.checked.certificate.definitions = true ∧
      text.utf8ByteSize ≤ Expanded.maximumDocumentBytes := by
  unfold goalDocument at success
  obtain ⟨output, built, success⟩ := bind_success success
  obtain ⟨values, decoded, success⟩ := bind_success success
  unfold goalDocumentOf at success
  obtain ⟨names, named, success⟩ := bind_success success
  split at success
  · obtain ⟨rows, rowsRun, success⟩ := bind_success success
    obtain ⟨negated, negatedRun, success⟩ := bind_success success
    obtain ⟨parents, parentsRun, success⟩ := bind_success success
    obtain ⟨group, groupRun, success⟩ := bind_success success
    obtain ⟨definitionRows, definitionsRun, success⟩ := bind_success success
    obtain ⟨steps, stepsRun, success⟩ := bind_success success
    obtain ⟨same, capped⟩ := Expanded.capText_ok success
    subst same
    obtain ⟨preparedRun, checkedRun⟩ := buildGoal_witness built
    obtain ⟨accepted, _, _, _, checkedSteps, _, empty⟩ := SplitCitedDocument.buildSplit_spec checkedRun
    obtain ⟨checkedNames, distinct⟩ := attachNames_spec named
    exact ⟨output, values, names, rows, definitionRows, steps,
      Roles.Signed.DepthNamed.prepareGoalNamed_entails_of_refuted preparedRun
        (SplitCertificateInput.checkProblem_unsat accepted),
      mapError_success decoded,
      GoalRows.Paired.imp (fun _ _ run => GoalRows.entryRow_reads run) (GoalRows.mapM_paired rowsRun),
      checkedNames, distinct, (SplitRows.renderDefinitions_correspondence definitionsRun).2, checkedSteps,
      (SplitRows.renderSteps_correspondence stepsRun).2, empty, SplitCitedDocument.buildSplit_fresh checkedRun, capped⟩
  · cases success

/-! Inputs tasks. -/

structure InputsOutput where
  replay : Roles.Signed.SignedPrepared
  checked : SplitCitedDocument.Checked

def buildInputs (limit maxDepth : Nat) (bytes : List UInt8) (maximumBytes : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) :
    Except String InputsOutput := do
  let replay ← (Roles.Signed.DepthNamed.prepareInputsNamed limit maxDepth bytes maximumBytes limits threshold
    maximumPredicates maximumLiterals).mapError (fun _ => "export-error: the inputs task is not accepted")
  let checked ← SplitCitedDocument.buildSplit replay.problem replay.functionArities replay.predicateArities
    maximumPredicates.val proof
  pure ⟨replay, checked⟩

theorem buildInputs_witness {limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
    maximumLiterals output}
    (success : buildInputs limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
      maximumLiterals = .ok output) :
    Roles.Signed.DepthNamed.prepareInputsNamed limit maxDepth bytes maximumBytes limits threshold
        maximumPredicates maximumLiterals = .ok output.replay ∧
      SplitCitedDocument.buildSplit output.replay.problem output.replay.functionArities
        output.replay.predicateArities maximumPredicates.val proof = .ok output.checked := by
  unfold buildInputs at success
  obtain ⟨replay, replayRun, success⟩ := bind_success success
  obtain ⟨checked, checkedRun, success⟩ := bind_success success
  cases success
  exact ⟨mapError_success replayRun, checkedRun⟩

def inputsDocumentOf (output : InputsOutput) (values : List Roles.Bytes.Entry) (file : String)
    (proposed : Body.Names) (groupLabel : String) (definitionLabels labels : List String) : Except String String := do
  let certificate := output.checked.certificate
  let names ← attachNames output.replay certificate.definitions.length proposed
  if (InputsDocument.NamedDepth.inputsNames (values.map (fun entry => entry.original.name)) groupLabel
      (definitionLabels ++ labels)).Nodup then
    let rows ← values.mapM (GoalRows.entryRow file)
    let parents ← (InputsDocument.NamedDepth.groupParents values).mapM Expanded.parentText
    let group ← Expanded.sapRow names output.replay.problem groupLabel parents
    let definitions ← SplitRows.renderDefinitions names definitionLabels certificate.definitions
    let steps ← SplitRows.renderSteps names groupLabel output.replay.predicateArities.length
      definitionLabels labels (certificate.steps.zip output.checked.clauses)
    Expanded.capText (String.join (rows.map (· ++ "\n")) ++ group ++ String.join definitions ++ String.join steps)
  else .error "export-error: document names are not distinct"

def inputsDocument (limit maxDepth : Nat) (bytes : List UInt8) (maximumBytes : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) (file : String)
    (proposed : Body.Names) (groupLabel : String) (definitionLabels labels : List String) : Except String String := do
  let output ← buildInputs limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates maximumLiterals
  let values ← (Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes).mapError
    (fun _ => "export-error: input does not decode")
  inputsDocumentOf output values file proposed groupLabel definitionLabels labels

/-- What a printed single-file split inputs document is made of; `goalDocument_checked` with the inputs refuted
    in place of the entailed goal. -/
theorem inputsDocument_checked {limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
    maximumLiterals file proposed groupLabel definitionLabels labels text}
    (success : inputsDocument limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
      maximumLiterals file proposed groupLabel definitionLabels labels = .ok text) :
    ∃ (output : InputsOutput) (values : List Roles.Bytes.Entry), ∃ names rows definitionRows steps,
      ¬ Roles.Bytes.BytesInputsSatisfiable bytes maximumBytes ∧
      Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes = .ok values ∧
      GoalRows.Paired (fun (entry : Roles.Bytes.Entry) row =>
        SourceRow.RowReads (GoalRows.roleWord entry.role) file row entry.original.name entry.original.body)
        values rows ∧
      NamedExport.Checked (Roles.Signed.tables output.replay.input).functions
        (Roles.Signed.tables output.replay.input).predicates
        ⟨output.replay.problem, output.replay.functionArities,
          output.replay.predicateArities ++ List.replicate output.checked.certificate.definitions.length 0⟩ names ∧
      (names.predicates.map Frontend.Symbol.name).Nodup ∧
      Source.RelatedLists (fun pair row => SplitRows.DefinitionReads names row pair.1 pair.2)
        (definitionLabels.zip output.checked.certificate.definitions) definitionRows ∧
      Fang.Equality.Split.checkSteps output.replay.problem output.checked.certificate.definitions []
        output.checked.certificate.steps = .ok output.checked.clauses ∧
      Source.RelatedLists (fun pair row => SplitRows.StepCorrespondence names groupLabel
          output.replay.predicateArities.length definitionLabels labels pair.1 pair.2 row)
        (labels.zip (output.checked.certificate.steps.zip output.checked.clauses)) steps ∧
      output.checked.clauses[output.checked.certificate.final]? = some [] ∧
      Fang.Equality.Split.definitionsFresh output.replay.problem output.checked.certificate.definitions = true ∧
      text.utf8ByteSize ≤ Expanded.maximumDocumentBytes := by
  unfold inputsDocument at success
  obtain ⟨output, built, success⟩ := bind_success success
  obtain ⟨values, decoded, success⟩ := bind_success success
  unfold inputsDocumentOf at success
  obtain ⟨names, named, success⟩ := bind_success success
  split at success
  · obtain ⟨rows, rowsRun, success⟩ := bind_success success
    obtain ⟨parents, parentsRun, success⟩ := bind_success success
    obtain ⟨group, groupRun, success⟩ := bind_success success
    obtain ⟨definitionRows, definitionsRun, success⟩ := bind_success success
    obtain ⟨steps, stepsRun, success⟩ := bind_success success
    obtain ⟨same, capped⟩ := Expanded.capText_ok success
    subst same
    obtain ⟨replayRun, checkedRun⟩ := buildInputs_witness built
    obtain ⟨accepted, _, _, _, checkedSteps, _, empty⟩ := SplitCitedDocument.buildSplit_spec checkedRun
    obtain ⟨checkedNames, distinct⟩ := attachNames_spec named
    exact ⟨output, values, names, rows, definitionRows, steps,
      Roles.Signed.DepthNamed.prepareInputsNamed_unsat_of_refuted replayRun
        (SplitCertificateInput.checkProblem_unsat accepted),
      mapError_success decoded,
      GoalRows.Paired.imp (fun _ _ run => GoalRows.entryRow_reads run) (GoalRows.mapM_paired rowsRun),
      checkedNames, distinct, (SplitRows.renderDefinitions_correspondence definitionsRun).2, checkedSteps,
      (SplitRows.renderSteps_correspondence stepsRun).2, empty, SplitCitedDocument.buildSplit_fresh checkedRun, capped⟩
  · cases success

/-! Product entries: the split documents for version-9 texts, the version-8 exporters for every other text. -/

def exportGoalDocument (limit maxDepth : Nat) (bytes : List UInt8) (maximumBytes index : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) (file : String) :
    Except String String :=
  if SplitCertificateInput.versionNine proof then do
    let output ← buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates
      maximumLiterals
    let values ← (Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes).mapError
      (fun _ => "export-error: input does not decode")
    let certificate := output.checked.certificate
    let labels := SplitCitedDocument.labelsFor values certificate.definitions.length certificate.steps.length
    goalDocument limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals
      file (outputNames output.prepared.replay certificate.definitions.length) labels.1 labels.2.1 labels.2.2.1
      labels.2.2.2
  else
    GoalDocument.NamedDepth.exportGoalDocument limit maxDepth bytes maximumBytes index proof limits threshold
      maximumPredicates maximumLiterals file

theorem exportGoalDocument_not_nine {limit maxDepth bytes maximumBytes index proof limits threshold
    maximumPredicates maximumLiterals file} (other : SplitCertificateInput.versionNine proof = false) :
    exportGoalDocument limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates
        maximumLiterals file =
      GoalDocument.NamedDepth.exportGoalDocument limit maxDepth bytes maximumBytes index proof limits threshold
        maximumPredicates maximumLiterals file := by
  simp [exportGoalDocument, other]

theorem exportGoalDocument_nine {limit maxDepth bytes maximumBytes index proof limits threshold
    maximumPredicates maximumLiterals file text} (nine : SplitCertificateInput.versionNine proof = true)
    (success : exportGoalDocument limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates
      maximumLiterals file = .ok text) :
    ∃ proposed negatedLabel groupLabel definitionLabels labels,
      goalDocument limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals
        file proposed negatedLabel groupLabel definitionLabels labels = .ok text := by
  simp only [exportGoalDocument, nine, ↓reduceIte] at success
  obtain ⟨output, _, success⟩ := bind_success success
  obtain ⟨values, _, success⟩ := bind_success success
  exact ⟨_, _, _, _, _, success⟩

def exportInputsDocument (limit maxDepth : Nat) (bytes : List UInt8) (maximumBytes : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) (file : String) :
    Except String String :=
  if SplitCertificateInput.versionNine proof then do
    let output ← buildInputs limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
      maximumLiterals
    let values ← (Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes).mapError
      (fun _ => "export-error: input does not decode")
    let certificate := output.checked.certificate
    let labels := SplitCitedDocument.labelsFor values certificate.definitions.length certificate.steps.length
    inputsDocument limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates maximumLiterals file
      (outputNames output.replay certificate.definitions.length) labels.2.1 labels.2.2.1 labels.2.2.2
  else
    InputsDocument.NamedDepth.exportInputsDocument limit maxDepth bytes maximumBytes proof limits threshold
      maximumPredicates maximumLiterals file

theorem exportInputsDocument_not_nine {limit maxDepth bytes maximumBytes proof limits threshold
    maximumPredicates maximumLiterals file} (other : SplitCertificateInput.versionNine proof = false) :
    exportInputsDocument limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
        maximumLiterals file =
      InputsDocument.NamedDepth.exportInputsDocument limit maxDepth bytes maximumBytes proof limits threshold
        maximumPredicates maximumLiterals file := by
  simp [exportInputsDocument, other]

theorem exportInputsDocument_nine {limit maxDepth bytes maximumBytes proof limits threshold
    maximumPredicates maximumLiterals file text} (nine : SplitCertificateInput.versionNine proof = true)
    (success : exportInputsDocument limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
      maximumLiterals file = .ok text) :
    ∃ proposed groupLabel definitionLabels labels,
      inputsDocument limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates maximumLiterals
        file proposed groupLabel definitionLabels labels = .ok text := by
  simp only [exportInputsDocument, nine, ↓reduceIte] at success
  obtain ⟨output, _, success⟩ := bind_success success
  obtain ⟨values, _, success⟩ := bind_success success
  exact ⟨_, _, _, _, success⟩

end Fang.TptpCandidate.SplitSingleDocument
