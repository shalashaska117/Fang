/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The printed text of every split document function, in the form of the version-8 `_spec` theorems: the build
   function and the source reading succeed with the stated witnesses, the names are attached over the extended
   table, and the text is the concatenation of the source rows, the negated goal row of a goal task, the group row,
   the definition rows and the step rows, each produced by the stated row function. With
   `SplitRows.renderDefinitions_correspondence` and `SplitRows.renderSteps_correspondence` this ties the printed
   text to the checked certificate. `goalDocument_negated` states the meaning of the negated goal row of the cited
   and single-file goal documents, as version-8 `CitedDocument.goalDocument_negated` does: the selected goal is a
   closed formula of a kept entry, and the row holds in a source model exactly when the conjecture fails. -/
import SplitCitedDocument
import SplitSingleDocument
import SplitRouteDocument
import SplitDocumentGroup

namespace Fang.TptpCandidate.SplitCitedDocument
open Aeneas.Std FullFof
open Roles.Bundle Roles.Bundle.V3 Roles.Bundle.V3.Depth
open Fang.QuantifiedEqualityTstp Fang.TstpText
open FangQuantifiedEqualityReplay (bind_success mapError_success)

/-- The runs and the text of a printed split goal document. -/
theorem goalDocument_spec {maxDepth frame files maximumBytes index cited proof limits threshold maximumPredicates
    maximumLiterals proposed negatedLabel groupLabel definitionLabels labels text}
    (success : goalDocument frame maxDepth files maximumBytes index cited proof limits threshold maximumPredicates
      maximumLiterals proposed negatedLabel groupLabel definitionLabels labels = .ok text) :
    ∃ output read source formula names sources negated parents group definitionRows rows,
      buildGoal frame files maximumBytes index cited proof limits threshold maximumPredicates maximumLiterals =
        .ok output ∧
      readBundle frame files maximumBytes = .ok read ∧
      CitedDocument.SourceRows.sourceItem read.bundle output.prepared.item = some source ∧
      CitedDocument.goalFormula source.2 = .ok formula ∧
      attachNames output.prepared.replay output.checked.certificate.definitions.length proposed = .ok names ∧
      (GoalRows.goalNames ((entriesOf read.bundle (keptItems read.items cited (some output.prepared.item))).map
        (fun entry => entry.original.name)) negatedLabel groupLabel (definitionLabels ++ labels)).Nodup ∧
      CitedDocument.SourceRows.sourceRows maxDepth read.bundle (keptItems read.items cited (some output.prepared.item)) =
        .ok sources ∧
      CitedDocument.SourceRows.negatedRow maxDepth negatedLabel source.2.original.name formula = .ok negated ∧
      (CitedDocument.groupParents (entriesOf read.bundle (keptItems read.items cited (some output.prepared.item)))
        negatedLabel).mapM Expanded.parentText = .ok parents ∧
      Expanded.sapRow names output.prepared.replay.problem groupLabel parents = .ok group ∧
      SplitRows.renderDefinitions names definitionLabels output.checked.certificate.definitions = .ok definitionRows ∧
      SplitRows.renderSteps names groupLabel output.prepared.replay.predicateArities.length definitionLabels labels
        (output.checked.certificate.steps.zip output.checked.clauses) = .ok rows ∧
      text = String.join (sources.map (fun row => row.2 ++ "\n")) ++ negated ++ "\n" ++ group ++
        String.join definitionRows ++ String.join rows ∧
      text.utf8ByteSize ≤ Expanded.maximumDocumentBytes := by
  unfold goalDocument at success
  obtain ⟨output, built, success⟩ := bind_success success
  obtain ⟨read, readRun, success⟩ := bind_success success
  split at success
  · rename_i source sourceAt
    obtain ⟨formula, formulaRun, success⟩ := bind_success success
    unfold goalDocumentOf at success
    obtain ⟨names, named, success⟩ := bind_success success
    split at success
    · rename_i distinct
      obtain ⟨sources, sourcesRun, success⟩ := bind_success success
      obtain ⟨negated, negatedRun, success⟩ := bind_success success
      obtain ⟨parents, parentsRun, success⟩ := bind_success success
      obtain ⟨group, groupRun, success⟩ := bind_success success
      obtain ⟨definitionRows, definitionsRun, success⟩ := bind_success success
      obtain ⟨rows, rowsRun, success⟩ := bind_success success
      obtain ⟨same, capped⟩ := Expanded.capText_ok success
      subst same
      exact ⟨output, read, source, formula, names, sources, negated, parents, group, definitionRows, rows, built,
        mapError_success readRun, sourceAt, formulaRun, named, distinct, sourcesRun, negatedRun, parentsRun, groupRun,
        definitionsRun, rowsRun, rfl, capped⟩
    · cases success
  · cases success

/-- The selected goal of a built split goal task is the closed FOF body of an entry kept for the task. -/
theorem selected_goal_closed {frame : Frame} (frameSound : Roles.Bundle.V3.Depth.FrameSound frame)
    {files maximumBytes index cited proof limits threshold maximumPredicates maximumLiterals output read source formula}
    (built : buildGoal frame files maximumBytes index cited proof limits threshold maximumPredicates maximumLiterals =
      .ok output)
    (decoded : readBundle frame files maximumBytes = .ok read)
    (sourceAt : CitedDocument.SourceRows.sourceItem read.bundle output.prepared.item = some source)
    (formulaRun : CitedDocument.goalFormula source.2 = .ok formula) :
    source.2 ∈ entriesOf read.bundle (keptItems read.items cited (some output.prepared.item)) ∧ formula.Within [] := by
  obtain ⟨preparedRun, _⟩ := buildGoal_witness built
  obtain ⟨actual, _, _, _, _, _, _, keptEntry, _, actualRun, _, _, located, _, _, _⟩ :=
    Named.prepareGoalCited_witness preparedRun
  have sameRead : actual = read := Except.ok.inj (actualRun.symm.trans decoded)
  subst actual
  have atGoal := V2.goalItems_entry (List.mem_of_getElem? located)
  rw [CitedDocument.SourceRows.sourceItem_at sourceAt] at atGoal
  have sameEntry : keptEntry = source.2 := by simpa using atGoal.symm
  have member := (goalItems_member (List.mem_of_getElem? located)).1
  rw [sameEntry] at member
  obtain ⟨expanded, _, _⟩ := readBundle_witness decoded
  have closed := Roles.Bundle.V3.Depth.entries_closed (frameSound expanded.1) _ _ member
  rw [(CitedDocument.goalFormula_spec formulaRun).2] at closed
  exact ⟨member, closed⟩

/-- The negated goal row of a printed split goal document, as version-8 `CitedDocument.goalDocument_negated`
    states it: the selected goal is a closed conjecture of a kept entry, the row is printed and read as its
    negation in place in the text, and it holds in a source model exactly when the conjecture fails. -/
theorem goalDocument_negated {frame : Frame} (frameSound : Roles.Bundle.V3.Depth.FrameSound frame)
    {maxDepth files maximumBytes index cited proof limits threshold maximumPredicates maximumLiterals
      proposed negatedLabel groupLabel definitionLabels labels text}
    (success : goalDocument frame maxDepth files maximumBytes index cited proof limits threshold maximumPredicates
      maximumLiterals proposed negatedLabel groupLabel definitionLabels labels = .ok text) :
    ∃ (output : GoalOutput) (read : BundleRead), ∃ source formula, ∃ (sources : List (String × String)),
      ∃ (negated group : String) (definitionRows rows : List String),
      buildGoal frame files maximumBytes index cited proof limits threshold maximumPredicates maximumLiterals =
        .ok output ∧
      readBundle frame files maximumBytes = .ok read ∧
      CitedDocument.SourceRows.sourceItem read.bundle output.prepared.item = some source ∧
      source.2 ∈ entriesOf read.bundle (keptItems read.items cited (some output.prepared.item)) ∧
      source.2.role = .conjecture ∧ source.2.original.body = .fof formula ∧ formula.Within [] ∧
      negated = CitedDocument.SourceRows.negatedText negatedLabel source.2.original.name formula ∧
      CitedDocument.SourceRows.Reads maxDepth negated (CitedDocument.SourceRows.negatedEntry negatedLabel formula) ∧
      text = String.join (sources.map (fun row => row.2 ++ "\n")) ++ negated ++ "\n" ++ group ++
        String.join definitionRows ++ String.join rows ∧
      (∀ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D),
        (¬ Roles.Bytes.sentence model (entryDeclaration source.2).original) ↔
          Roles.Bytes.sentence model (.neg formula)) := by
  obtain ⟨output, read, source, formula, _, sources, negated, _, group, definitionRows, rows,
    built, readRun, sourceAt, formulaRun, _, _, _, negatedRun, _, _, _, _, textSame, _⟩ := goalDocument_spec success
  have closed := selected_goal_closed frameSound built readRun sourceAt formulaRun
  have negative := CitedDocument.SourceRows.negatedRow_spec negatedRun
  have body := (CitedDocument.goalFormula_spec formulaRun).2
  refine ⟨output, read, source, formula, sources, negated, group, definitionRows, rows, built, readRun, sourceAt,
    closed.1, (CitedDocument.goalFormula_spec formulaRun).1, body, closed.2, negative.1, negative.2, textSame, ?_⟩
  intro D inhabited model
  let _ : Nonempty D := inhabited
  simpa only [entryDeclaration, body, Body.formula] using Roles.Numeric.named_failure_iff model closed.2

/-- The runs and the text of a printed split inputs document. -/
theorem inputsDocument_spec {frame maxDepth files maximumBytes cited proof limits threshold maximumPredicates
    maximumLiterals proposed groupLabel definitionLabels labels text}
    (success : inputsDocument frame maxDepth files maximumBytes cited proof limits threshold maximumPredicates
      maximumLiterals proposed groupLabel definitionLabels labels = .ok text) :
    ∃ output read names sources parents group definitionRows rows,
      buildInputs frame files maximumBytes cited proof limits threshold maximumPredicates maximumLiterals =
        .ok output ∧
      readBundle frame files maximumBytes = .ok read ∧
      attachNames output.prepared output.checked.certificate.definitions.length proposed = .ok names ∧
      (((entriesOf read.bundle (keptItems read.items cited none)).map (fun entry => entry.original.name)) ++
        .atom groupLabel :: (definitionLabels ++ labels).map Name.atom).Nodup ∧
      CitedDocument.SourceRows.sourceRows maxDepth read.bundle (keptItems read.items cited none) = .ok sources ∧
      (CitedDocument.Inputs.parentsOf (entriesOf read.bundle (keptItems read.items cited none))).mapM
        Expanded.parentText = .ok parents ∧
      Expanded.sapRow names output.prepared.problem groupLabel parents = .ok group ∧
      SplitRows.renderDefinitions names definitionLabels output.checked.certificate.definitions = .ok definitionRows ∧
      SplitRows.renderSteps names groupLabel output.prepared.predicateArities.length definitionLabels labels
        (output.checked.certificate.steps.zip output.checked.clauses) = .ok rows ∧
      text = String.join (sources.map (fun row => row.2 ++ "\n")) ++ group ++ String.join definitionRows ++
        String.join rows ∧
      text.utf8ByteSize ≤ Expanded.maximumDocumentBytes := by
  unfold inputsDocument at success
  obtain ⟨output, built, success⟩ := bind_success success
  obtain ⟨read, readRun, success⟩ := bind_success success
  unfold inputsDocumentOf at success
  obtain ⟨names, named, success⟩ := bind_success success
  split at success
  · rename_i distinct
    obtain ⟨sources, sourcesRun, success⟩ := bind_success success
    obtain ⟨parents, parentsRun, success⟩ := bind_success success
    obtain ⟨group, groupRun, success⟩ := bind_success success
    obtain ⟨definitionRows, definitionsRun, success⟩ := bind_success success
    obtain ⟨rows, rowsRun, success⟩ := bind_success success
    obtain ⟨same, capped⟩ := Expanded.capText_ok success
    subst same
    exact ⟨output, read, names, sources, parents, group, definitionRows, rows, built, mapError_success readRun, named,
      distinct, sourcesRun, parentsRun, groupRun, definitionsRun, rowsRun, rfl, capped⟩
  · cases success

end Fang.TptpCandidate.SplitCitedDocument

namespace Fang.TptpCandidate.SplitSingleDocument
open Aeneas.Std FullFof
open Fang.QuantifiedEqualityTstp Fang.TstpText
open FangQuantifiedEqualityReplay (bind_success mapError_success)

/-- The runs and the text of a printed single-file split goal document. -/
theorem goalDocument_spec {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates
    maximumLiterals file proposed negatedLabel groupLabel definitionLabels labels text}
    (success : goalDocument limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates
      maximumLiterals file proposed negatedLabel groupLabel definitionLabels labels = .ok text) :
    ∃ output values names rows negated parents group definitionRows steps,
      buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals =
        .ok output ∧
      Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes = .ok values ∧
      attachNames output.prepared.replay output.checked.certificate.definitions.length proposed = .ok names ∧
      (GoalRows.goalNames (values.map (fun entry => entry.original.name)) negatedLabel groupLabel
        (definitionLabels ++ labels)).Nodup ∧
      values.mapM (GoalRows.entryRow file) = .ok rows ∧
      GoalRows.negatedRow negatedLabel output.prepared.goal.metadata output.prepared.goal.original = .ok negated ∧
      (GoalDocument.NamedDepth.groupParents values negatedLabel).mapM Expanded.parentText = .ok parents ∧
      Expanded.sapRow names output.prepared.replay.problem groupLabel parents = .ok group ∧
      SplitRows.renderDefinitions names definitionLabels output.checked.certificate.definitions = .ok definitionRows ∧
      SplitRows.renderSteps names groupLabel output.prepared.replay.predicateArities.length definitionLabels labels
        (output.checked.certificate.steps.zip output.checked.clauses) = .ok steps ∧
      text = String.join (rows.map (· ++ "\n")) ++ negated ++ "\n" ++ group ++ String.join definitionRows ++
        String.join steps ∧
      text.utf8ByteSize ≤ Expanded.maximumDocumentBytes := by
  unfold goalDocument at success
  obtain ⟨output, built, success⟩ := bind_success success
  obtain ⟨values, decoded, success⟩ := bind_success success
  unfold goalDocumentOf at success
  obtain ⟨names, named, success⟩ := bind_success success
  split at success
  · rename_i distinct
    obtain ⟨rows, rowsRun, success⟩ := bind_success success
    obtain ⟨negated, negatedRun, success⟩ := bind_success success
    obtain ⟨parents, parentsRun, success⟩ := bind_success success
    obtain ⟨group, groupRun, success⟩ := bind_success success
    obtain ⟨definitionRows, definitionsRun, success⟩ := bind_success success
    obtain ⟨steps, stepsRun, success⟩ := bind_success success
    obtain ⟨same, capped⟩ := Expanded.capText_ok success
    subst same
    exact ⟨output, values, names, rows, negated, parents, group, definitionRows, steps, built,
      mapError_success decoded, named, distinct, rowsRun, negatedRun, parentsRun, groupRun, definitionsRun, stepsRun,
      rfl, capped⟩
  · cases success

/-- The negated goal row of a printed single-file split goal document: the selected goal is a closed FOF
    conjecture of the decoded input, the row is printed in place in the text and reads as its negation, and it
    holds in a source model exactly when the conjecture fails. -/
theorem goalDocument_negated {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates
    maximumLiterals file proposed negatedLabel groupLabel definitionLabels labels text}
    (success : goalDocument limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates
      maximumLiterals file proposed negatedLabel groupLabel definitionLabels labels = .ok text) :
    ∃ (output : GoalOutput) (values : List Roles.Bytes.Entry), ∃ (rows : List String) (negated group : String)
      (definitionRows steps : List String),
      buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals =
        .ok output ∧
      Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes = .ok values ∧
      (∃ entry ∈ values, entry.role = .conjecture ∧ entry.original.name = output.prepared.goal.metadata ∧
        entry.original.body = .fof output.prepared.goal.original) ∧
      output.prepared.goal.original.Within [] ∧
      GoalRows.NegatedReads negated (.atom negatedLabel) output.prepared.goal.metadata
        (.neg output.prepared.goal.original) ∧
      text = String.join (rows.map (· ++ "\n")) ++ negated ++ "\n" ++ group ++ String.join definitionRows ++
        String.join steps ∧
      (∀ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D),
        (¬ Roles.Bytes.sentence model output.prepared.goal.original) ↔
          Roles.Bytes.sentence model (.neg output.prepared.goal.original)) := by
  obtain ⟨output, values, _, rows, negated, _, group, definitionRows, steps, built, decoded, _, _, _, negatedRun,
    _, _, _, _, textSame, _⟩ := goalDocument_spec success
  obtain ⟨entry, present, role, entryName, body⟩ := goal_entry built decoded
  have closed : output.prepared.goal.original.Within [] := by
    have entryClosed := Roles.Bytes.decodeUpToD_closed decoded entry present
    rw [body] at entryClosed
    exact entryClosed
  refine ⟨output, values, rows, negated, group, definitionRows, steps, built, decoded,
    ⟨entry, present, role, entryName, body⟩, closed, GoalRows.negatedRow_reads negatedRun, textSame, ?_⟩
  intro D inhabited model
  let _ : Nonempty D := inhabited
  exact Roles.Numeric.named_failure_iff model closed

/-- The runs and the text of a printed single-file split inputs document. -/
theorem inputsDocument_spec {limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
    maximumLiterals file proposed groupLabel definitionLabels labels text}
    (success : inputsDocument limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
      maximumLiterals file proposed groupLabel definitionLabels labels = .ok text) :
    ∃ output values names rows parents group definitionRows steps,
      buildInputs limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates maximumLiterals =
        .ok output ∧
      Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes = .ok values ∧
      attachNames output.replay output.checked.certificate.definitions.length proposed = .ok names ∧
      (InputsDocument.NamedDepth.inputsNames (values.map (fun entry => entry.original.name)) groupLabel
        (definitionLabels ++ labels)).Nodup ∧
      values.mapM (GoalRows.entryRow file) = .ok rows ∧
      (InputsDocument.NamedDepth.groupParents values).mapM Expanded.parentText = .ok parents ∧
      Expanded.sapRow names output.replay.problem groupLabel parents = .ok group ∧
      SplitRows.renderDefinitions names definitionLabels output.checked.certificate.definitions = .ok definitionRows ∧
      SplitRows.renderSteps names groupLabel output.replay.predicateArities.length definitionLabels labels
        (output.checked.certificate.steps.zip output.checked.clauses) = .ok steps ∧
      text = String.join (rows.map (· ++ "\n")) ++ group ++ String.join definitionRows ++ String.join steps ∧
      text.utf8ByteSize ≤ Expanded.maximumDocumentBytes := by
  unfold inputsDocument at success
  obtain ⟨output, built, success⟩ := bind_success success
  obtain ⟨values, decoded, success⟩ := bind_success success
  unfold inputsDocumentOf at success
  obtain ⟨names, named, success⟩ := bind_success success
  split at success
  · rename_i distinct
    obtain ⟨rows, rowsRun, success⟩ := bind_success success
    obtain ⟨parents, parentsRun, success⟩ := bind_success success
    obtain ⟨group, groupRun, success⟩ := bind_success success
    obtain ⟨definitionRows, definitionsRun, success⟩ := bind_success success
    obtain ⟨steps, stepsRun, success⟩ := bind_success success
    obtain ⟨same, capped⟩ := Expanded.capText_ok success
    subst same
    exact ⟨output, values, names, rows, parents, group, definitionRows, steps, built, mapError_success decoded, named,
      distinct, rowsRun, parentsRun, groupRun, definitionsRun, stepsRun, rfl, capped⟩
  · cases success

end Fang.TptpCandidate.SplitSingleDocument

namespace Fang.QuantifiedEqualityTstp.SplitRouteDocument
open Aeneas.Std
open Fang.TptpCandidate Fang.TptpCandidate.FullFof Fang.TptpCandidate.FullFof.Integration TstpText
open FangQuantifiedEqualityReplay (bind_success mapError_success)

/-- The runs and the text of a printed single-file split document. -/
theorem singleDocument_spec {limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
    maximumLiterals file proposed groupLabel definitionLabels labels text}
    (success : singleDocument limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
      maximumLiterals file proposed groupLabel definitionLabels labels = .ok text) :
    ∃ built names sources parents group definitionRows steps,
      buildSingle limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates maximumLiterals =
        .ok built ∧
      attachNames built.prepared.original.functions built.prepared built.checked.certificate.definitions.length
        proposed = .ok names ∧
      (Expanded.documentNames ((originals built).map Declaration.name) groupLabel (definitionLabels ++ labels)).Nodup ∧
      SourceRow.sourceRows (originals built) file = .ok sources ∧
      ((originals built).map Declaration.name).mapM Expanded.parentText = .ok parents ∧
      Expanded.sapRow names built.prepared.problem groupLabel parents = .ok group ∧
      splitRows names groupLabel built definitionLabels labels = .ok (definitionRows, steps) ∧
      text = String.join (sources.map fun row => row.2 ++ "\n") ++ group ++ String.join definitionRows ++
        String.join steps ∧
      text.utf8ByteSize ≤ Expanded.maximumDocumentBytes := by
  unfold singleDocument at success
  obtain ⟨built, builtRun, success⟩ := bind_success success
  unfold singleDocumentOf at success
  obtain ⟨names, named, success⟩ := bind_success success
  split at success
  · rename_i distinct
    obtain ⟨sources, sourcesRun, success⟩ := bind_success success
    obtain ⟨parents, parentsRun, success⟩ := bind_success success
    obtain ⟨group, groupRun, success⟩ := bind_success success
    obtain ⟨⟨definitionRows, steps⟩, rowsRun, success⟩ := bind_success success
    obtain ⟨same, capped⟩ := Expanded.capText_ok success
    subst same
    exact ⟨built, names, sources, parents, group, definitionRows, steps, builtRun, named,
      of_decide_eq_true distinct, sourcesRun, parentsRun, groupRun, rowsRun, rfl, capped⟩
  · cases success

open Fang.TptpCandidate.FullFof.Coverage (Key Item Bundle expand declarationsOf)
open Fang.TptpCandidate.FullFof.Coverage.FramerLimit (Frame FrameSound)
open Fang.QuantifiedEqualityTstp.Expanded.Bundle (bundleSourceRows renameObjects)

/-- The runs and the text of a printed axiom bundle split document. -/
theorem bundleDocument_spec {frame : Frame}
    {files maximumBytes proof limits maximumPredicates maximumLiterals stem proposed groupLabel definitionLabels
      labels text}
    (success : bundleDocument frame files maximumBytes proof limits maximumPredicates maximumLiterals stem proposed
      groupLabel definitionLabels labels = .ok text) :
    ∃ built bundle items names sources parents group definitionRows steps,
      buildBundle frame files maximumBytes proof limits maximumPredicates maximumLiterals = .ok built ∧
      frame files maximumBytes = .ok bundle ∧ expand bundle Coverage.BundleV8.bundleFuel = .ok items ∧
      (Expanded.documentNames ((declarationsOf bundle items).map Declaration.name) groupLabel
        (definitionLabels ++ labels)).Nodup ∧
      attachNames (renameObjects stem built.prepared.original.functions) built.prepared
        built.checked.certificate.definitions.length proposed = .ok names ∧
      bundleSourceRows bundle items = .ok sources ∧
      ((declarationsOf bundle items).map Declaration.name).mapM Expanded.parentText = .ok parents ∧
      Expanded.sapRow names built.prepared.problem groupLabel parents = .ok group ∧
      splitRows names groupLabel built definitionLabels labels = .ok (definitionRows, steps) ∧
      text = String.join (sources.map fun row => row.2 ++ "\n") ++ group ++ String.join definitionRows ++
        String.join steps ∧
      text.utf8ByteSize ≤ Expanded.maximumDocumentBytes := by
  unfold bundleDocument at success
  obtain ⟨built, builtRun, success⟩ := bind_success success
  unfold bundleDocumentOf at success
  split at success
  · cases success
  · rename_i bundle framed
    split at success
    · cases success
    · rename_i items expanded
      split at success
      · rename_i distinct
        obtain ⟨names, named, success⟩ := bind_success success
        obtain ⟨sources, sourcesRun, success⟩ := bind_success success
        obtain ⟨parents, parentsRun, success⟩ := bind_success success
        obtain ⟨group, groupRun, success⟩ := bind_success success
        obtain ⟨⟨definitionRows, steps⟩, rowsRun, success⟩ := bind_success success
        obtain ⟨same, capped⟩ := Expanded.capText_ok success
        subst same
        exact ⟨built, bundle, items, names, sources, parents, group, definitionRows, steps, builtRun, framed,
          expanded, of_decide_eq_true distinct, named, sourcesRun, parentsRun, groupRun, rowsRun, rfl, capped⟩
      · cases success

end Fang.QuantifiedEqualityTstp.SplitRouteDocument
