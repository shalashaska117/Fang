/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Complete TSTP documents for version-9 split certificates on cited signed tasks. The document has the rows of
   the version-8 cited document (every kept source declaration with its original role, the negated goal, the
   group row of the prepared problem) followed by one introduced definition per split name and one row per
   checked step. A version-9 text is exported only after it passes the checks of `acceptsGoalCitedSplit` or
   `acceptsInputsCitedSplit` (`buildGoal_accepts`, `buildInputs_accepts`); every other text goes to the version-8
   exporters (`exportGoalDocument_not_nine`, `exportInputsDocument_not_nine`). `goalDocument_checked` and
   `inputsDocument_checked` state what a printed document is made of, in the form of the version-8
   `goalDocument_checked`, and `goalDocument_group` states the negated goal and group rows. `SplitDocumentSpec`
   gives the printed text, `SplitDocumentGroup` the group rows of the other documents, and `SplitDocumentExtend`
   the soundness of the printed derivation relative to the source rows. -/
import CitedGoalDocument
import CitedInputsDocument
import SplitRoutes
import SplitDocumentRows

namespace Fang.TptpCandidate.SplitCitedDocument
open Aeneas.Std FullFof
open Roles.Bundle Roles.Bundle.V3 Roles.Bundle.V3.Depth
open Fang.QuantifiedEqualityTstp Fang.TstpText
open FangQuantifiedEqualityReplay (bind_success mapError_success)

/-! The checked clauses of a version-9 certificate. -/

/-- `Split.checkBelow` with the checked clauses kept. -/
def retain (base : Nat) (problem : Equality.Problem) (certificate : Equality.Split.Certificate) :
    Except Equality.Split.Error (List Equality.Clause) :=
  if Equality.Split.freshBelow base problem certificate.definitions then
    match Equality.Split.arraySteps problem.toArray base
        (certificate.definitions.map Equality.Split.Definition.body).toArray #[] certificate.steps with
    | .error error => .error error
    | .ok checked =>
      if certificate.final + 1 = checked.size then
        if checked[certificate.final]? = some [] then .ok checked.toList else .error (.trace .finalNotEmpty)
      else .error (.trace .finalIndex)
  else .error .definitions

theorem retain_spec {base problem certificate clauses}
    (success : retain base problem certificate = .ok clauses) :
    Equality.Split.denseFrom base certificate.definitions = true ∧
      Equality.Split.checkSteps problem certificate.definitions [] certificate.steps = .ok clauses ∧
      certificate.final + 1 = clauses.length ∧ clauses[certificate.final]? = some [] ∧
      Equality.Split.checkBelow base problem certificate = .ok () := by
  unfold retain at success
  split at success
  · rename_i fresh
    have dense : Equality.Split.denseFrom base certificate.definitions = true := by
      simp only [Equality.Split.freshBelow, Bool.and_eq_true] at fresh
      exact fresh.1
    have same := Equality.Split.arraySteps_eq_list dense problem.toArray #[] certificate.steps
    simp only [List.toList_toArray, Array.toList_empty] at same
    cases result : Equality.Split.arraySteps problem.toArray base
        (certificate.definitions.map Equality.Split.Definition.body).toArray #[] certificate.steps with
    | error error => simp [result] at success
    | ok checked =>
      simp only [result] at success
      simp only [result, Except.map] at same
      split at success
      · rename_i last
        split at success
        · rename_i empty
          cases success
          refine ⟨dense, same.symm, by simpa using last, by simpa using empty, ?_⟩
          unfold Equality.Split.checkBelow
          simp only [fresh, ↓reduceIte, result, last, empty]
        · cases success
      · cases success
  · cases success

/-- A version-9 text through the envelope, the signature gate and the checker, with the checked clauses. -/
structure Checked where
  certificate : Equality.Split.Certificate
  clauses : List Equality.Clause

def buildSplit (problem : Equality.Problem) (functions predicates : List Nat) (maximum : Nat) (proof : String) :
    Except String Checked :=
  match Integration.decodeV8 proof with
  | .ok _ => .error "export-error: not a version-9 certificate"
  | .error _ =>
    if SplitCertificateInput.versionNine proof then
      match SplitCertificateInput.decodeSplit proof with
      | .error _ => .error "export-error: the version-9 certificate does not decode"
      | .ok parsed =>
        if !(problem.all (EqualityCertificateInput.clauseWellFormed functions predicates)) ||
            !(SplitCertificateInput.certificateWellFormed functions predicates maximum parsed) then
          .error "export-error: the version-9 certificate is outside the signature"
        else
          match retain predicates.length problem parsed with
          | .error _ => .error "export-error: the version-9 certificate is not accepted"
          | .ok clauses => .ok ⟨parsed, clauses⟩
    else .error "export-error: not a version-9 certificate"

theorem buildSplit_spec {problem functions predicates maximum proof built}
    (success : buildSplit problem functions predicates maximum proof = .ok built) :
    SplitCertificateInput.checkProblem problem functions predicates maximum proof = .ok () ∧
      SplitCertificateInput.decodeSplit proof = .ok built.certificate ∧
      problem.all (EqualityCertificateInput.clauseWellFormed functions predicates) = true ∧
      Equality.Split.denseFrom predicates.length built.certificate.definitions = true ∧
      Equality.Split.checkSteps problem built.certificate.definitions [] built.certificate.steps =
        .ok built.clauses ∧
      built.certificate.final + 1 = built.clauses.length ∧ built.clauses[built.certificate.final]? = some [] := by
  unfold buildSplit at success
  cases decoded : Integration.decodeV8 proof with
  | ok legacy => simp [decoded] at success
  | error message =>
    simp only [decoded] at success
    split at success
    · rename_i nine
      cases parsedRun : SplitCertificateInput.decodeSplit proof with
      | error error => simp [parsedRun] at success
      | ok parsed =>
        simp only [parsedRun] at success
        split at success
        · cases success
        · rename_i gate
          cases retained : retain predicates.length problem parsed with
          | error error => simp [retained] at success
          | ok clauses =>
            simp only [retained, Except.ok.injEq] at success
            subst success
            obtain ⟨dense, steps, last, empty, checked⟩ := retain_spec retained
            have gateFacts := gate
            simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at gateFacts
            refine ⟨?_, rfl, gateFacts.1, dense, steps, last, empty⟩
            unfold SplitCertificateInput.checkProblem
            simp only [decoded, nine, ↓reduceIte, parsedRun]
            simp only [gate, Bool.false_eq_true, ↓reduceIte, checked, Except.mapError]
    · cases success

theorem retain_fresh {base problem certificate clauses}
    (success : retain base problem certificate = .ok clauses) :
    Equality.Split.freshBelow base problem certificate.definitions = true := by
  unfold retain at success
  split at success
  · assumption
  · cases success

/-- The bodies avoid the defined names, and no defined name occurs in the problem. -/
theorem buildSplit_fresh {problem functions predicates maximum proof built}
    (success : buildSplit problem functions predicates maximum proof = .ok built) :
    Equality.Split.definitionsFresh problem built.certificate.definitions = true := by
  unfold buildSplit at success
  split at success
  · cases success
  · split at success
    · split at success
      · cases success
      · split at success
        · cases success
        · split at success
          · cases success
          · rename_i clauses retained
            cases success
            exact Equality.Split.freshBelow_fresh (retain_fresh retained)
    · cases success

/-! Names over the extended predicate table. -/

def extendedPrepared (replay : Roles.Signed.SignedPrepared) (count : Nat) : FangQuantifiedEqualityReplay.Prepared :=
  ⟨replay.problem, replay.functionArities, replay.predicateArities ++ List.replicate count 0⟩

def outputNames (replay : Roles.Signed.SignedPrepared) (count : Nat) : Body.Names :=
  NamedExport.exportNames (CitedDocument.printableFunctions replay) replay.input.predicates replay.functionArities
    (replay.predicateArities ++ List.replicate count 0)

/-- The checked tables of the version-8 document over the extended table, and predicate names that are pairwise
    distinct, so every defined name is spelled differently from every other predicate. -/
def attachNames (replay : Roles.Signed.SignedPrepared) (count : Nat) (proposed : Body.Names) :
    Except String Body.Names := do
  let names ← NamedExport.check (CitedDocument.printableFunctions replay) replay.input.predicates
    (extendedPrepared replay count) proposed
  if (names.predicates.map Frontend.Symbol.name).Nodup then pure names
  else .error "export-error: predicate names are not distinct"

theorem attachNames_spec {replay count proposed names} (success : attachNames replay count proposed = .ok names) :
    NamedExport.Checked (CitedDocument.printableFunctions replay) replay.input.predicates
      (extendedPrepared replay count) names ∧ (names.predicates.map Frontend.Symbol.name).Nodup := by
  unfold attachNames at success
  obtain ⟨checked, checkedRun, success⟩ := bind_success success
  split at success
  · rename_i distinct
    cases success
    exact ⟨NamedExport.check_spec checkedRun, distinct⟩
  · cases success

/-- Well-formedness over a table is kept when the table grows. -/
theorem clauseWellFormed_extend {functions predicates : List Nat} {extra : List Nat} {clause : Equality.Clause}
    (wellFormed : EqualityCertificateInput.clauseWellFormed functions predicates clause = true) :
    EqualityCertificateInput.clauseWellFormed functions (predicates ++ extra) clause = true := by
  unfold EqualityCertificateInput.clauseWellFormed at wellFormed ⊢
  rw [List.all_eq_true] at wellFormed ⊢
  intro literal member
  have own := wellFormed literal member
  rcases literal with ⟨positive, atom⟩
  cases atom with
  | predicate atom =>
    simp only [Bool.and_eq_true, beq_iff_eq] at own ⊢
    refine ⟨?_, own.2⟩
    have inside : atom.pred < predicates.length := by
      by_contra outside
      rw [List.getElem?_eq_none (by omega)] at own
      cases own.1
    rw [List.getElem?_append_left inside]
    exact own.1
  | equal left right => exact own

/-! Labels. -/

/-- The negated-goal label, the group label, then one label per definition and one per step. -/
def labelsFor (values : List Roles.Bytes.Entry) (definitions steps : Nat) :
    String × String × List String × List String :=
  let generated := GoalDocument.NamedDepth.goalLabels (GoalDocument.NamedDepth.atomNames values) (definitions + steps)
  (generated.1, generated.2.1, generated.2.2.take definitions, generated.2.2.drop definitions)

/-! Goal tasks. -/

structure GoalOutput where
  prepared : BundleGoalPrepared
  checked : Checked

def buildGoal (frame : Frame) (files : List (Coverage.Key × List UInt8)) (maximumBytes index : Nat)
    (cited : List Coverage.Item) (proof : String) (limits : FangOriginalReplay.Limits)
    (threshold maximumPredicates maximumLiterals : Usize) : Except String GoalOutput := do
  let prepared ← (Named.prepareGoalCited frame files maximumBytes index cited limits threshold maximumPredicates
    maximumLiterals).mapError (fun _ => "export-error: the cited goal task is not accepted")
  let checked ← buildSplit prepared.replay.problem prepared.replay.functionArities prepared.replay.predicateArities
    maximumPredicates.val proof
  pure ⟨prepared, checked⟩

theorem buildGoal_witness {frame files maximumBytes index cited proof limits threshold maximumPredicates
    maximumLiterals output}
    (success : buildGoal frame files maximumBytes index cited proof limits threshold maximumPredicates
      maximumLiterals = .ok output) :
    Named.prepareGoalCited frame files maximumBytes index cited limits threshold maximumPredicates maximumLiterals =
        .ok output.prepared ∧
      buildSplit output.prepared.replay.problem output.prepared.replay.functionArities
        output.prepared.replay.predicateArities maximumPredicates.val proof = .ok output.checked := by
  unfold buildGoal at success
  obtain ⟨prepared, preparedRun, success⟩ := bind_success success
  obtain ⟨checked, checkedRun, success⟩ := bind_success success
  cases success
  exact ⟨mapError_success preparedRun, checkedRun⟩

/-- A built goal task is an accepted split cited goal task. -/
theorem buildGoal_accepts {frame files maximumBytes index cited proof limits threshold maximumPredicates
    maximumLiterals output}
    (success : buildGoal frame files maximumBytes index cited proof limits threshold maximumPredicates
      maximumLiterals = .ok output) :
    Named.acceptsGoalCitedSplit frame files maximumBytes index cited proof limits threshold maximumPredicates
      maximumLiterals = .ok output.prepared.item := by
  obtain ⟨preparedRun, checkedRun⟩ := buildGoal_witness success
  have accepted := (buildSplit_spec checkedRun).1
  simp [Named.acceptsGoalCitedSplit, preparedRun, accepted, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

def goalDocumentOf (maxDepth : Nat) (output : GoalOutput) (read : BundleRead) (cited : List Coverage.Item)
    (entry : Roles.Bytes.Entry) (formula : Formula) (proposed : Body.Names)
    (negatedLabel groupLabel : String) (definitionLabels labels : List String) : Except String String := do
  let kept := keptItems read.items cited (some output.prepared.item)
  let values := entriesOf read.bundle kept
  let certificate := output.checked.certificate
  let names ← attachNames output.prepared.replay certificate.definitions.length proposed
  if (GoalRows.goalNames (values.map (fun entry => entry.original.name)) negatedLabel groupLabel
      (definitionLabels ++ labels)).Nodup then
    let sources ← CitedDocument.SourceRows.sourceRows maxDepth read.bundle kept
    let negated ← CitedDocument.SourceRows.negatedRow maxDepth negatedLabel entry.original.name formula
    let parents ← (CitedDocument.groupParents values negatedLabel).mapM Expanded.parentText
    let group ← Expanded.sapRow names output.prepared.replay.problem groupLabel parents
    let definitions ← SplitRows.renderDefinitions names definitionLabels certificate.definitions
    let rows ← SplitRows.renderSteps names groupLabel output.prepared.replay.predicateArities.length
      definitionLabels labels (certificate.steps.zip output.checked.clauses)
    Expanded.capText (String.join (sources.map (fun row => row.2 ++ "\n")) ++ negated ++ "\n" ++ group ++
      String.join definitions ++ String.join rows)
  else .error "export-error: document names are not distinct"

def goalDocument (frame : Frame) (maxDepth : Nat) (files : List (Coverage.Key × List UInt8))
    (maximumBytes index : Nat) (cited : List Coverage.Item) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize)
    (proposed : Body.Names) (negatedLabel groupLabel : String) (definitionLabels labels : List String) :
    Except String String := do
  let output ← buildGoal frame files maximumBytes index cited proof limits threshold maximumPredicates maximumLiterals
  let read ← (readBundle frame files maximumBytes).mapError (fun _ => "export-error: source bundle does not decode")
  let some source := CitedDocument.SourceRows.sourceItem read.bundle output.prepared.item
    | .error "export-error: original goal item is missing"
  let formula ← CitedDocument.goalFormula source.2
  goalDocumentOf maxDepth output read cited source.2 formula proposed negatedLabel groupLabel definitionLabels labels

/-- What a printed split goal document is made of: the goal is entailed by the premises of the whole expansion,
    the source rows read as the kept declarations, the definition rows read as introduced definitions over checked
    names whose spellings are distinct, every step row corresponds to its checked step, the checked steps end in
    the empty clause, and the text is at most 16 MiB. -/
theorem goalDocument_checked {frame : Frame} (frameSound : Roles.Bundle.V3.Depth.FrameSound frame)
    {maxDepth files maximumBytes index cited proof limits threshold maximumPredicates maximumLiterals
      proposed negatedLabel groupLabel definitionLabels labels text}
    (success : goalDocument frame maxDepth files maximumBytes index cited proof limits threshold maximumPredicates
      maximumLiterals proposed negatedLabel groupLabel definitionLabels labels = .ok text) :
    ∃ (output : GoalOutput) (read : BundleRead), ∃ names sources definitionRows rows,
      GoalEntailed frame files maximumBytes bundleFuel output.prepared.item ∧
      CitedDocument.SourceRows.RowsRead maxDepth
        ((keptItems read.items cited (some output.prepared.item)).filterMap (CitedDocument.SourceRows.sourceItem read.bundle))
        sources ∧
      NamedExport.Checked (CitedDocument.printableFunctions output.prepared.replay)
        output.prepared.replay.input.predicates
        (extendedPrepared output.prepared.replay output.checked.certificate.definitions.length) names ∧
      (names.predicates.map Frontend.Symbol.name).Nodup ∧
      Equality.Split.denseFrom output.prepared.replay.predicateArities.length
        output.checked.certificate.definitions = true ∧
      Source.RelatedLists (fun pair row => SplitRows.DefinitionReads names row pair.1 pair.2)
        (definitionLabels.zip output.checked.certificate.definitions) definitionRows ∧
      Equality.Split.checkSteps output.prepared.replay.problem output.checked.certificate.definitions []
        output.checked.certificate.steps = .ok output.checked.clauses ∧
      Source.RelatedLists (fun pair row => SplitRows.StepCorrespondence names groupLabel
          output.prepared.replay.predicateArities.length definitionLabels labels pair.1 pair.2 row)
        (labels.zip (output.checked.certificate.steps.zip output.checked.clauses)) rows ∧
      output.checked.clauses[output.checked.certificate.final]? = some [] ∧
      Fang.Equality.Split.definitionsFresh output.prepared.replay.problem output.checked.certificate.definitions = true ∧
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
    · obtain ⟨sources, sourcesRun, success⟩ := bind_success success
      obtain ⟨negated, negatedRun, success⟩ := bind_success success
      obtain ⟨parents, parentsRun, success⟩ := bind_success success
      obtain ⟨group, groupRun, success⟩ := bind_success success
      obtain ⟨definitionRows, definitionsRun, success⟩ := bind_success success
      obtain ⟨rows, rowsRun, success⟩ := bind_success success
      obtain ⟨same, capped⟩ := Expanded.capText_ok success
      subst same
      obtain ⟨_, checkedRun⟩ := buildGoal_witness built
      obtain ⟨_, _, _, dense, steps, _, empty⟩ := buildSplit_spec checkedRun
      obtain ⟨checkedNames, distinct⟩ := attachNames_spec named
      exact ⟨output, read, names, sources, definitionRows, rows,
        Named.acceptsGoalCitedSplit_entails frameSound (buildGoal_accepts built),
        (CitedDocument.SourceRows.sourceRows_spec sourcesRun).2, checkedNames, distinct, dense,
        (SplitRows.renderDefinitions_correspondence definitionsRun).2, steps,
        (SplitRows.renderSteps_correspondence rowsRun).2, empty, buildSplit_fresh checkedRun, capped⟩
    · cases success
  · cases success

/-- The negated goal and group rows of a printed split goal document, as `CitedDocument.goalDocument_group` states
    them for version 8: the negated row reads as the negation of the selected conjecture, the group row cites the
    premises and then the negated goal, its body has exactly one reading, a closed formula that holds in a source
    model exactly when the prepared problem holds in the model read through the names, and that reading has SAP
    for the goal task. -/
theorem goalDocument_group {frame : Frame} (frameSound : Roles.Bundle.V3.Depth.FrameSound frame)
    {maxDepth files maximumBytes index cited proof limits threshold maximumPredicates maximumLiterals
      proposed negatedLabel groupLabel definitionLabels labels text}
    (success : goalDocument frame maxDepth files maximumBytes index cited proof limits threshold maximumPredicates
      maximumLiterals proposed negatedLabel groupLabel definitionLabels labels = .ok text) :
    ∃ (output : GoalOutput) (read : BundleRead) (source : String × Roles.Bytes.Entry) (goal : Formula),
      ∃ names negated parents group quoted body formula,
      CitedDocument.SourceRows.sourceItem read.bundle output.prepared.item = some source ∧
      source.2.role = .conjecture ∧ source.2.original.body = .fof goal ∧
      negated = CitedDocument.SourceRows.negatedText negatedLabel source.2.original.name goal ∧
      CitedDocument.SourceRows.Reads maxDepth negated (CitedDocument.SourceRows.negatedEntry negatedLabel goal) ∧
      Expanded.sapRow names output.prepared.replay.problem groupLabel parents = .ok group ∧
      group = Expanded.groupRowText quoted body (Expanded.groupAnnotation parents) ∧
      DataText (Expanded.groupAnnotation parents)
        (Expanded.sapDatum ((Roles.premises (Roles.Bytes.source
          (entriesOf read.bundle (keptItems read.items cited (some output.prepared.item))))).map
            Roles.Declaration.metadata ++ [.atom negatedLabel])) ∧
      Group.groupFormula names output.prepared.replay.problem = .ok formula ∧
      FormulaText.ParsesFormula (Source.Grammar.spelling body) formula ∧
      (∀ other, FormulaText.ParsesFormula (Source.Grammar.spelling body) other → other = formula) ∧
      formula.Within [] ∧
      (∀ {D : Type} (model : Source.Interpretation D), (∀ valuation, formula.Holds model valuation) ↔
        Fang.Equality.models (tableModel names.view model) output.prepared.replay.problem) ∧
      (CitedDocument.GoalCountermodel frame files maximumBytes cited output.prepared.item →
        ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation) := by
  unfold goalDocument at success
  obtain ⟨output, built, success⟩ := bind_success success
  obtain ⟨read, _, success⟩ := bind_success success
  split at success
  · rename_i source sourceAt
    obtain ⟨goal, goalRun, success⟩ := bind_success success
    unfold goalDocumentOf at success
    obtain ⟨names, named, success⟩ := bind_success success
    split at success
    · obtain ⟨sources, _, success⟩ := bind_success success
      obtain ⟨negated, negatedRun, success⟩ := bind_success success
      obtain ⟨parents, parentsRun, success⟩ := bind_success success
      obtain ⟨group, groupRun, _⟩ := bind_success success
      obtain ⟨preparedRun, checkedRun⟩ := buildGoal_witness built
      obtain ⟨_, _, wellFormed, _⟩ := buildSplit_spec checkedRun
      have printed := groupRun
      unfold Expanded.sapRow at printed
      obtain ⟨quoted, _, printed⟩ := bind_success printed
      obtain ⟨body, bodyRun, printed⟩ := bind_success printed
      obtain ⟨formula, formulaRun, parsed, _, unique, _⟩ := Group.groupText_spec bodyRun
      have annotation := Expanded.sap_annotation parentsRun
      rw [CitedDocument.groupParents_semantics] at annotation
      obtain ⟨role, shape⟩ := CitedDocument.goalFormula_spec goalRun
      obtain ⟨negatedSame, negatedReads⟩ := CitedDocument.SourceRows.negatedRow_spec negatedRun
      have extendedWellFormed : (extendedPrepared output.prepared.replay
          output.checked.certificate.definitions.length).problem.all
          (Fang.EqualityCertificateInput.clauseWellFormed
            (extendedPrepared output.prepared.replay output.checked.certificate.definitions.length).functionArities
            (extendedPrepared output.prepared.replay
              output.checked.certificate.definitions.length).predicateArities) = true :=
        List.all_eq_true.mpr fun clause member => clauseWellFormed_extend (List.all_eq_true.mp wellFormed clause member)
      exact ⟨output, read, source, goal, names, negated, parents, group, quoted, body, formula, sourceAt, role, shape,
        negatedSame, negatedReads, groupRun, (Except.ok.inj printed).symm, annotation, formulaRun, parsed, unique,
        (Group.groupFormula_spec formulaRun).2.1, (Group.groupFormula_spec formulaRun).2.2,
        fun countermodel => by
          obtain ⟨D, nonempty, model, holds⟩ := CitedDocument.prepare_goal_models frameSound preparedRun countermodel
          exact ⟨D, nonempty, Expanded.namedModel names model,
            NamedExport.group_models (attachNames_spec named).1 extendedWellFormed formulaRun model holds⟩⟩
    · cases success
  · cases success

/-! Inputs tasks. -/

structure InputsOutput where
  prepared : Roles.Signed.SignedPrepared
  checked : Checked

def buildInputs (frame : Frame) (files : List (Coverage.Key × List UInt8)) (maximumBytes : Nat)
    (cited : List Coverage.Item) (proof : String) (limits : FangOriginalReplay.Limits)
    (threshold maximumPredicates maximumLiterals : Usize) : Except String InputsOutput := do
  let prepared ← (Named.prepareInputsCited frame files maximumBytes cited limits threshold maximumPredicates
    maximumLiterals).mapError (fun _ => "export-error: the cited inputs task is not accepted")
  let checked ← buildSplit prepared.problem prepared.functionArities prepared.predicateArities
    maximumPredicates.val proof
  pure ⟨prepared, checked⟩

theorem buildInputs_witness {frame files maximumBytes cited proof limits threshold maximumPredicates
    maximumLiterals output}
    (success : buildInputs frame files maximumBytes cited proof limits threshold maximumPredicates
      maximumLiterals = .ok output) :
    Named.prepareInputsCited frame files maximumBytes cited limits threshold maximumPredicates maximumLiterals =
        .ok output.prepared ∧
      buildSplit output.prepared.problem output.prepared.functionArities output.prepared.predicateArities
        maximumPredicates.val proof = .ok output.checked := by
  unfold buildInputs at success
  obtain ⟨prepared, preparedRun, success⟩ := bind_success success
  obtain ⟨checked, checkedRun, success⟩ := bind_success success
  cases success
  exact ⟨mapError_success preparedRun, checkedRun⟩

theorem buildInputs_accepts {frame files maximumBytes cited proof limits threshold maximumPredicates
    maximumLiterals output}
    (success : buildInputs frame files maximumBytes cited proof limits threshold maximumPredicates
      maximumLiterals = .ok output) :
    Named.acceptsInputsCitedSplit frame files maximumBytes cited proof limits threshold maximumPredicates
      maximumLiterals = .ok () := by
  obtain ⟨preparedRun, checkedRun⟩ := buildInputs_witness success
  have accepted := (buildSplit_spec checkedRun).1
  simp [Named.acceptsInputsCitedSplit, preparedRun, accepted, Except.mapError, Bind.bind, Except.bind]

def inputsDocumentOf (maxDepth : Nat) (output : InputsOutput) (read : BundleRead) (cited : List Coverage.Item)
    (proposed : Body.Names) (groupLabel : String) (definitionLabels labels : List String) : Except String String := do
  let kept := keptItems read.items cited none
  let values := entriesOf read.bundle kept
  let certificate := output.checked.certificate
  let names ← attachNames output.prepared certificate.definitions.length proposed
  if ((values.map (fun entry => entry.original.name)) ++ .atom groupLabel ::
      (definitionLabels ++ labels).map Name.atom).Nodup then
    let sources ← CitedDocument.SourceRows.sourceRows maxDepth read.bundle kept
    let parents ← (CitedDocument.Inputs.parentsOf values).mapM Expanded.parentText
    let group ← Expanded.sapRow names output.prepared.problem groupLabel parents
    let definitions ← SplitRows.renderDefinitions names definitionLabels certificate.definitions
    let rows ← SplitRows.renderSteps names groupLabel output.prepared.predicateArities.length
      definitionLabels labels (certificate.steps.zip output.checked.clauses)
    Expanded.capText (String.join (sources.map (fun row => row.2 ++ "\n")) ++ group ++
      String.join definitions ++ String.join rows)
  else .error "export-error: document names are not distinct"

def inputsDocument (frame : Frame) (maxDepth : Nat) (files : List (Coverage.Key × List UInt8)) (maximumBytes : Nat)
    (cited : List Coverage.Item) (proof : String) (limits : FangOriginalReplay.Limits)
    (threshold maximumPredicates maximumLiterals : Usize)
    (proposed : Body.Names) (groupLabel : String) (definitionLabels labels : List String) : Except String String := do
  let output ← buildInputs frame files maximumBytes cited proof limits threshold maximumPredicates maximumLiterals
  let read ← (readBundle frame files maximumBytes).mapError (fun _ => "export-error: source bundle does not decode")
  inputsDocumentOf maxDepth output read cited proposed groupLabel definitionLabels labels

/-- What a printed split inputs document is made of; `goalDocument_checked` with `ByteUnsatisfiable` for the
    whole expansion in place of the entailed goal. -/
theorem inputsDocument_checked {frame : Frame} (frameSound : Roles.Bundle.V3.Depth.FrameSound frame)
    {maxDepth files maximumBytes cited proof limits threshold maximumPredicates maximumLiterals
      proposed groupLabel definitionLabels labels text}
    (success : inputsDocument frame maxDepth files maximumBytes cited proof limits threshold maximumPredicates
      maximumLiterals proposed groupLabel definitionLabels labels = .ok text) :
    ∃ (output : InputsOutput) (read : BundleRead), ∃ names sources definitionRows rows,
      ByteUnsatisfiable frame files maximumBytes bundleFuel ∧
      CitedDocument.SourceRows.RowsRead maxDepth
        ((keptItems read.items cited none).filterMap (CitedDocument.SourceRows.sourceItem read.bundle)) sources ∧
      NamedExport.Checked (CitedDocument.printableFunctions output.prepared) output.prepared.input.predicates
        (extendedPrepared output.prepared output.checked.certificate.definitions.length) names ∧
      (names.predicates.map Frontend.Symbol.name).Nodup ∧
      Equality.Split.denseFrom output.prepared.predicateArities.length
        output.checked.certificate.definitions = true ∧
      Source.RelatedLists (fun pair row => SplitRows.DefinitionReads names row pair.1 pair.2)
        (definitionLabels.zip output.checked.certificate.definitions) definitionRows ∧
      Equality.Split.checkSteps output.prepared.problem output.checked.certificate.definitions []
        output.checked.certificate.steps = .ok output.checked.clauses ∧
      Source.RelatedLists (fun pair row => SplitRows.StepCorrespondence names groupLabel
          output.prepared.predicateArities.length definitionLabels labels pair.1 pair.2 row)
        (labels.zip (output.checked.certificate.steps.zip output.checked.clauses)) rows ∧
      output.checked.clauses[output.checked.certificate.final]? = some [] ∧
      Fang.Equality.Split.definitionsFresh output.prepared.problem output.checked.certificate.definitions = true ∧
      text.utf8ByteSize ≤ Expanded.maximumDocumentBytes := by
  unfold inputsDocument at success
  obtain ⟨output, built, success⟩ := bind_success success
  obtain ⟨read, readRun, success⟩ := bind_success success
  unfold inputsDocumentOf at success
  obtain ⟨names, named, success⟩ := bind_success success
  split at success
  · obtain ⟨sources, sourcesRun, success⟩ := bind_success success
    obtain ⟨parents, parentsRun, success⟩ := bind_success success
    obtain ⟨group, groupRun, success⟩ := bind_success success
    obtain ⟨definitionRows, definitionsRun, success⟩ := bind_success success
    obtain ⟨rows, rowsRun, success⟩ := bind_success success
    obtain ⟨same, capped⟩ := Expanded.capText_ok success
    subst same
    obtain ⟨_, checkedRun⟩ := buildInputs_witness built
    obtain ⟨_, _, _, dense, steps, _, empty⟩ := buildSplit_spec checkedRun
    obtain ⟨checkedNames, distinct⟩ := attachNames_spec named
    exact ⟨output, read, names, sources, definitionRows, rows,
      Named.acceptsInputsCitedSplit_unsat frameSound (buildInputs_accepts built),
      (CitedDocument.SourceRows.sourceRows_spec sourcesRun).2, checkedNames, distinct, dense,
      (SplitRows.renderDefinitions_correspondence definitionsRun).2, steps,
      (SplitRows.renderSteps_correspondence rowsRun).2, empty, buildSplit_fresh checkedRun, capped⟩
  · cases success

/-! Product entries: split documents for version-9 texts, the version-8 exporters for every other text. -/

def exportGoalDocument (frame : Frame) (maxDepth : Nat) (files : List (Coverage.Key × List UInt8))
    (maximumBytes index : Nat) (cited : List Coverage.Item) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) :
    Except String String :=
  if SplitCertificateInput.versionNine proof then do
    let output ← buildGoal frame files maximumBytes index cited proof limits threshold maximumPredicates
      maximumLiterals
    let read ← (readBundle frame files maximumBytes).mapError (fun _ => "export-error: source bundle does not decode")
    let values := entriesOf read.bundle (keptItems read.items cited (some output.prepared.item))
    let certificate := output.checked.certificate
    let labels := labelsFor values certificate.definitions.length certificate.steps.length
    goalDocument frame maxDepth files maximumBytes index cited proof limits threshold maximumPredicates
      maximumLiterals (outputNames output.prepared.replay certificate.definitions.length) labels.1 labels.2.1
      labels.2.2.1 labels.2.2.2
  else
    CitedDocument.exportGoalDocument frame maxDepth files maximumBytes index cited proof limits threshold
      maximumPredicates maximumLiterals

theorem exportGoalDocument_not_nine {frame maxDepth files maximumBytes index cited proof limits threshold
    maximumPredicates maximumLiterals} (other : SplitCertificateInput.versionNine proof = false) :
    exportGoalDocument frame maxDepth files maximumBytes index cited proof limits threshold maximumPredicates
        maximumLiterals =
      CitedDocument.exportGoalDocument frame maxDepth files maximumBytes index cited proof limits threshold
        maximumPredicates maximumLiterals := by
  simp [exportGoalDocument, other]

theorem exportGoalDocument_nine {frame maxDepth files maximumBytes index cited proof limits threshold
    maximumPredicates maximumLiterals text} (nine : SplitCertificateInput.versionNine proof = true)
    (success : exportGoalDocument frame maxDepth files maximumBytes index cited proof limits threshold
      maximumPredicates maximumLiterals = .ok text) :
    ∃ proposed negatedLabel groupLabel definitionLabels labels,
      goalDocument frame maxDepth files maximumBytes index cited proof limits threshold maximumPredicates
        maximumLiterals proposed negatedLabel groupLabel definitionLabels labels = .ok text := by
  simp only [exportGoalDocument, nine, ↓reduceIte] at success
  obtain ⟨output, _, success⟩ := bind_success success
  obtain ⟨read, _, success⟩ := bind_success success
  exact ⟨_, _, _, _, _, success⟩

def exportInputsDocument (frame : Frame) (maxDepth : Nat) (files : List (Coverage.Key × List UInt8))
    (maximumBytes : Nat) (cited : List Coverage.Item) (proof : String) (limits : FangOriginalReplay.Limits)
    (threshold maximumPredicates maximumLiterals : Usize) : Except String String :=
  if SplitCertificateInput.versionNine proof then do
    let output ← buildInputs frame files maximumBytes cited proof limits threshold maximumPredicates maximumLiterals
    let read ← (readBundle frame files maximumBytes).mapError (fun _ => "export-error: source bundle does not decode")
    let values := entriesOf read.bundle (keptItems read.items cited none)
    let certificate := output.checked.certificate
    let labels := labelsFor values certificate.definitions.length certificate.steps.length
    inputsDocument frame maxDepth files maximumBytes cited proof limits threshold maximumPredicates maximumLiterals
      (outputNames output.prepared certificate.definitions.length) labels.2.1 labels.2.2.1 labels.2.2.2
  else
    CitedDocument.Inputs.exportDocument frame maxDepth files maximumBytes cited proof limits threshold
      maximumPredicates maximumLiterals

theorem exportInputsDocument_not_nine {frame maxDepth files maximumBytes cited proof limits threshold
    maximumPredicates maximumLiterals} (other : SplitCertificateInput.versionNine proof = false) :
    exportInputsDocument frame maxDepth files maximumBytes cited proof limits threshold maximumPredicates
        maximumLiterals =
      CitedDocument.Inputs.exportDocument frame maxDepth files maximumBytes cited proof limits threshold
        maximumPredicates maximumLiterals := by
  simp [exportInputsDocument, other]

theorem exportInputsDocument_nine {frame maxDepth files maximumBytes cited proof limits threshold
    maximumPredicates maximumLiterals text} (nine : SplitCertificateInput.versionNine proof = true)
    (success : exportInputsDocument frame maxDepth files maximumBytes cited proof limits threshold
      maximumPredicates maximumLiterals = .ok text) :
    ∃ proposed groupLabel definitionLabels labels,
      inputsDocument frame maxDepth files maximumBytes cited proof limits threshold maximumPredicates
        maximumLiterals proposed groupLabel definitionLabels labels = .ok text := by
  simp only [exportInputsDocument, nine, ↓reduceIte] at success
  obtain ⟨output, _, success⟩ := bind_success success
  obtain ⟨read, _, success⟩ := bind_success success
  exact ⟨_, _, _, _, success⟩

end Fang.TptpCandidate.SplitCitedDocument
