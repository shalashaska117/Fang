/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The negated goal and group rows of the split documents other than the cited goal document, in the form of
   `SplitCitedDocument.goalDocument_group` and the version-8 group theorems of each route: the cited inputs
   document, the single-file signed goal and inputs documents, the single-file axiom document and the axiom bundle
   document. Each group row cites its premises (and, for a goal task, the negated goal), its body has exactly one
   reading, a closed formula that holds in a source model exactly when the prepared problem holds in the model read
   through the checked names, and that reading has SAP for the task. A goal document's negated row reads as the
   negation of the selected conjecture, which is a decoded entry of the input. Each theorem names the build and
   the attached names, so its witnesses are those of `SplitDocumentSpec`. -/
import SplitCitedDocument
import SplitSingleDocument
import SplitRouteDocument

namespace Fang.TptpCandidate.SplitCitedDocument
open Aeneas.Std FullFof
open Roles.Bundle Roles.Bundle.V3 Roles.Bundle.V3.Depth
open Fang.QuantifiedEqualityTstp Fang.TstpText
open FangQuantifiedEqualityReplay (bind_success mapError_success)

/-- The group row of a printed split inputs document, as `CitedDocument.Inputs.document_group` states it for
    version 8: the row cites the positive inputs of the kept entries, its body has exactly one reading, a closed
    formula that holds in a source model exactly when the prepared problem holds in the model read through the
    names, and that reading has SAP for the inputs task. -/
theorem inputsDocument_group {frame : Frame} (frameSound : Roles.Bundle.V3.Depth.FrameSound frame)
    {maxDepth files maximumBytes cited proof limits threshold maximumPredicates maximumLiterals
      proposed groupLabel definitionLabels labels text}
    (success : inputsDocument frame maxDepth files maximumBytes cited proof limits threshold maximumPredicates
      maximumLiterals proposed groupLabel definitionLabels labels = .ok text) :
    ∃ (output : InputsOutput) (read : BundleRead), ∃ names parents group quoted body formula,
      buildInputs frame files maximumBytes cited proof limits threshold maximumPredicates maximumLiterals =
        .ok output ∧
      readBundle frame files maximumBytes = .ok read ∧
      attachNames output.prepared output.checked.certificate.definitions.length proposed = .ok names ∧
      Expanded.sapRow names output.prepared.problem groupLabel parents = .ok group ∧
      group = Expanded.groupRowText quoted body (Expanded.groupAnnotation parents) ∧
      DataText (Expanded.groupAnnotation parents)
        (Expanded.sapDatum (CitedDocument.Inputs.parentsOf (entriesOf read.bundle (keptItems read.items cited none)))) ∧
      Group.groupFormula names output.prepared.problem = .ok formula ∧
      FormulaText.ParsesFormula (Source.Grammar.spelling body) formula ∧
      (∀ other, FormulaText.ParsesFormula (Source.Grammar.spelling body) other → other = formula) ∧
      formula.Within [] ∧
      (∀ {D : Type} (model : Source.Interpretation D), (∀ valuation, formula.Holds model valuation) ↔
        Fang.Equality.models (tableModel names.view model) output.prepared.problem) ∧
      (CitedDocument.InputsModel frame files maximumBytes cited →
        ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation) := by
  unfold inputsDocument at success
  obtain ⟨output, built, success⟩ := bind_success success
  obtain ⟨read, readRun, success⟩ := bind_success success
  unfold inputsDocumentOf at success
  obtain ⟨names, named, success⟩ := bind_success success
  split at success
  · obtain ⟨sources, _, success⟩ := bind_success success
    obtain ⟨parents, parentsRun, success⟩ := bind_success success
    obtain ⟨group, groupRun, _⟩ := bind_success success
    obtain ⟨preparedRun, checkedRun⟩ := buildInputs_witness built
    obtain ⟨_, _, wellFormed, _⟩ := buildSplit_spec checkedRun
    have printed := groupRun
    unfold Expanded.sapRow at printed
    obtain ⟨quoted, _, printed⟩ := bind_success printed
    obtain ⟨body, bodyRun, printed⟩ := bind_success printed
    obtain ⟨formula, formulaRun, parsed, _, unique, _⟩ := Group.groupText_spec bodyRun
    have extendedWellFormed : (extendedPrepared output.prepared
        output.checked.certificate.definitions.length).problem.all
        (Fang.EqualityCertificateInput.clauseWellFormed
          (extendedPrepared output.prepared output.checked.certificate.definitions.length).functionArities
          (extendedPrepared output.prepared output.checked.certificate.definitions.length).predicateArities) = true :=
      List.all_eq_true.mpr fun clause member => clauseWellFormed_extend (List.all_eq_true.mp wellFormed clause member)
    exact ⟨output, read, names, parents, group, quoted, body, formula, built, mapError_success readRun, named,
      groupRun, (Except.ok.inj printed).symm,
      Expanded.sap_annotation parentsRun, formulaRun, parsed, unique, (Group.groupFormula_spec formulaRun).2.1,
      (Group.groupFormula_spec formulaRun).2.2, fun satisfiable => by
        obtain ⟨D, nonempty, model, holds⟩ := CitedDocument.prepare_inputs_models frameSound preparedRun satisfiable
        exact ⟨D, nonempty, Expanded.namedModel names model,
          NamedExport.group_models (attachNames_spec named).1 extendedWellFormed formulaRun model holds⟩⟩
  · cases success

end Fang.TptpCandidate.SplitCitedDocument

namespace Fang.TptpCandidate.SplitSingleDocument
open Aeneas.Std FullFof
open Fang.QuantifiedEqualityTstp Fang.TstpText
open FangQuantifiedEqualityReplay (bind_success mapError_success)

/-- Well-formedness of the prepared problem over the extended table. -/
theorem extendedWellFormed {problem : Fang.Equality.Problem} {functions predicates : List Nat} (count : Nat)
    (wellFormed : problem.all (Fang.EqualityCertificateInput.clauseWellFormed functions predicates) = true) :
    problem.all (Fang.EqualityCertificateInput.clauseWellFormed functions (predicates ++ List.replicate count 0)) =
      true :=
  List.all_eq_true.mpr fun clause member =>
    SplitCitedDocument.clauseWellFormed_extend (List.all_eq_true.mp wellFormed clause member)

/-- The selected goal of a built goal task is a decoded FOF conjecture of the input. -/
theorem goal_entry {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals
    output values}
    (built : buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates
      maximumLiterals = .ok output)
    (decoded : Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes = .ok values) :
    ∃ entry ∈ values, entry.role = .conjecture ∧ entry.original.name = output.prepared.goal.metadata ∧
      entry.original.body = .fof output.prepared.goal.original := by
  obtain ⟨preparedRun, checkedRun⟩ := buildGoal_witness built
  obtain ⟨accepted, _⟩ := SplitCitedDocument.buildSplit_spec checkedRun
  obtain ⟨other, parsed, _, member, _⟩ := Roles.Signed.DepthNamed.prepareGoalNamed_entails_of_refuted preparedRun
    (SplitCertificateInput.checkProblem_unsat accepted)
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

/-- The negated goal and group rows of a printed single-file split goal document, as the version-8
    `GoalDocument.NamedDepth.goalDocument_group` states them: the selected goal is a decoded FOF conjecture, the
    negated row reads as its negation, the group row cites the premises and then the negated goal, its body has
    exactly one reading, a closed formula that holds in a source model exactly when the prepared problem holds in
    the model read through the names, and that reading has SAP for the goal task. -/
theorem goalDocument_group {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates
    maximumLiterals file proposed negatedLabel groupLabel definitionLabels labels text}
    (success : goalDocument limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates
      maximumLiterals file proposed negatedLabel groupLabel definitionLabels labels = .ok text) :
    ∃ (output : GoalOutput) (values : List Roles.Bytes.Entry), ∃ names negated parents group quoted body formula,
      buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals =
        .ok output ∧
      Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes = .ok values ∧
      attachNames output.prepared.replay output.checked.certificate.definitions.length proposed = .ok names ∧
      (∃ entry ∈ values, entry.role = .conjecture ∧ entry.original.name = output.prepared.goal.metadata ∧
        entry.original.body = .fof output.prepared.goal.original) ∧
      GoalRows.negatedRow negatedLabel output.prepared.goal.metadata output.prepared.goal.original = .ok negated ∧
      GoalRows.NegatedReads negated (.atom negatedLabel) output.prepared.goal.metadata
        (.neg output.prepared.goal.original) ∧
      GoalDocument.NamedDepth.groupParents values negatedLabel =
        (Roles.premises (Roles.Bytes.source values)).map Roles.Declaration.metadata ++ [.atom negatedLabel] ∧
      Expanded.sapRow names output.prepared.replay.problem groupLabel parents = .ok group ∧
      group = Expanded.groupRowText quoted body (Expanded.groupAnnotation parents) ∧
      DataText (Expanded.groupAnnotation parents)
        (Expanded.sapDatum (GoalDocument.NamedDepth.groupParents values negatedLabel)) ∧
      Group.groupFormula names output.prepared.replay.problem = .ok formula ∧
      FormulaText.ParsesFormula (Source.Grammar.spelling body) formula ∧
      (∀ other, FormulaText.ParsesFormula (Source.Grammar.spelling body) other → other = formula) ∧
      formula.Within [] ∧
      (∀ {D : Type} (model : Source.Interpretation D), (∀ valuation, formula.Holds model valuation) ↔
        Fang.Equality.models (tableModel names.view model) output.prepared.replay.problem) ∧
      (GoalDocument.NamedDepth.GoalCountermodel bytes maximumBytes output.prepared.goal →
        ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation) := by
  unfold goalDocument at success
  obtain ⟨output, built, success⟩ := bind_success success
  obtain ⟨values, decodedRun, success⟩ := bind_success success
  have decoded := mapError_success decodedRun
  unfold goalDocumentOf at success
  obtain ⟨names, named, success⟩ := bind_success success
  split at success
  · obtain ⟨rows, _, success⟩ := bind_success success
    obtain ⟨negated, negatedRun, success⟩ := bind_success success
    obtain ⟨parents, parentsRun, success⟩ := bind_success success
    obtain ⟨group, groupRun, _⟩ := bind_success success
    obtain ⟨preparedRun, checkedRun⟩ := buildGoal_witness built
    obtain ⟨_, _, wellFormed, _⟩ := SplitCitedDocument.buildSplit_spec checkedRun
    have printed := groupRun
    unfold Expanded.sapRow at printed
    obtain ⟨quoted, _, printed⟩ := bind_success printed
    obtain ⟨body, bodyRun, printed⟩ := bind_success printed
    obtain ⟨formula, formulaRun, parsed, _, unique, _⟩ := Group.groupText_spec bodyRun
    refine ⟨output, values, names, negated, parents, group, quoted, body, formula, built, decoded, named,
      goal_entry built decoded, negatedRun, GoalRows.negatedRow_reads negatedRun, ?_, groupRun,
      (Except.ok.inj printed).symm, Expanded.sap_annotation parentsRun, formulaRun, parsed, unique,
      (Group.groupFormula_spec formulaRun).2.1, (Group.groupFormula_spec formulaRun).2.2, fun countermodel => ?_⟩
    · rw [GoalDocument.NamedDepth.groupParents, GoalDocument.NamedDepth.premiseEntries_names]
    · obtain ⟨D, nonempty, model, holds⟩ := Roles.Signed.DepthNamed.prepareGoalNamed_models preparedRun countermodel
      exact ⟨D, nonempty, Expanded.namedModel names model,
        NamedExport.group_models (attachNames_spec named).1
          (extendedWellFormed output.checked.certificate.definitions.length wellFormed) formulaRun model holds⟩
  · cases success

/-- The group row of a printed single-file split inputs document, as the version-8
    `InputsDocument.NamedDepth.inputsDocument_group` states it: the row cites the premises and negated conjectures
    of the decoded input in order, its body has exactly one reading, a closed formula that holds in a source model
    exactly when the prepared problem holds in the model read through the names, and that reading has SAP for the
    inputs task. -/
theorem inputsDocument_group {limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
    maximumLiterals file proposed groupLabel definitionLabels labels text}
    (success : inputsDocument limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
      maximumLiterals file proposed groupLabel definitionLabels labels = .ok text) :
    ∃ (output : InputsOutput) (values : List Roles.Bytes.Entry), ∃ names parents group quoted body formula,
      buildInputs limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates maximumLiterals =
        .ok output ∧
      Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes = .ok values ∧
      attachNames output.replay output.checked.certificate.definitions.length proposed = .ok names ∧
      InputsDocument.NamedDepth.groupParents values =
        (Roles.positiveInputs (Roles.Bytes.source values)).map Roles.Declaration.metadata ∧
      Expanded.sapRow names output.replay.problem groupLabel parents = .ok group ∧
      group = Expanded.groupRowText quoted body (Expanded.groupAnnotation parents) ∧
      DataText (Expanded.groupAnnotation parents)
        (Expanded.sapDatum (InputsDocument.NamedDepth.groupParents values)) ∧
      Group.groupFormula names output.replay.problem = .ok formula ∧
      FormulaText.ParsesFormula (Source.Grammar.spelling body) formula ∧
      (∀ other, FormulaText.ParsesFormula (Source.Grammar.spelling body) other → other = formula) ∧
      formula.Within [] ∧
      (∀ {D : Type} (model : Source.Interpretation D), (∀ valuation, formula.Holds model valuation) ↔
        Fang.Equality.models (tableModel names.view model) output.replay.problem) ∧
      (Roles.Bytes.BytesInputsSatisfiable bytes maximumBytes →
        ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation) := by
  unfold inputsDocument at success
  obtain ⟨output, built, success⟩ := bind_success success
  obtain ⟨values, decodedRun, success⟩ := bind_success success
  unfold inputsDocumentOf at success
  obtain ⟨names, named, success⟩ := bind_success success
  split at success
  · obtain ⟨rows, _, success⟩ := bind_success success
    obtain ⟨parents, parentsRun, success⟩ := bind_success success
    obtain ⟨group, groupRun, _⟩ := bind_success success
    obtain ⟨replayRun, checkedRun⟩ := buildInputs_witness built
    obtain ⟨_, _, wellFormed, _⟩ := SplitCitedDocument.buildSplit_spec checkedRun
    have printed := groupRun
    unfold Expanded.sapRow at printed
    obtain ⟨quoted, _, printed⟩ := bind_success printed
    obtain ⟨body, bodyRun, printed⟩ := bind_success printed
    obtain ⟨formula, formulaRun, parsed, _, unique, _⟩ := Group.groupText_spec bodyRun
    exact ⟨output, values, names, parents, group, quoted, body, formula, built, mapError_success decodedRun, named,
      InputsDocument.NamedDepth.groupParents_names values, groupRun, (Except.ok.inj printed).symm,
      Expanded.sap_annotation parentsRun, formulaRun, parsed, unique, (Group.groupFormula_spec formulaRun).2.1,
      (Group.groupFormula_spec formulaRun).2.2, fun satisfiable => by
        obtain ⟨D, nonempty, model, holds⟩ :=
          Roles.Signed.DepthNamed.prepareInputsNamed_models replayRun satisfiable
        exact ⟨D, nonempty, Expanded.namedModel names model,
          NamedExport.group_models (attachNames_spec named).1
            (extendedWellFormed output.checked.certificate.definitions.length wellFormed) formulaRun model holds⟩⟩
  · cases success

end Fang.TptpCandidate.SplitSingleDocument

namespace Fang.QuantifiedEqualityTstp.SplitRouteDocument
open Aeneas.Std
open Fang.TptpCandidate Fang.TptpCandidate.FullFof Fang.TptpCandidate.FullFof.Integration TstpText
open FangQuantifiedEqualityReplay (bind_success mapError_success)

/-- The group row of a printed single-file split document, as the version-8 `NamedExport.documentD_group_sap`
    states it: the row cites every declaration in order, its body has exactly one reading, a closed formula that
    holds in a source model exactly when the prepared problem holds in the model read through the names, and that
    reading has SAP for the original bytes. -/
theorem singleDocument_group {limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
    maximumLiterals file proposed groupLabel definitionLabels labels text}
    (success : singleDocument limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
      maximumLiterals file proposed groupLabel definitionLabels labels = .ok text) :
    ∃ (built : Built), ∃ names parents group quoted body formula,
      buildSingle limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates maximumLiterals =
        .ok built ∧
      attachNames built.prepared.original.functions built.prepared built.checked.certificate.definitions.length
        proposed = .ok names ∧
      ((originals built).map Declaration.name).mapM Expanded.parentText = .ok parents ∧
      Expanded.sapRow names built.prepared.problem groupLabel parents = .ok group ∧
      group = Expanded.groupRowText quoted body (Expanded.groupAnnotation parents) ∧
      DataText (Expanded.groupAnnotation parents) (Expanded.sapDatum ((originals built).map Declaration.name)) ∧
      Group.groupFormula names built.prepared.problem = .ok formula ∧
      FormulaText.ParsesFormula (Source.Grammar.spelling body) formula ∧
      (∀ other, FormulaText.ParsesFormula (Source.Grammar.spelling body) other → other = formula) ∧
      formula.Within [] ∧
      (∀ {D : Type} (model : Source.Interpretation D), (∀ valuation, formula.Holds model valuation) ↔
        Fang.Equality.models (tableModel names.view model) built.prepared.problem) ∧
      (CnfBoolean.BytesSatisfiable bytes maximumBytes →
        ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation) := by
  unfold singleDocument at success
  obtain ⟨built, builtRun, success⟩ := bind_success success
  have builtOk := builtRun
  unfold singleDocumentOf at success
  obtain ⟨names, named, success⟩ := bind_success success
  split at success
  · obtain ⟨sources, _, success⟩ := bind_success success
    obtain ⟨parents, parentsRun, success⟩ := bind_success success
    obtain ⟨group, groupRun, _⟩ := bind_success success
    unfold buildSingle at builtRun
    obtain ⟨prepared, preparedRun, builtRun⟩ := bind_success builtRun
    obtain ⟨checked, checkedRun, builtRun⟩ := bind_success builtRun
    cases builtRun
    obtain ⟨_, _, wellFormed, _⟩ := SplitCitedDocument.buildSplit_spec checkedRun
    have printed := groupRun
    unfold Expanded.sapRow at printed
    obtain ⟨quoted, _, printed⟩ := bind_success printed
    obtain ⟨body, bodyRun, printed⟩ := bind_success printed
    obtain ⟨formula, formulaRun, parsed, _, unique, _⟩ := Group.groupText_spec bodyRun
    exact ⟨⟨prepared, checked⟩, names, parents, group, quoted, body, formula, builtOk, named, parentsRun, groupRun,
      (Except.ok.inj printed).symm, Expanded.sap_annotation parentsRun, formulaRun, parsed, unique,
      (Group.groupFormula_spec formulaRun).2.1, (Group.groupFormula_spec formulaRun).2.2, fun satisfiable => by
        obtain ⟨D, nonempty, model, holds⟩ := Named.prepareNamedD_models (mapError_success preparedRun) satisfiable
        exact ⟨D, nonempty, Expanded.namedModel names model,
          NamedExport.group_models (attachNames_spec named).1
            (SplitSingleDocument.extendedWellFormed checked.certificate.definitions.length wellFormed) formulaRun
            model holds⟩⟩
  · cases success

open Fang.TptpCandidate.FullFof.Coverage (Key Item Bundle expand declarationsOf)
open Fang.TptpCandidate.FullFof.Coverage.FramerLimit (Frame FrameSound)

/-- The group row of a printed axiom bundle split document, as the version-8
    `Expanded.BundleLimit.bundleDocument_group_sap` states it: the row cites every declaration of the expansion in
    order, its body has exactly one reading, a closed formula that holds in a source model exactly when the
    prepared problem holds in the model read through the names, and that reading has SAP for the bundle under a
    sound frame. -/
theorem bundleDocument_group {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes proof limits maximumPredicates maximumLiterals stem proposed groupLabel definitionLabels
      labels text}
    (success : bundleDocument frame files maximumBytes proof limits maximumPredicates maximumLiterals stem proposed
      groupLabel definitionLabels labels = .ok text) :
    ∃ (built : Built), ∃ bundle items names parents group quoted body formula,
      buildBundle frame files maximumBytes proof limits maximumPredicates maximumLiterals = .ok built ∧
      frame files maximumBytes = .ok bundle ∧ expand bundle Coverage.BundleV8.bundleFuel = .ok items ∧
      attachNames (Expanded.Bundle.renameObjects stem built.prepared.original.functions) built.prepared
        built.checked.certificate.definitions.length proposed = .ok names ∧
      ((declarationsOf bundle items).map Declaration.name).mapM Expanded.parentText = .ok parents ∧
      Expanded.sapRow names built.prepared.problem groupLabel parents = .ok group ∧
      group = Expanded.groupRowText quoted body (Expanded.groupAnnotation parents) ∧
      DataText (Expanded.groupAnnotation parents)
        (Expanded.sapDatum ((declarationsOf bundle items).map Declaration.name)) ∧
      Group.groupFormula names built.prepared.problem = .ok formula ∧
      FormulaText.ParsesFormula (Source.Grammar.spelling body) formula ∧
      (∀ other, FormulaText.ParsesFormula (Source.Grammar.spelling body) other → other = formula) ∧
      formula.Within [] ∧
      (∀ {D : Type} (model : Source.Interpretation D), (∀ valuation, formula.Holds model valuation) ↔
        Fang.Equality.models (tableModel names.view model) built.prepared.problem) ∧
      (Coverage.FramerLimit.ByteBundleSatisfiable frame files maximumBytes Coverage.BundleV8.bundleFuel →
        ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation) := by
  unfold bundleDocument at success
  obtain ⟨built, builtRun, success⟩ := bind_success success
  have builtOk := builtRun
  unfold bundleDocumentOf at success
  split at success
  · cases success
  · rename_i bundle framed
    split at success
    · cases success
    · rename_i items expanded
      split at success
      · obtain ⟨names, named, success⟩ := bind_success success
        obtain ⟨sources, _, success⟩ := bind_success success
        obtain ⟨parents, parentsRun, success⟩ := bind_success success
        obtain ⟨group, groupRun, _⟩ := bind_success success
        unfold buildBundle at builtRun
        obtain ⟨prepared, preparedRun, builtRun⟩ := bind_success builtRun
        obtain ⟨checked, checkedRun, builtRun⟩ := bind_success builtRun
        cases builtRun
        obtain ⟨_, _, wellFormed, _⟩ := SplitCitedDocument.buildSplit_spec checkedRun
        have printed := groupRun
        unfold Expanded.sapRow at printed
        obtain ⟨quoted, _, printed⟩ := bind_success printed
        obtain ⟨body, bodyRun, printed⟩ := bind_success printed
        obtain ⟨formula, formulaRun, parsed, _, unique, _⟩ := Group.groupText_spec bodyRun
        exact ⟨⟨prepared, checked⟩, bundle, items, names, parents, group, quoted, body, formula, builtOk, framed,
          expanded, named, parentsRun, groupRun, (Except.ok.inj printed).symm, Expanded.sap_annotation parentsRun, formulaRun, parsed,
          unique, (Group.groupFormula_spec formulaRun).2.1, (Group.groupFormula_spec formulaRun).2.2,
          fun satisfiable => by
            obtain ⟨D, nonempty, model, holds⟩ :=
              Expanded.BundleLimit.prepareBundle_models frameSound (mapError_success preparedRun) satisfiable
            exact ⟨D, nonempty, Expanded.namedModel names model,
              NamedExport.group_models (attachNames_spec named).1
                (SplitSingleDocument.extendedWellFormed checked.certificate.definitions.length wellFormed)
                formulaRun model holds⟩⟩
      · cases success

end Fang.QuantifiedEqualityTstp.SplitRouteDocument
