/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Every printed split document is sound relative to its source rows, as version-8 documents are. For each
   document function, `_extends` states, with the build and the attached names of `_spec`: the group row's formula
   has SAP for the task; every source model extends to a model of the definition rows in which every function, every
   predicate other than the defined names, the group row, every source row and the negated goal row keep their
   meaning (`SplitExtension.Extends`); in that extension every printed step row holds when the group row holds in
   the model; and so the group row has no model. The source rows avoid the defined spellings because the predicate
   table the names are checked against is the table of those rows, and the defined names come after it. -/
import SplitDefinitionModel
import SplitDocumentSpec

namespace Fang.QuantifiedEqualityTstp.SplitExtension
open Fang.TptpCandidate
open FangQuantifiedEqualityReplay (bind_success mapError_success)

/-! The predicate tables of the preparations. -/

theorem replayNamedTask_tables {input task limits threshold maximumPredicates maximumLiterals prepared}
    (success : Roles.Signed.replayNamedTask input task limits threshold maximumPredicates maximumLiterals =
      .ok prepared) :
    prepared.input = input ∧ input.predicates.length ≤ prepared.predicateArities.length := by
  unfold Roles.Signed.replayNamedTask at success
  obtain ⟨_, _, success⟩ := bind_success success
  obtain ⟨_, _, success⟩ := bind_success success
  obtain ⟨_, _, success⟩ := bind_success success
  obtain ⟨_, _, success⟩ := bind_success success
  obtain ⟨_, _, success⟩ := bind_success success
  obtain ⟨_, _, success⟩ := bind_success success
  obtain ⟨_, _, success⟩ := bind_success success
  obtain ⟨_, _, success⟩ := bind_success success
  cases Except.ok.inj success
  simp

theorem replayNamedFrom_tables {numeric limits threshold maximumPredicates maximumLiterals prepared}
    (success : FullFof.Integration.Named.replayNamedFrom numeric limits threshold maximumPredicates maximumLiterals =
      .ok prepared) :
    prepared.original = numeric ∧ numeric.predicates.length ≤ prepared.predicateArities.length := by
  unfold FullFof.Integration.Named.replayNamedFrom at success
  obtain ⟨_, _, success⟩ := bind_success success
  obtain ⟨_, _, success⟩ := bind_success success
  obtain ⟨_, _, success⟩ := bind_success success
  obtain ⟨_, _, success⟩ := bind_success success
  obtain ⟨_, _, success⟩ := bind_success success
  unfold FullFof.Integration.Named.finishNamed at success
  split at success
  next =>
    obtain ⟨_, _, success⟩ := bind_success success
    obtain ⟨_, _, success⟩ := bind_success success
    obtain ⟨_, _, success⟩ := bind_success success
    cases Except.ok.inj success
    simp
  next => cases success

theorem replayFrom_tables {numeric limits maximumPredicates maximumLiterals prepared}
    (success : FullFof.Coverage.BundleV8.replayFrom numeric limits maximumPredicates maximumLiterals = .ok prepared) :
    prepared.original = numeric ∧ numeric.predicates.length ≤ prepared.predicateArities.length := by
  obtain ⟨_, _, success⟩ := bind_success success
  obtain ⟨_, _, success⟩ := bind_success success
  obtain ⟨_, _, success⟩ := bind_success success
  obtain ⟨_, _, success⟩ := bind_success success
  obtain ⟨_, _, success⟩ := bind_success success
  cases Except.ok.inj success
  simp

/-- The gate of `buildSplit`: every body is well formed over the prepared tables. -/
theorem buildSplit_bodies {problem functions predicates maximum proof built}
    (success : SplitCitedDocument.buildSplit problem functions predicates maximum proof = .ok built) :
    built.certificate.definitions.all
      (fun definition => EqualityCertificateInput.clauseWellFormed functions predicates definition.body) = true := by
  unfold SplitCitedDocument.buildSplit at success
  split at success
  · cases success
  · split at success
    · split at success
      · cases success
      · split at success
        · cases success
        · rename_i gate
          split at success
          · cases success
          · cases success
            simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at gate
            have wellFormed := gate.2
            rw [SplitCertificateInput.certificateWellFormed_spec] at wellFormed
            simp only [Bool.and_eq_true] at wellFormed
            exact wellFormed.1.2
    · cases success

/-- Every predicate of a declaration avoids the defined spellings when the names are checked against the predicate
    table of the declarations and the defined names come after it. -/
theorem declarations_avoid {originalFunctions : List (String × Nat)}
    {declarations : List FullFof.Declaration} {prepared : FangQuantifiedEqualityReplay.Prepared}
    {names : Body.Names} {base : Nat} {definitions : List Equality.Split.Definition}
    (checked : NamedExport.Checked originalFunctions (FullFof.predicateTable (FullFof.source declarations))
      prepared names)
    (fits : Fits names base definitions)
    (above : (FullFof.predicateTable (FullFof.source declarations)).length ≤ base) :
    ∀ declaration ∈ declarations, ∀ symbol ∈ declaration.body.formula.predicates,
      symbol.1 ∉ definedSpellings names definitions :=
  fun _ member => covered_avoids checked fits above (table_covers member)

theorem entries_avoid {originalFunctions : List (String × Nat)} {values : List Roles.Bytes.Entry}
    {prepared : FangQuantifiedEqualityReplay.Prepared} {names : Body.Names} {base : Nat}
    {definitions : List Equality.Split.Definition}
    (checked : NamedExport.Checked originalFunctions
      (FullFof.predicateTable (FullFof.source (values.map Roles.Bytes.Entry.original))) prepared names)
    (fits : Fits names base definitions)
    (above : (FullFof.predicateTable (FullFof.source (values.map Roles.Bytes.Entry.original))).length ≤ base) :
    ∀ entry ∈ values, ∀ symbol ∈ entry.original.body.formula.predicates,
      symbol.1 ∉ definedSpellings names definitions :=
  fun entry member => declarations_avoid checked fits above entry.original (List.mem_map_of_mem member)

/-- The source formulas of entries and a negated goal taken from one of them avoid the defined spellings. -/
theorem goal_sources_avoid {values : List Roles.Bytes.Entry} {names : Body.Names}
    {definitions : List Equality.Split.Definition}
    (entries : ∀ entry ∈ values, ∀ symbol ∈ entry.original.body.formula.predicates,
      symbol.1 ∉ definedSpellings names definitions)
    {goal : FullFof.Formula} (goalEntry : ∃ entry ∈ values, entry.original.body = .fof goal) :
    ∀ source ∈ values.map (fun entry => entry.original.body.formula) ++ [FullFof.Formula.neg goal],
      ∀ symbol ∈ source.predicates, symbol.1 ∉ definedSpellings names definitions := by
  intro source member
  rcases List.mem_append.mp member with fromEntry | isGoal
  · obtain ⟨entry, present, rfl⟩ := List.mem_map.mp fromEntry
    exact entries entry present
  · rw [List.mem_singleton] at isGoal
    subst isGoal
    obtain ⟨entry, present, body⟩ := goalEntry
    intro symbol inside
    apply entries entry present symbol
    rw [body]
    simpa [FullFof.Body.formula, FullFof.Formula.predicates] using inside

theorem sources_avoid {values : List Roles.Bytes.Entry} {names : Body.Names}
    {definitions : List Equality.Split.Definition}
    (entries : ∀ entry ∈ values, ∀ symbol ∈ entry.original.body.formula.predicates,
      symbol.1 ∉ definedSpellings names definitions) :
    ∀ source ∈ values.map (fun entry => entry.original.body.formula),
      ∀ symbol ∈ source.predicates, symbol.1 ∉ definedSpellings names definitions := by
  intro source member
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp member
  exact entries entry present

end Fang.QuantifiedEqualityTstp.SplitExtension

namespace Fang.TptpCandidate.SplitCitedDocument
open Aeneas.Std FullFof
open Roles.Bundle Roles.Bundle.V3 Roles.Bundle.V3.Depth
open Fang.QuantifiedEqualityTstp Fang.TstpText
open FangQuantifiedEqualityReplay (bind_success mapError_success)

/-- A printed split goal document is sound relative to its source rows: the group row has SAP for the goal task,
    every source model extends to the definition rows with the kept source rows, the negated goal row and the group
    row unchanged, every printed step row holds in the extension of a model of the group row, and the group row has
    no model. -/
theorem goalDocument_extends {frame : Frame} (frameSound : Roles.Bundle.V3.Depth.FrameSound frame)
    {maxDepth files maximumBytes index cited proof limits threshold maximumPredicates maximumLiterals
      proposed negatedLabel groupLabel definitionLabels labels text}
    (success : goalDocument frame maxDepth files maximumBytes index cited proof limits threshold maximumPredicates
      maximumLiterals proposed negatedLabel groupLabel definitionLabels labels = .ok text) :
    ∃ (output : GoalOutput) (read : BundleRead) (source : String × Roles.Bytes.Entry) (goal : Formula),
      ∃ names formula,
      buildGoal frame files maximumBytes index cited proof limits threshold maximumPredicates maximumLiterals =
        .ok output ∧
      readBundle frame files maximumBytes = .ok read ∧
      CitedDocument.SourceRows.sourceItem read.bundle output.prepared.item = some source ∧
      CitedDocument.goalFormula source.2 = .ok goal ∧
      attachNames output.prepared.replay output.checked.certificate.definitions.length proposed = .ok names ∧
      Group.groupFormula names output.prepared.replay.problem = .ok formula ∧
      (CitedDocument.GoalCountermodel frame files maximumBytes cited output.prepared.item →
        ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation) ∧
      (¬ ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation) ∧
      ∀ (D : Type) [Nonempty D] (model : Source.Interpretation D),
        SplitExtension.Extends names output.checked.certificate.definitions output.checked.clauses
          ((entriesOf read.bundle (keptItems read.items cited (some output.prepared.item))).map
            (fun entry => entry.original.body.formula) ++ [.neg goal])
          formula model (SplitExtension.extended names output.checked.certificate.definitions model) := by
  obtain ⟨output, read, source, goal, names, _, _, _, group, _, _, built, readRun, sourceAt, goalRun, named, _, _, _,
    _, groupRun, _, _, _, _⟩ := goalDocument_spec success
  obtain ⟨preparedRun, checkedRun⟩ := buildGoal_witness built
  obtain ⟨_, _, wellFormed, dense, steps, _, empty⟩ := buildSplit_spec checkedRun
  have bodies := SplitExtension.buildSplit_bodies checkedRun
  obtain ⟨checkedNames, distinct⟩ := attachNames_spec named
  have fits := SplitExtension.fits_of_checked checkedNames distinct dense
  have printed := groupRun
  unfold Expanded.sapRow at printed
  obtain ⟨_, _, printed⟩ := bind_success printed
  obtain ⟨body, bodyRun, _⟩ := bind_success printed
  obtain ⟨formula, formulaRun, _⟩ := Group.groupText_spec bodyRun
  obtain ⟨actual, _, input, _, _, _, _, _, _, actualRun, _, readKept, _, _, _, replayRun⟩ :=
    Named.prepareGoalCited_witness preparedRun
  have sameRead : actual = read := Except.ok.inj (actualRun.symm.trans readRun)
  subst actual
  obtain ⟨sameInput, above⟩ := SplitExtension.replayNamedTask_tables replayRun
  have table := (Roles.Numeric.readSigned_exact readKept).2.2.1
  rw [sameInput, table] at checkedNames
  rw [table] at above
  have entries := SplitExtension.entries_avoid checkedNames fits above
  have kept := (selected_goal_closed frameSound built readRun sourceAt goalRun).1
  have avoid := SplitExtension.goal_sources_avoid entries ⟨source.2, kept, (CitedDocument.goalFormula_spec goalRun).2⟩
  refine ⟨output, read, source, goal, names, formula, built, readRun, sourceAt, goalRun, named, formulaRun, ?_,
    SplitExtension.group_refuted fits wellFormed bodies steps empty formulaRun,
    fun D _ model => SplitExtension.extends_of fits wellFormed bodies steps formulaRun avoid model⟩
  intro countermodel
  obtain ⟨D, nonempty, model, holds⟩ := CitedDocument.prepare_goal_models frameSound preparedRun countermodel
  exact ⟨D, nonempty, Expanded.namedModel names model,
    NamedExport.group_models (attachNames_spec named).1
      (SplitSingleDocument.extendedWellFormed output.checked.certificate.definitions.length wellFormed) formulaRun
      model holds⟩

/-- A printed split inputs document is sound relative to its source rows, as `goalDocument_extends` states for
    goal documents. -/
theorem inputsDocument_extends {frame : Frame} (frameSound : Roles.Bundle.V3.Depth.FrameSound frame)
    {maxDepth files maximumBytes cited proof limits threshold maximumPredicates maximumLiterals
      proposed groupLabel definitionLabels labels text}
    (success : inputsDocument frame maxDepth files maximumBytes cited proof limits threshold maximumPredicates
      maximumLiterals proposed groupLabel definitionLabels labels = .ok text) :
    ∃ (output : InputsOutput) (read : BundleRead), ∃ names formula,
      buildInputs frame files maximumBytes cited proof limits threshold maximumPredicates maximumLiterals =
        .ok output ∧
      readBundle frame files maximumBytes = .ok read ∧
      attachNames output.prepared output.checked.certificate.definitions.length proposed = .ok names ∧
      Group.groupFormula names output.prepared.problem = .ok formula ∧
      (CitedDocument.InputsModel frame files maximumBytes cited →
        ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation) ∧
      (¬ ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation) ∧
      ∀ (D : Type) [Nonempty D] (model : Source.Interpretation D),
        SplitExtension.Extends names output.checked.certificate.definitions output.checked.clauses
          ((entriesOf read.bundle (keptItems read.items cited none)).map (fun entry => entry.original.body.formula))
          formula model (SplitExtension.extended names output.checked.certificate.definitions model) := by
  obtain ⟨output, read, names, _, _, group, _, _, built, readRun, named, _, _, _, groupRun, _, _, _, _⟩ :=
    inputsDocument_spec success
  obtain ⟨preparedRun, checkedRun⟩ := buildInputs_witness built
  obtain ⟨_, _, wellFormed, dense, steps, _, empty⟩ := buildSplit_spec checkedRun
  have bodies := SplitExtension.buildSplit_bodies checkedRun
  obtain ⟨checkedNames, distinct⟩ := attachNames_spec named
  have fits := SplitExtension.fits_of_checked checkedNames distinct dense
  have printed := groupRun
  unfold Expanded.sapRow at printed
  obtain ⟨_, _, printed⟩ := bind_success printed
  obtain ⟨body, bodyRun, _⟩ := bind_success printed
  obtain ⟨formula, formulaRun, _⟩ := Group.groupText_spec bodyRun
  obtain ⟨actual, input, actualRun, _, readKept, replayRun⟩ := Named.prepareInputsCited_witness preparedRun
  have sameRead : actual = read := Except.ok.inj (actualRun.symm.trans readRun)
  subst actual
  obtain ⟨sameInput, above⟩ := SplitExtension.replayNamedTask_tables replayRun
  have table := (Roles.Numeric.readSigned_exact readKept).2.2.1
  rw [sameInput, table] at checkedNames
  rw [table] at above
  have avoid := SplitExtension.sources_avoid (SplitExtension.entries_avoid checkedNames fits above)
  refine ⟨output, read, names, formula, built, readRun, named, formulaRun, ?_,
    SplitExtension.group_refuted fits wellFormed bodies steps empty formulaRun,
    fun D _ model => SplitExtension.extends_of fits wellFormed bodies steps formulaRun avoid model⟩
  intro satisfiable
  obtain ⟨D, nonempty, model, holds⟩ := CitedDocument.prepare_inputs_models frameSound preparedRun satisfiable
  exact ⟨D, nonempty, Expanded.namedModel names model,
    NamedExport.group_models (attachNames_spec named).1
      (SplitSingleDocument.extendedWellFormed output.checked.certificate.definitions.length wellFormed) formulaRun
      model holds⟩

end Fang.TptpCandidate.SplitCitedDocument

namespace Fang.TptpCandidate.SplitSingleDocument
open Aeneas.Std FullFof
open Fang.QuantifiedEqualityTstp Fang.TstpText
open FangQuantifiedEqualityReplay (bind_success mapError_success)

/-- A printed single-file split goal document is sound relative to its source rows, as
    `SplitCitedDocument.goalDocument_extends` states for cited goal documents. -/
theorem goalDocument_extends {limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates
    maximumLiterals file proposed negatedLabel groupLabel definitionLabels labels text}
    (success : goalDocument limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates
      maximumLiterals file proposed negatedLabel groupLabel definitionLabels labels = .ok text) :
    ∃ (output : GoalOutput) (values : List Roles.Bytes.Entry), ∃ names formula,
      buildGoal limit maxDepth bytes maximumBytes index proof limits threshold maximumPredicates maximumLiterals =
        .ok output ∧
      Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes = .ok values ∧
      attachNames output.prepared.replay output.checked.certificate.definitions.length proposed = .ok names ∧
      Group.groupFormula names output.prepared.replay.problem = .ok formula ∧
      (GoalDocument.NamedDepth.GoalCountermodel bytes maximumBytes output.prepared.goal →
        ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation) ∧
      (¬ ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation) ∧
      ∀ (D : Type) [Nonempty D] (model : Source.Interpretation D),
        SplitExtension.Extends names output.checked.certificate.definitions output.checked.clauses
          (values.map (fun entry => entry.original.body.formula) ++ [.neg output.prepared.goal.original])
          formula model (SplitExtension.extended names output.checked.certificate.definitions model) := by
  obtain ⟨output, values, names, _, _, _, group, _, _, built, decoded, named, _, _, _, _, groupRun, _, _, _, _⟩ :=
    goalDocument_spec success
  obtain ⟨preparedRun, checkedRun⟩ := buildGoal_witness built
  obtain ⟨_, _, wellFormed, dense, steps, _, empty⟩ := SplitCitedDocument.buildSplit_spec checkedRun
  have bodies := SplitExtension.buildSplit_bodies checkedRun
  obtain ⟨checkedNames, distinct⟩ := attachNames_spec named
  have fits := SplitExtension.fits_of_checked checkedNames distinct dense
  have printed := groupRun
  unfold Expanded.sapRow at printed
  obtain ⟨_, _, printed⟩ := bind_success printed
  obtain ⟨body, bodyRun, _⟩ := bind_success printed
  obtain ⟨formula, formulaRun, _⟩ := Group.groupText_spec bodyRun
  obtain ⟨other, input, _, _, _, _, otherDecoded, read, _, _, replayRun, _⟩ :=
    Roles.Signed.DepthNamed.prepareGoalNamed_witness preparedRun
  have sameValues : other = values := Except.ok.inj (otherDecoded.symm.trans decoded)
  subst other
  obtain ⟨sameInput, above⟩ := SplitExtension.replayNamedTask_tables replayRun
  have table := (Roles.Numeric.readSigned_exact read).2.2.1
  have tables : (Roles.Signed.tables output.prepared.replay.input).predicates = input.predicates := by
    simp only [sameInput, Roles.Signed.tables]
  rw [tables, table] at checkedNames
  rw [table] at above
  have entries := SplitExtension.entries_avoid checkedNames fits above
  obtain ⟨entry, present, _, _, entryBody⟩ := goal_entry built decoded
  have avoid := SplitExtension.goal_sources_avoid entries ⟨entry, present, entryBody⟩
  refine ⟨output, values, names, formula, built, decoded, named, formulaRun, ?_,
    SplitExtension.group_refuted fits wellFormed bodies steps empty formulaRun,
    fun D _ model => SplitExtension.extends_of fits wellFormed bodies steps formulaRun avoid model⟩
  intro countermodel
  obtain ⟨D, nonempty, model, holds⟩ := Roles.Signed.DepthNamed.prepareGoalNamed_models preparedRun countermodel
  exact ⟨D, nonempty, Expanded.namedModel names model,
    NamedExport.group_models (attachNames_spec named).1
      (extendedWellFormed output.checked.certificate.definitions.length wellFormed) formulaRun model holds⟩

/-- A printed single-file split inputs document is sound relative to its source rows. -/
theorem inputsDocument_extends {limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
    maximumLiterals file proposed groupLabel definitionLabels labels text}
    (success : inputsDocument limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
      maximumLiterals file proposed groupLabel definitionLabels labels = .ok text) :
    ∃ (output : InputsOutput) (values : List Roles.Bytes.Entry), ∃ names formula,
      buildInputs limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates maximumLiterals =
        .ok output ∧
      Roles.Bytes.decodeBytesUpToD limit maxDepth bytes maximumBytes = .ok values ∧
      attachNames output.replay output.checked.certificate.definitions.length proposed = .ok names ∧
      Group.groupFormula names output.replay.problem = .ok formula ∧
      (Roles.Bytes.BytesInputsSatisfiable bytes maximumBytes →
        ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation) ∧
      (¬ ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation) ∧
      ∀ (D : Type) [Nonempty D] (model : Source.Interpretation D),
        SplitExtension.Extends names output.checked.certificate.definitions output.checked.clauses
          (values.map (fun entry => entry.original.body.formula))
          formula model (SplitExtension.extended names output.checked.certificate.definitions model) := by
  obtain ⟨output, values, names, _, _, group, _, _, built, decoded, named, _, _, _, groupRun, _, _, _, _⟩ :=
    inputsDocument_spec success
  obtain ⟨replayRun, checkedRun⟩ := buildInputs_witness built
  obtain ⟨_, _, wellFormed, dense, steps, _, empty⟩ := SplitCitedDocument.buildSplit_spec checkedRun
  have bodies := SplitExtension.buildSplit_bodies checkedRun
  obtain ⟨checkedNames, distinct⟩ := attachNames_spec named
  have fits := SplitExtension.fits_of_checked checkedNames distinct dense
  have printed := groupRun
  unfold Expanded.sapRow at printed
  obtain ⟨_, _, printed⟩ := bind_success printed
  obtain ⟨body, bodyRun, _⟩ := bind_success printed
  obtain ⟨formula, formulaRun, _⟩ := Group.groupText_spec bodyRun
  obtain ⟨other, input, otherDecoded, read, _, taskRun⟩ :=
    Roles.Signed.DepthNamed.prepareInputsNamed_witness replayRun
  have sameValues : other = values := Except.ok.inj (otherDecoded.symm.trans decoded)
  subst other
  obtain ⟨sameInput, above⟩ := SplitExtension.replayNamedTask_tables taskRun
  have table := (Roles.Numeric.readSigned_exact read).2.2.1
  have tables : (Roles.Signed.tables output.replay.input).predicates = input.predicates := by
    simp only [sameInput, Roles.Signed.tables]
  rw [tables, table] at checkedNames
  rw [table] at above
  have avoid := SplitExtension.sources_avoid (SplitExtension.entries_avoid checkedNames fits above)
  refine ⟨output, values, names, formula, built, decoded, named, formulaRun, ?_,
    SplitExtension.group_refuted fits wellFormed bodies steps empty formulaRun,
    fun D _ model => SplitExtension.extends_of fits wellFormed bodies steps formulaRun avoid model⟩
  intro satisfiable
  obtain ⟨D, nonempty, model, holds⟩ := Roles.Signed.DepthNamed.prepareInputsNamed_models replayRun satisfiable
  exact ⟨D, nonempty, Expanded.namedModel names model,
    NamedExport.group_models (attachNames_spec named).1
      (extendedWellFormed output.checked.certificate.definitions.length wellFormed) formulaRun model holds⟩

end Fang.TptpCandidate.SplitSingleDocument

namespace Fang.QuantifiedEqualityTstp.SplitRouteDocument
open Aeneas.Std
open Fang.TptpCandidate Fang.TptpCandidate.FullFof Fang.TptpCandidate.FullFof.Integration TstpText
open FangQuantifiedEqualityReplay (bind_success mapError_success)

/-- A printed single-file split document is sound relative to its source rows: the group row has SAP for the
    original bytes, every source model extends to the definition rows with the source rows and the group row
    unchanged, every printed step row holds in the extension of a model of the group row, and the group row has no
    model. -/
theorem singleDocument_extends {limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
    maximumLiterals file proposed groupLabel definitionLabels labels text}
    (success : singleDocument limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates
      maximumLiterals file proposed groupLabel definitionLabels labels = .ok text) :
    ∃ (built : Built), ∃ names formula,
      buildSingle limit maxDepth bytes maximumBytes proof limits threshold maximumPredicates maximumLiterals =
        .ok built ∧
      attachNames built.prepared.original.functions built.prepared built.checked.certificate.definitions.length
        proposed = .ok names ∧
      Group.groupFormula names built.prepared.problem = .ok formula ∧
      (CnfBoolean.BytesSatisfiable bytes maximumBytes →
        ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation) ∧
      (¬ ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation) ∧
      ∀ (D : Type) [Nonempty D] (model : Source.Interpretation D),
        SplitExtension.Extends names built.checked.certificate.definitions built.checked.clauses
          ((originals built).map (fun declaration => declaration.body.formula))
          formula model (SplitExtension.extended names built.checked.certificate.definitions model) := by
  obtain ⟨built, names, _, _, group, _, _, builtRun, named, _, _, _, groupRun, _, _, _⟩ :=
    singleDocument_spec success
  have builtOk := builtRun
  unfold buildSingle at builtRun
  obtain ⟨prepared, preparedRun, builtRun⟩ := bind_success builtRun
  obtain ⟨checked, checkedRun, builtRun⟩ := bind_success builtRun
  cases builtRun
  obtain ⟨_, _, wellFormed, dense, steps, _, empty⟩ := SplitCitedDocument.buildSplit_spec checkedRun
  have bodies := SplitExtension.buildSplit_bodies checkedRun
  obtain ⟨checkedNames, distinct⟩ := attachNames_spec named
  have fits := SplitExtension.fits_of_checked checkedNames distinct dense
  have printed := groupRun
  unfold Expanded.sapRow at printed
  obtain ⟨_, _, printed⟩ := bind_success printed
  obtain ⟨body, bodyRun, _⟩ := bind_success printed
  obtain ⟨formula, formulaRun, _⟩ := Group.groupText_spec bodyRun
  have preparedOk := mapError_success preparedRun
  obtain ⟨numeric, decodedRun, replayRun⟩ := bind_success preparedOk
  obtain ⟨values, _, numericRun⟩ := decodeNumericLimitedD_witness (mapError_success decodedRun)
  obtain ⟨sameOriginal, above⟩ := SplitExtension.replayNamedFrom_tables replayRun
  obtain ⟨_, table, rowsSame⟩ := readInput_tables numericRun
  have originalsSame : originals ⟨prepared, checked⟩ = values := by
    show prepared.original.rows.map NumericRow.original = values
    rw [sameOriginal]
    exact rowsSame
  rw [sameOriginal, table] at checkedNames
  rw [table] at above
  have declarations := SplitExtension.declarations_avoid checkedNames fits above
  have avoid : ∀ source ∈ (originals ⟨prepared, checked⟩).map (fun declaration => declaration.body.formula),
      ∀ symbol ∈ source.predicates, symbol.1 ∉ SplitExtension.definedSpellings names checked.certificate.definitions := by
    intro source member
    rw [originalsSame] at member
    obtain ⟨declaration, present, rfl⟩ := List.mem_map.mp member
    exact declarations declaration present
  refine ⟨⟨prepared, checked⟩, names, formula, builtOk, named, formulaRun, ?_,
    SplitExtension.group_refuted fits wellFormed bodies steps empty formulaRun,
    fun D _ model => SplitExtension.extends_of fits wellFormed bodies steps formulaRun avoid model⟩
  intro satisfiable
  obtain ⟨D, nonempty, model, holds⟩ := Named.prepareNamedD_models preparedOk satisfiable
  exact ⟨D, nonempty, Expanded.namedModel names model,
    NamedExport.group_models (attachNames_spec named).1
      (SplitSingleDocument.extendedWellFormed checked.certificate.definitions.length wellFormed) formulaRun model
      holds⟩

open Fang.TptpCandidate.FullFof.Coverage (Key Item Bundle expand declarationsOf)
open Fang.TptpCandidate.FullFof.Coverage.FramerLimit (Frame FrameSound)

/-- A printed axiom bundle split document is sound relative to its source rows, as `singleDocument_extends`
    states for single-file documents, with SAP for the bundle under a sound frame. -/
theorem bundleDocument_extends {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes proof limits maximumPredicates maximumLiterals stem proposed groupLabel definitionLabels
      labels text}
    (success : bundleDocument frame files maximumBytes proof limits maximumPredicates maximumLiterals stem proposed
      groupLabel definitionLabels labels = .ok text) :
    ∃ (built : Built), ∃ bundle items names formula,
      buildBundle frame files maximumBytes proof limits maximumPredicates maximumLiterals = .ok built ∧
      frame files maximumBytes = .ok bundle ∧ expand bundle Coverage.BundleV8.bundleFuel = .ok items ∧
      attachNames (Expanded.Bundle.renameObjects stem built.prepared.original.functions) built.prepared
        built.checked.certificate.definitions.length proposed = .ok names ∧
      Group.groupFormula names built.prepared.problem = .ok formula ∧
      (Coverage.FramerLimit.ByteBundleSatisfiable frame files maximumBytes Coverage.BundleV8.bundleFuel →
        ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation) ∧
      (¬ ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation) ∧
      ∀ (D : Type) [Nonempty D] (model : Source.Interpretation D),
        SplitExtension.Extends names built.checked.certificate.definitions built.checked.clauses
          ((declarationsOf bundle items).map (fun declaration => declaration.body.formula))
          formula model (SplitExtension.extended names built.checked.certificate.definitions model) := by
  obtain ⟨built, bundle, items, names, _, _, group, _, _, builtRun, framed, expanded, _, named, _, _, groupRun, _, _,
    _⟩ := bundleDocument_spec success
  have builtOk := builtRun
  unfold buildBundle at builtRun
  obtain ⟨prepared, preparedRun, builtRun⟩ := bind_success builtRun
  obtain ⟨checked, checkedRun, builtRun⟩ := bind_success builtRun
  cases builtRun
  obtain ⟨_, _, wellFormed, dense, steps, _, empty⟩ := SplitCitedDocument.buildSplit_spec checkedRun
  have bodies := SplitExtension.buildSplit_bodies checkedRun
  obtain ⟨checkedNames, distinct⟩ := attachNames_spec named
  have fits := SplitExtension.fits_of_checked checkedNames distinct dense
  have printed := groupRun
  unfold Expanded.sapRow at printed
  obtain ⟨_, _, printed⟩ := bind_success printed
  obtain ⟨body, bodyRun, _⟩ := bind_success printed
  obtain ⟨formula, formulaRun, _⟩ := Group.groupText_spec bodyRun
  have preparedOk := mapError_success preparedRun
  obtain ⟨numeric, numericRun, replayRun⟩ := bind_success preparedOk
  obtain ⟨otherBundle, otherItems, input, otherFramed, _, otherExpanded, encoded, numericSame⟩ :=
    Coverage.BundleLimit.bundleNumeric_witness (mapError_success numericRun)
  have sameBundle : otherBundle = bundle := Except.ok.inj (otherFramed.symm.trans framed)
  subst otherBundle
  have sameItems : otherItems = items := Except.ok.inj (otherExpanded.symm.trans expanded)
  subst otherItems
  obtain ⟨sameOriginal, above⟩ := SplitExtension.replayFrom_tables (mapError_success replayRun)
  have table := (readInput_tables encoded).2.1
  have numericPredicates : numeric.predicates =
      FullFof.predicateTable (FullFof.source (declarationsOf bundle items)) := by
    rw [numericSame, (Coverage.BundleV8.withGenerated_tables _ _).2, table]
  rw [sameOriginal, numericPredicates] at checkedNames
  rw [numericPredicates] at above
  have declarations := SplitExtension.declarations_avoid checkedNames fits above
  have avoid : ∀ source ∈ (declarationsOf bundle items).map (fun declaration => declaration.body.formula),
      ∀ symbol ∈ source.predicates, symbol.1 ∉ SplitExtension.definedSpellings names checked.certificate.definitions := by
    intro source member
    obtain ⟨declaration, present, rfl⟩ := List.mem_map.mp member
    exact declarations declaration present
  refine ⟨⟨prepared, checked⟩, bundle, items, names, formula, builtOk, framed, expanded, named, formulaRun, ?_,
    SplitExtension.group_refuted fits wellFormed bodies steps empty formulaRun,
    fun D _ model => SplitExtension.extends_of fits wellFormed bodies steps formulaRun avoid model⟩
  intro satisfiable
  obtain ⟨D, nonempty, model, holds⟩ := Expanded.BundleLimit.prepareBundle_models frameSound preparedOk satisfiable
  exact ⟨D, nonempty, Expanded.namedModel names model,
    NamedExport.group_models (attachNames_spec named).1
      (SplitSingleDocument.extendedWellFormed checked.certificate.definitions.length wellFormed) formulaRun model
      holds⟩

end Fang.QuantifiedEqualityTstp.SplitRouteDocument
