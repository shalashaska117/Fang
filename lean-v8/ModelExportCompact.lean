/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The finite model document of an accepted certificate with folded tables. Each export first runs the entry of
   `ModelFastEntries.lean` for its path, so nothing is printed for a model the checker does not accept, then builds the
   document of `ModelExport.lean` for the dense expansion of the model read from the certificate: every folded table
   replaced by the dense table of all its cells (`Folded.expand`), unless the folded tables would expand to more cells
   than the layout enumerates in one table (`documentC`), which is refused before expanding.
   `expandModel_interpretation` states that the expansion is the accepted model's interpretation, and each
   `export...V2_describes` theorem adds the meaning of the path, the statements the model satisfies and `Describes`
   for the expansion. A certificate without
   folded tables is its own expansion (`expandModel_embed`), so on such a certificate each new export returns exactly
   the old export's result whenever the old check finishes within the steps the new one leaves (`export...V2_eq`).

   The document lists, for each table, the cells that differ from a default: a sparse table's stated default, or the
   most frequent value of a dense or folded table (smallest on ties; `tableDefault` of `ModelDocument`). Two
   certificates of one model therefore give the same document when those defaults agree, and otherwise two documents
   that each describe the same model (`Describes`) with different exception lists. -/
import ModelExport
import ModelFastEntries

namespace Fang.TptpCandidate.FullFof.Model.Fast

open Fang.TptpCandidate.FullFof.Model

/-! The dense expansion. -/

def expandTables (size : Nat) (folded : Std.HashMap (String × Nat) Folded)
    (tables : Std.HashMap (String × Nat) Table) : Std.HashMap (String × Nat) Table :=
  folded.fold (fun expanded key table => expanded.insert key (table.expand (size + 1) key.2)) tables

/-- Every folded table of the model as the dense table of its cells. -/
def expandModel (model : CModel) : FiniteModel where
  size := model.base.size
  functions := expandTables model.base.size model.functions model.base.functions
  predicates := expandTables model.base.size model.predicates model.base.predicates

theorem foldl_insert_absent (size : Nat) : ∀ (pairs : List ((String × Nat) × Folded))
    (tables : Std.HashMap (String × Nat) Table) (key : String × Nat),
    (∀ pair ∈ pairs, (pair.1 == key) = false) →
    (pairs.foldl (fun expanded pair => expanded.insert pair.1 (pair.2.expand (size + 1) pair.1.2)) tables)[key]? =
      tables[key]?
  | [], _, _, _ => rfl
  | pair :: rest, tables, key, absent => by
    simp only [List.foldl_cons]
    rw [foldl_insert_absent size rest _ key (fun other member => absent other (List.mem_cons_of_mem _ member)),
      Std.HashMap.getElem?_insert, absent pair (List.mem_cons_self ..)]
    rfl

theorem foldl_insert_present (size : Nat) : ∀ (pairs : List ((String × Nat) × Folded))
    (tables : Std.HashMap (String × Nat) Table) (key : String × Nat) (table : Folded),
    pairs.Pairwise (fun first second => (first.1 == second.1) = false) → (key, table) ∈ pairs →
    (pairs.foldl (fun expanded pair => expanded.insert pair.1 (pair.2.expand (size + 1) pair.1.2)) tables)[key]? =
      some (table.expand (size + 1) key.2)
  | [], _, _, _, _, member => by cases member
  | pair :: rest, tables, key, table, distinct, member => by
    simp only [List.foldl_cons]
    obtain ⟨headApart, restDistinct⟩ := List.pairwise_cons.mp distinct
    rcases List.mem_cons.mp member with same | later
    · subst same
      rw [foldl_insert_absent size rest _ key (fun other inside => by
          have apart := headApart other inside
          rw [Bool.eq_false_iff] at apart ⊢
          intro equal
          exact apart (by simp only [beq_iff_eq] at equal ⊢; exact equal.symm)),
        Std.HashMap.getElem?_insert_self]
    · exact foldl_insert_present size rest _ key table restDistinct later

theorem expandTables_get (size : Nat) (folded : Std.HashMap (String × Nat) Folded)
    (tables : Std.HashMap (String × Nat) Table) (key : String × Nat) : (expandTables size folded tables)[key]? =
      match folded[key]? with
      | some table => some (table.expand (size + 1) key.2)
      | none => tables[key]? := by
  unfold expandTables
  rw [Std.HashMap.fold_eq_foldl_toList]
  cases found : folded[key]? with
  | some table =>
    exact foldl_insert_present size _ tables key table Std.HashMap.distinct_keys_toList
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found)
  | none =>
    refine foldl_insert_absent size _ tables key ?_
    intro pair member
    rw [Bool.eq_false_iff]
    intro equal
    simp only [beq_iff_eq] at equal
    have inside := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp member
    rw [equal, found] at inside
    cases inside

theorem expandModel_function (model : CModel) (symbol : String) (arguments : List model.base.Element) :
    (expandModel model).function symbol arguments = model.function symbol arguments := by
  have small : ∀ value ∈ arguments.map Fin.val, value < model.base.size + 1 := by
    intro value member
    obtain ⟨element, _, rfl⟩ := List.mem_map.mp member
    exact element.isLt
  have read := Folded.expand_read (base := model.base.size + 1) (values := arguments.map Fin.val) (small := small)
  rw [List.length_map] at read
  unfold FiniteModel.function CModel.function
  simp only [foldedAt_eq, expandModel, expandTables_get]
  cases model.functions[(symbol, arguments.length)]? with
  | some table =>
    simp only [read]
    rfl
  | none => rfl

theorem expandModel_predicate (model : CModel) (symbol : String) (arguments : List model.base.Element) :
    (expandModel model).predicate symbol arguments = model.predicate symbol arguments := by
  have small : ∀ value ∈ arguments.map Fin.val, value < model.base.size + 1 := by
    intro value member
    obtain ⟨element, _, rfl⟩ := List.mem_map.mp member
    exact element.isLt
  have read := Folded.expand_read (base := model.base.size + 1) (values := arguments.map Fin.val) (small := small)
  rw [List.length_map] at read
  unfold FiniteModel.predicate CModel.predicate
  simp only [foldedAt_eq, expandModel, expandTables_get]
  cases model.predicates[(symbol, arguments.length)]? with
  | some table => simp only [read]
  | none => rfl

/-- The expansion is the accepted model's interpretation. -/
theorem expandModel_interpretation (model : CModel) :
    (expandModel model).interpretation = model.lookup.interpretation := by
  have functions : (expandModel model).function = model.function :=
    funext fun symbol => funext fun arguments => expandModel_function model symbol arguments
  have predicates : (expandModel model).predicate = model.predicate :=
    funext fun symbol => funext fun arguments => expandModel_predicate model symbol arguments
  show Source.Interpretation.mk (expandModel model).function
      (fun symbol arguments => (expandModel model).predicate symbol arguments = true) =
    Source.Interpretation.mk model.function (fun symbol arguments => model.predicate symbol arguments = true)
  rw [functions, predicates]
  rfl

theorem expandTables_empty (size : Nat) (tables : Std.HashMap (String × Nat) Table) :
    expandTables size {} tables = tables := by
  unfold expandTables
  rw [Std.HashMap.fold_eq_foldl_toList, Std.HashMap.toList_empty]
  rfl

/-- A model without folded tables is its own expansion. -/
theorem expandModel_embed (model : FiniteModel) : expandModel (embed model) = model := by
  cases model
  simp only [expandModel, embed, expandTables_empty]

/-! The expansion's size, known before expanding. -/

/-- Cells the folded tables expand to, from their keys alone. -/
def foldedCells (model : CModel) : Nat :=
  model.functions.fold (fun total key _ => total + (model.base.size + 1) ^ key.2) 0 +
    model.predicates.fold (fun total key _ => total + (model.base.size + 1) ^ key.2) 0

/-- The document of the dense expansion. The expansion is not built when it would hold more cells than the layout
    enumerates in one table; the refusal is the document's own table bound. -/
def documentC (limits : Limits) (layout : Layout) (model : CModel) (statements : List Formula)
    (objects : List String) (comment : Option String) : Except String String :=
  if foldedCells model ≤ layout.enumeration then
    exportDocument limits layout (expandModel model) statements objects comment
  else .error "resource.export.table"

theorem documentC_ok {limits : Limits} {layout : Layout} {model : CModel} {statements : List Formula}
    {objects : List String} {comment : Option String} {text : String}
    (printed : documentC limits layout model statements objects comment = .ok text) :
    exportDocument limits layout (expandModel model) statements objects comment = .ok text := by
  unfold documentC at printed
  split at printed
  · exact printed
  · cases printed

theorem documentC_embed (limits : Limits) (layout : Layout) (model : FiniteModel) (statements : List Formula)
    (objects : List String) (comment : Option String) :
    documentC limits layout (embed model) statements objects comment =
      exportDocument limits layout model statements objects comment := by
  have empty : foldedCells (embed model) = 0 := by
    simp only [foldedCells, embed, Std.HashMap.fold_eq_foldl_toList, Std.HashMap.toList_empty, List.foldl_nil]
  simp only [documentC, empty, Nat.zero_le, ↓reduceIte, expandModel_embed]

theorem embed_interpretation (model : FiniteModel) : (embed model).lookup.interpretation = model.interpretation := by
  have functions : (embed model).function = model.function := by
    funext symbol arguments
    simp only [CModel.function, foldedAt_eq, embed, Std.HashMap.getElem?_empty]
  have predicates : (embed model).predicate = model.predicate := by
    funext symbol arguments
    simp only [CModel.predicate, foldedAt_eq, embed, Std.HashMap.getElem?_empty]
  show Source.Interpretation.mk (embed model).function
      (fun symbol arguments => (embed model).predicate symbol arguments = true) =
    Source.Interpretation.mk model.function (fun symbol arguments => model.predicate symbol arguments = true)
  rw [functions, predicates]
  rfl

/-! The exports. -/

def exportSingleV2 (limits : Limits) (work : Nat) (layout : Layout) (declarationLimit : Nat) (bytes : List UInt8)
    (maximumBytes : Nat) (certificate : String) : Except ExportFailure String :=
  match acceptsSingleV2 limits work declarationLimit bytes maximumBytes certificate with
  | .error problem => .error (.check problem)
  | .ok () =>
    match Integration.decodeBytesLimited declarationLimit bytes maximumBytes with
    | .error _ => .error (.document "export-error: input")
    | .ok values =>
      match readModelC limits certificate (source values) with
      | .error _ => .error (.document "export-error: certificate")
      | .ok model => (documentC limits layout model (source values) [] none).mapError .document

def exportBundleV2 (limits : Limits) (work : Nat) (layout : Layout) (files : List (Coverage.Key × List UInt8))
    (maximumBytes : Nat) (certificate : String) : Except ExportFailure String :=
  match acceptsBundleV2 limits work Coverage.BundleLimit.limited files maximumBytes certificate with
  | .error problem => .error (.check problem)
  | .ok () =>
    match Coverage.BundleLimit.limited files maximumBytes with
    | .error _ => .error (.document "export-error: input")
    | .ok bundle =>
      match Coverage.expand bundle Coverage.BundleV8.bundleFuel with
      | .error _ => .error (.document "export-error: input")
      | .ok items =>
        match readModelC limits certificate (source (Coverage.declarationsOf bundle items)) with
        | .error _ => .error (.document "export-error: certificate")
        | .ok model => (documentC limits layout model (source (Coverage.declarationsOf bundle items))
            (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)) none).mapError .document

def exportInputsV2 (limits : Limits) (work : Nat) (layout : Layout) (files : List (Coverage.Key × List UInt8))
    (maximumBytes : Nat) (certificate : String) : Except ExportFailure String :=
  match acceptsInputsV2 limits work Roles.Bundle.V3.limited files maximumBytes certificate with
  | .error problem => .error (.check problem)
  | .ok () =>
    match readRoles Roles.Bundle.V3.limited files maximumBytes with
    | .error _ => .error (.document "export-error: input")
    | .ok read =>
      match readModelC limits certificate (roleStatements read.1 read.2) with
      | .error _ => .error (.document "export-error: certificate")
      | .ok model => (documentC limits layout model (roleStatements read.1 read.2)
          (Roles.Bundle.V2.objectsOf read.1 read.2) none).mapError .document

def exportGoalV2 (limits : Limits) (work : Nat) (layout : Layout) (files : List (Coverage.Key × List UInt8))
    (maximumBytes index : Nat) (certificate : String) : Except ExportFailure String :=
  match acceptsGoalV2 limits work Roles.Bundle.V3.limited files maximumBytes index certificate with
  | .error problem => .error (.check problem)
  | .ok _ =>
    match readRoles Roles.Bundle.V3.limited files maximumBytes with
    | .error _ => .error (.document "export-error: input")
    | .ok read =>
      match (Roles.Bundle.goalItems read.1 read.2)[index]? with
      | none => .error (.document "export-error: input")
      | some pair =>
        match goalComment pair.2.original.name with
        | .error problem => .error (.document problem)
        | .ok comment =>
          match readModelC limits certificate (roleStatements read.1 read.2) with
          | .error _ => .error (.document "export-error: certificate")
          | .ok model => (documentC limits layout model (roleStatements read.1 read.2)
              (Roles.Bundle.V2.objectsOf read.1 read.2) (some comment)).mapError .document

/-! What each printed document is. -/

theorem exportSingleV2_describes {limits : Limits} {work : Nat} {layout : Layout} {declarationLimit : Nat}
    {bytes : List UInt8} {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportSingleV2 limits work layout declarationLimit bytes maximumBytes certificate = .ok text) :
    CnfBoolean.BytesSatisfiable bytes maximumBytes ∧
      ∃ values model, Integration.decodeBytesLimited declarationLimit bytes maximumBytes = .ok values ∧
        readModelC limits certificate (source values) = .ok model ∧
        (expandModel model).interpretation = model.lookup.interpretation ∧
        (∀ formula ∈ source values, ∀ valuation, formula.Holds (expandModel model).interpretation valuation) ∧
        Describes layout (expandModel model) (source values) none text := by
  unfold exportSingleV2 at exported
  split at exported
  · cases exported
  · rename_i accepted
    split at exported
    · cases exported
    · rename_i values decoded
      split at exported
      · cases exported
      · rename_i model read
        refine ⟨acceptsSingleV2_satisfiable accepted, values, model, decoded, read, expandModel_interpretation model,
          ?_, exportDocument_describes (documentC_ok (mapError_ok exported))⟩
        rw [expandModel_interpretation]
        exact acceptsSingleV2_holds accepted decoded read

theorem exportBundleV2_describes {limits : Limits} {work : Nat} {layout : Layout} {files : List
    (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportBundleV2 limits work layout files maximumBytes certificate = .ok text) :
    Coverage.FramerLimit.ByteBundleSatisfiable Coverage.BundleLimit.limitedSpecification files maximumBytes
        Coverage.BundleV8.bundleFuel ∧
      ∃ bundle items model, Coverage.BundleLimit.limitedSpecification files maximumBytes = .ok bundle ∧
        Coverage.expand bundle Coverage.BundleV8.bundleFuel = .ok items ∧
        readModelC limits certificate (source (Coverage.declarationsOf bundle items)) = .ok model ∧
        (expandModel model).interpretation = model.lookup.interpretation ∧
        (∀ formula ∈ source (Coverage.declarationsOf bundle items), ∀ valuation,
          formula.Holds (expandModel model).interpretation valuation) ∧
        Describes layout (expandModel model) (source (Coverage.declarationsOf bundle items)) none text := by
  unfold exportBundleV2 at exported
  split at exported
  · cases exported
  · rename_i accepted
    split at exported
    · cases exported
    · rename_i bundle framed
      split at exported
      · cases exported
      · rename_i items expanded
        split at exported
        · cases exported
        · rename_i model read
          have specification := framed
          rw [Coverage.BundleLimit.limited_eq] at specification
          refine ⟨acceptsBundleV2_satisfiable accepted, bundle, items, model, specification, expanded, read,
            expandModel_interpretation model, ?_, exportDocument_describes (documentC_ok (mapError_ok exported))⟩
          rw [expandModel_interpretation]
          exact (acceptsBundleV2_holds accepted framed expanded read).1

theorem exportInputsV2_describes {limits : Limits} {work : Nat} {layout : Layout} {files : List
    (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportInputsV2 limits work layout files maximumBytes certificate = .ok text) :
    Roles.Bundle.V3.ByteInputsSatisfiable Roles.Bundle.V3.limitedSpecification files maximumBytes
        Roles.Bundle.bundleFuel ∧
      ∃ read model, readRoles Roles.Bundle.V3.limitedSpecification files maximumBytes = .ok read ∧
        readModelC limits certificate (roleStatements read.1 read.2) = .ok model ∧
        (expandModel model).interpretation = model.lookup.interpretation ∧
        (∀ formula ∈ (Roles.positiveInputs (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
          Roles.Declaration.original, ∀ valuation, formula.Holds (expandModel model).interpretation valuation) ∧
        Describes layout (expandModel model) (roleStatements read.1 read.2) none text := by
  unfold exportInputsV2 at exported
  split at exported
  · cases exported
  · rename_i accepted
    split at exported
    · cases exported
    · rename_i read readRun
      split at exported
      · cases exported
      · rename_i model modelRun
        have specification := readRun
        rw [Roles.Bundle.V3.limited_eq] at specification
        refine ⟨acceptsInputsV2_satisfiable accepted, read, model, specification, modelRun,
          expandModel_interpretation model, ?_, exportDocument_describes (documentC_ok (mapError_ok exported))⟩
        rw [expandModel_interpretation]
        exact (acceptsInputsV2_holds accepted readRun modelRun).1

theorem exportGoalV2_describes {limits : Limits} {work : Nat} {layout : Layout} {files : List
    (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String} {text : String}
    (exported : exportGoalV2 limits work layout files maximumBytes index certificate = .ok text) :
    Roles.Bundle.V3.ByteCounterSatisfiable Roles.Bundle.V3.limitedSpecification files maximumBytes
        Roles.Bundle.bundleFuel ∧
      ∃ read pair model comment, readRoles Roles.Bundle.V3.limitedSpecification files maximumBytes = .ok read ∧
        (Roles.Bundle.goalItems read.1 read.2)[index]? = some pair ∧
        goalComment pair.2.original.name = .ok comment ∧
        readModelC limits certificate (roleStatements read.1 read.2) = .ok model ∧
        (expandModel model).interpretation = model.lookup.interpretation ∧
        (∀ formula ∈ (Roles.premises (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
          Roles.Declaration.original, ∀ valuation, formula.Holds (expandModel model).interpretation valuation) ∧
        (¬ ∀ valuation, pair.2.original.body.formula.Holds (expandModel model).interpretation valuation) ∧
        Describes layout (expandModel model) (roleStatements read.1 read.2) (some comment) text := by
  unfold exportGoalV2 at exported
  split at exported
  · cases exported
  · rename_i item accepted
    split at exported
    · cases exported
    · rename_i read readRun
      split at exported
      · cases exported
      · rename_i pair selected
        split at exported
        · cases exported
        · rename_i comment commented
          split at exported
          · cases exported
          · rename_i model modelRun
            have specification := readRun
            rw [Roles.Bundle.V3.limited_eq] at specification
            obtain ⟨_, premises, _, refuted⟩ := acceptsGoalV2_holds accepted readRun selected modelRun
            refine ⟨acceptsGoalV2_counterSatisfiable accepted, read, pair, model, comment, specification,
              selected, commented, modelRun, expandModel_interpretation model, ?_, ?_,
              exportDocument_describes (documentC_ok (mapError_ok exported))⟩
            · rw [expandModel_interpretation]
              exact premises
            · rw [expandModel_interpretation]
              exact refuted

/-! Without folded tables, the old exports. -/

/-- The read model, then the document: the same for a certificate without folded tables. -/
theorem readExpanded_old {limits : Limits} {certificate : String} {statements : List Formula} {α : Type}
    (old : oldFormat certificate = true) (printC : CModel → Except ExportFailure α)
    (print : FiniteModel → Except ExportFailure α) (same : ∀ model, printC (embed model) = print model) :
    (match readModelC limits certificate statements with
      | .error _ => .error (.document "export-error: certificate")
      | .ok model => printC model : Except ExportFailure α) =
    (match readModel limits certificate statements with
      | .error _ => .error (.document "export-error: certificate")
      | .ok model => print model : Except ExportFailure α) := by
  rw [readModelC_old old]
  cases readModel limits certificate statements with
  | error problem => rfl
  | ok plain =>
    dsimp only [Except.map]
    exact same plain

theorem exportSingleV2_eq {limits : Limits} {work : Nat} {layout : Layout} {declarationLimit : Nat} {bytes : List UInt8}
    {maximumBytes : Nat} {certificate : String} (old : oldFormat certificate = true)
    (finished : acceptsSingle { limits with maximumWork := limits.maximumWork - work }
      declarationLimit bytes maximumBytes certificate ≠ .error .work) :
    exportSingleV2 limits work layout declarationLimit bytes maximumBytes certificate =
      exportSingle limits layout declarationLimit bytes maximumBytes certificate := by
  unfold exportSingleV2 exportSingle
  rw [acceptsSingleV2_eq old finished]
  cases acceptsSingle limits declarationLimit bytes maximumBytes certificate with
  | error problem => rfl
  | ok accepted =>
    cases accepted
    dsimp only
    cases Integration.decodeBytesLimited declarationLimit bytes maximumBytes with
    | error problem => rfl
    | ok values =>
      dsimp only
      exact readExpanded_old old _ _ (fun model => by rw [documentC_embed])

theorem exportBundleV2_eq {limits : Limits} {work : Nat} {layout : Layout} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes : Nat} {certificate : String} (old : oldFormat certificate = true)
    (finished : acceptsBundle { limits with maximumWork := limits.maximumWork - work }
      Coverage.BundleLimit.limited files maximumBytes certificate ≠ .error .work) :
    exportBundleV2 limits work layout files maximumBytes certificate =
      exportBundle limits layout files maximumBytes certificate := by
  unfold exportBundleV2 exportBundle
  rw [acceptsBundleV2_eq old finished]
  cases acceptsBundle limits Coverage.BundleLimit.limited files maximumBytes certificate with
  | error problem => rfl
  | ok accepted =>
    cases accepted
    dsimp only
    cases Coverage.BundleLimit.limited files maximumBytes with
    | error problem => rfl
    | ok bundle =>
      dsimp only
      cases Coverage.expand bundle Coverage.BundleV8.bundleFuel with
      | error problem => rfl
      | ok items =>
        dsimp only
        exact readExpanded_old old _ _ (fun model => by rw [documentC_embed])

theorem exportInputsV2_eq {limits : Limits} {work : Nat} {layout : Layout} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes : Nat} {certificate : String} (old : oldFormat certificate = true)
    (finished : acceptsInputs { limits with maximumWork := limits.maximumWork - work }
      Roles.Bundle.V3.limited files maximumBytes certificate ≠ .error .work) :
    exportInputsV2 limits work layout files maximumBytes certificate =
      exportInputs limits layout files maximumBytes certificate := by
  unfold exportInputsV2 exportInputs
  rw [acceptsInputsV2_eq old finished]
  cases acceptsInputs limits Roles.Bundle.V3.limited files maximumBytes certificate with
  | error problem => rfl
  | ok accepted =>
    cases accepted
    dsimp only
    cases readRoles Roles.Bundle.V3.limited files maximumBytes with
    | error problem => rfl
    | ok read =>
      dsimp only
      exact readExpanded_old old _ _ (fun model => by rw [documentC_embed])

theorem exportGoalV2_eq {limits : Limits} {work : Nat} {layout : Layout} {files : List (Coverage.Key × List UInt8)}
    {maximumBytes index : Nat} {certificate : String} (old : oldFormat certificate = true)
    (finished : acceptsGoal { limits with maximumWork := limits.maximumWork - work }
      Roles.Bundle.V3.limited files maximumBytes index certificate ≠ .error .work) :
    exportGoalV2 limits work layout files maximumBytes index certificate =
      exportGoal limits layout files maximumBytes index certificate := by
  unfold exportGoalV2 exportGoal
  rw [acceptsGoalV2_eq old finished]
  cases acceptsGoal limits Roles.Bundle.V3.limited files maximumBytes index certificate with
  | error problem => rfl
  | ok item =>
    dsimp only
    cases readRoles Roles.Bundle.V3.limited files maximumBytes with
    | error problem => rfl
    | ok read =>
      dsimp only
      cases (Roles.Bundle.goalItems read.1 read.2)[index]? with
      | none => rfl
      | some pair =>
        dsimp only
        cases goalComment pair.2.original.name with
        | error problem => rfl
        | ok comment =>
          dsimp only
          exact readExpanded_old old _ _ (fun model => by rw [documentC_embed])

end Fang.TptpCandidate.FullFof.Model.Fast
