/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Path-specific corollaries of `exportDocument_determines` for the four exports the installed model exporter runs
   (`exportSingleV2`, `exportBundleV2`, `exportInputsV2` and `exportGoalV2`).

   `Fixes` is what `exportDocument_determines` concludes about a printed text, together with a witness: the rows hold
   in the named model, whose element names stay apart. Each `export...V2_fixes` theorem states, for a printed document,
   the meaning of its path, the statements the dense expansion of the accepted model satisfies, and `Fixes` for that
   expansion: in any interpretation where every row of the document holds and the element names stay apart, the
   element names form a bijection with the model's elements that commutes with every described function and
   predicate symbol, and such an interpretation exists.

   `holds_map` transports the truth of a formula along such a bijection. With it, each `export...V2_models` theorem
   states what the printed text itself guarantees: every interpretation that satisfies the document's rows with its
   element names apart satisfies each input statement of the path whose function symbols name no distinct object
   (single file, bundle, inputs), or each premise of that kind and falsifies the selected conjecture when it names no
   distinct object (goal). Statements with distinct objects keep the guarantee of `Fixes` on the objects the model
   keeps apart; they are not transported here. Each `_models` theorem also states that some interpretation satisfies
   the rows with the names apart, so its universal statement is not vacuous.

   `fastWork_le_maximumWork` states the production budget relation the plan of `ModelFastEntries` needs to stay
   within `maximumWork` steps in all, so that a change of either constant that breaks it fails the build. -/
import ModelExportCompact
import ModelExportComplete

namespace Fang.TptpCandidate.FullFof.Model.Fast

open Fang.TptpCandidate.FullFof
open Fang.TptpCandidate.FullFof.Model
open NamedQuantified (update)

/-! The production budget. -/

/-- The installed checker and exporter run the plan of `ModelFastEntries` with `fastWork`: the new check with
    `fastWork` steps, then, on a certificate without folded tables, the old check with the `maximumWork - fastWork`
    steps left. With this bound the two never evaluate more than `maximumWork` steps together. -/
theorem fastWork_le_maximumWork : fastWork ≤ defaultLimits.maximumWork := by decide

theorem fastWork_total : fastWork + (defaultLimits.maximumWork - fastWork) = defaultLimits.maximumWork :=
  Nat.add_sub_cancel' fastWork_le_maximumWork

/-! Truth along a bijection. -/

theorem eval_map {D E : Type} {source : Source.Interpretation D} {target : Source.Interpretation E} (map : D → E)
    (valuation : String → D) (term : Source.Term)
    (same : ∀ symbol ∈ Arity.termFunctions term, ∀ arguments : List D, arguments.length = symbol.2 →
      target.function symbol.1 (arguments.map map) = map (source.function symbol.1 arguments)) :
    term.eval target (fun key => map (valuation key)) = map (term.eval source valuation) := by
  cases term with
  | var key => simp only [Source.Term.eval]
  | app symbol arguments =>
    simp only [Source.Term.eval]
    have inner : arguments.map (Source.Term.eval target (fun key => map (valuation key))) =
        (arguments.map (Source.Term.eval source valuation)).map map := by
      rw [List.map_map]
      exact List.map_congr_left fun child member => eval_map map valuation child fun found inside =>
        same found (by
          simp only [Arity.termFunctions, List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨child, member, inside⟩)
    rw [inner]
    exact same (symbol, arguments.length) (by simp [Arity.termFunctions]) _ (by simp)
termination_by sizeOf term

theorem update_map {D E : Type} (map : D → E) (valuation : String → D) (binder : String) (value : D) :
    update (fun key => map (valuation key)) binder (map value) =
      fun key => map (update valuation binder value key) := by
  funext key
  by_cases equal : key = binder
  · simp [update, equal]
  · simp [update, equal]

/-- A bijection that commutes with the function and predicate symbols of a formula keeps its truth value. -/
theorem holds_map {D E : Type} {source : Source.Interpretation D} {target : Source.Interpretation E} {map : D → E}
    (injective : Function.Injective map) (surjective : Function.Surjective map) (formula : Formula)
    (functions : ∀ symbol ∈ formula.functions, ∀ arguments : List D, arguments.length = symbol.2 →
      target.function symbol.1 (arguments.map map) = map (source.function symbol.1 arguments))
    (predicates : ∀ symbol ∈ formula.predicates, ∀ arguments : List D, arguments.length = symbol.2 →
      (target.predicate symbol.1 (arguments.map map) ↔ source.predicate symbol.1 arguments)) :
    ∀ valuation : String → D,
      formula.Holds target (fun key => map (valuation key)) ↔ formula.Holds source valuation := by
  induction formula with
  | atom label arguments =>
    intro valuation
    have values : arguments.map (Source.Term.eval target (fun key => map (valuation key))) =
        (arguments.map (Source.Term.eval source valuation)).map map := by
      rw [List.map_map]
      exact List.map_congr_left fun term member => eval_map map valuation term fun symbol inside =>
        functions symbol (by
          simp only [Formula.functions, List.mem_flatMap]
          exact ⟨term, member, inside⟩)
    simp only [Formula.Holds, values]
    exact predicates (label, arguments.length) (by simp [Formula.predicates]) _ (by simp)
  | equal first second =>
    intro valuation
    have firstSame := eval_map map valuation first fun symbol inside =>
      functions symbol (by simp only [Formula.functions, List.mem_append]; exact Or.inl inside)
    have secondSame := eval_map map valuation second fun symbol inside =>
      functions symbol (by simp only [Formula.functions, List.mem_append]; exact Or.inr inside)
    simp only [Formula.Holds, firstSame, secondSame]
    exact injective.eq_iff
  | truth => intro _; exact Iff.rfl
  | falsity => intro _; exact Iff.rfl
  | neg body ih =>
    intro valuation
    simp only [Formula.Holds]
    exact not_congr (ih functions predicates valuation)
  | pair operator first second ihFirst ihSecond =>
    intro valuation
    simp only [Formula.Holds]
    rw [ihFirst
        (fun symbol inside => functions symbol (by simp only [Formula.functions, List.mem_append]; exact Or.inl inside))
        (fun symbol inside => predicates symbol (by simp only [Formula.predicates, List.mem_append]; exact Or.inl inside))
        valuation,
      ihSecond
        (fun symbol inside => functions symbol (by simp only [Formula.functions, List.mem_append]; exact Or.inr inside))
        (fun symbol inside => predicates symbol (by simp only [Formula.predicates, List.mem_append]; exact Or.inr inside))
        valuation]
  | all binder body ih =>
    intro valuation
    simp only [Formula.Holds]
    constructor
    · intro holds value
      have moved := holds (map value)
      rw [update_map] at moved
      exact (ih functions predicates (update valuation binder value)).mp moved
    · intro holds value
      obtain ⟨original, rfl⟩ := surjective value
      rw [update_map]
      exact (ih functions predicates (update valuation binder original)).mpr (holds original)
  | ex binder body ih =>
    intro valuation
    simp only [Formula.Holds]
    constructor
    · rintro ⟨value, holds⟩
      obtain ⟨original, rfl⟩ := surjective value
      rw [update_map] at holds
      exact ⟨original, (ih functions predicates (update valuation binder original)).mp holds⟩
    · rintro ⟨value, holds⟩
      refine ⟨map value, ?_⟩
      rw [update_map]
      exact (ih functions predicates (update valuation binder value)).mpr holds

/-- Every valuation into the target of a surjection is the image of a valuation into its source. -/
theorem valuation_image {D E : Type} {map : D → E} (surjective : Function.Surjective map) (valuation : String → E) :
    ∃ original : String → D, (fun key => map (original key)) = valuation :=
  ⟨fun key => Classical.choose (surjective (valuation key)),
    funext fun key => Classical.choose_spec (surjective (valuation key))⟩

/-! What a printed document fixes. -/

/-- The element names of a document are pairwise apart in the named model, which interprets each name as its own
    element. -/
theorem named_apart {model : FiniteModel} {names : List String} (length : names.length = model.size + 1)
    (distinct : names.Nodup) : NamesApart (model.named names).interpretation names := by
  intro first firstIn second secondIn different same
  obtain ⟨i, hi, hfirst⟩ := List.getElem_of_mem firstIn
  obtain ⟨j, hj, hsecond⟩ := List.getElem_of_mem secondIn
  have gi : names.getD i "" = first := by simp [List.getD_eq_getElem?_getD, hi, hfirst]
  have gj : names.getD j "" = second := by simp [List.getD_eq_getElem?_getD, hj, hsecond]
  have ei := named_element length distinct (⟨i, by omega⟩ : model.Element)
  have ej := named_element length distinct (⟨j, by omega⟩ : model.Element)
  simp only [gi] at ei
  simp only [gj] at ej
  have equal : (⟨i, by omega⟩ : model.Element) = ⟨j, by omega⟩ := by
    rw [← ei, ← ej]
    exact same
  have : i = j := congrArg Fin.val equal
  subst this
  exact different (hfirst.symm.trans hsecond)

/-- What a printed `text` fixes. Its rows hold in the named model, whose element names stay apart, so the
    interpretations of the last conjunct exist. Every interpretation in which the rows hold and the names stay apart is
    a renaming of the model on every described symbol, and on the input distinct objects when the model keeps them
    apart (the conclusion of `exportDocument_determines`). -/
def Fixes (model : FiniteModel) (statements : List Formula) (objects : List String) (comment : Option String)
    (text : String) : Prop :=
  ∃ names rows, documentText false comment rows = .ok text ∧
    (∀ row ∈ rows, ∀ valuation, row.formula.Holds (model.named names).interpretation valuation) ∧
    NamesApart (model.named names).interpretation names ∧
    ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
      NamesApart J names →
      Function.Injective (elementOf J model names) ∧ Function.Surjective (elementOf J model names) ∧
      (∀ symbol ∈ describedFunctions statements, ∀ cells : List model.Element, cells.length = symbol.2 →
        J.function symbol.1 (cells.map (elementOf J model names)) =
          elementOf J model names (model.function symbol.1 cells)) ∧
      (∀ symbol ∈ describedPredicates statements, ∀ cells : List model.Element, cells.length = symbol.2 →
        (J.predicate symbol.1 (cells.map (elementOf J model names)) ↔ model.predicate symbol.1 cells = true)) ∧
      (separated model objects = true → ∀ object ∈ objects,
        J.function object [] = elementOf J model names (model.function object []))

theorem exportDocument_fixes {limits : Limits} {layout : Layout} {model : FiniteModel} {statements : List Formula}
    {objects : List String} {comment : Option String} {text : String}
    (exported : exportDocument limits layout model statements objects comment = .ok text) :
    Fixes model statements objects comment text := by
  unfold exportDocument at exported
  split at exported
  · cases exported
  · rename_i names rows built
    have facts := buildDocument_facts built
    obtain ⟨_, _, _, _, _, rowsHold⟩ := facts
    obtain ⟨length, distinct, agree, made, stem, rfl⟩ := buildDocument_checks built
    split at exported
    · rename_i printed checked printedText _
      split at exported
      · split at exported
        · cases exported
        · split at exported
          · cases exported
          · split at exported
            · cases exported
              refine ⟨elementNames model objects stem, rows, printedText, rowsHold, named_apart length distinct,
                fun D J holds apart => ?_⟩
              obtain ⟨injective, surjective, functionsAgree, predicatesAgree⟩ :=
                documentRows_determine length distinct made holds apart
              refine ⟨injective, surjective, ?_, ?_, ?_⟩
              · intro symbol member cells count
                rw [functionsAgree symbol member cells count]
                congr 1
                exact named_function_agree length distinct agree
                  (mem_allFunctions.mpr (mem_describedFunctions.mp member).1) cells count
              · intro symbol member cells count
                exact predicatesAgree symbol member cells count
              · intro objectsApart object member
                simp only [elementOf]
                rw [elementNames_getD, elementName_object objectsApart member]
            · cases exported
            · cases exported
      · cases exported
    · cases exported
    · cases exported

theorem documentC_fixes {limits : Limits} {layout : Layout} {model : CModel} {statements : List Formula}
    {objects : List String} {comment : Option String} {text : String}
    (printed : documentC limits layout model statements objects comment = .ok text) :
    Fixes (expandModel model) statements objects comment text :=
  exportDocument_fixes (documentC_ok printed)

/-- Some interpretation satisfies the rows with the names apart: the named model, when the rows hold there. -/
theorem witnessed {model : FiniteModel} {names : List String} {rows : List Row}
    (rowsHold : ∀ row ∈ rows, ∀ valuation, row.formula.Holds (model.named names).interpretation valuation)
    (apart : NamesApart (model.named names).interpretation names) :
    ∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
      NamesApart J names :=
  ⟨_, (model.named names).interpretation, rowsHold, apart⟩

/-- A statement of the document whose function symbols name no distinct object has the same truth value, under all
    valuations, in the model and in every interpretation that satisfies the document's rows with its names apart; such
    an interpretation exists. -/
theorem Fixes.holds_iff {model : FiniteModel} {statements : List Formula} {objects : List String}
    {comment : Option String} {text : String} (fixes : Fixes model statements objects comment text) :
    ∃ names rows, documentText false comment rows = .ok text ∧
      (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
        NamesApart J names) ∧
      ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
        NamesApart J names → ∀ formula ∈ statements, (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) →
          ((∀ valuation, formula.Holds model.interpretation valuation) ↔ ∀ valuation, formula.Holds J valuation) := by
  obtain ⟨names, rows, printed, rowsHold, namedApart, determined⟩ := fixes
  refine ⟨names, rows, printed, witnessed rowsHold namedApart, fun D J holds apart formula member plain => ?_⟩
  obtain ⟨injective, surjective, functions, predicates, _⟩ := determined D J holds apart
  have transported := holds_map (source := model.interpretation) (target := J) injective surjective formula
    (fun symbol inside cells count =>
      functions symbol (mem_describedFunctions.mpr ⟨⟨formula, member, inside⟩, plain symbol inside⟩) cells count)
    (fun symbol inside cells count =>
      predicates symbol (mem_describedPredicates.mpr ⟨formula, member, inside⟩) cells count)
  constructor
  · intro always valuation
    obtain ⟨original, image⟩ := valuation_image surjective valuation
    rw [← image]
    exact (transported original).mpr (always original)
  · intro always valuation
    exact (transported valuation).mp (always _)

/-- The same for any formula whose function and predicate symbols the document describes. -/
theorem Fixes.holds_iff_of {model : FiniteModel} {statements : List Formula} {objects : List String}
    {comment : Option String} {text : String} (fixes : Fixes model statements objects comment text) :
    ∃ names rows, documentText false comment rows = .ok text ∧
      (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
        NamesApart J names) ∧
      ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
        NamesApart J names → ∀ formula : Formula,
          (∀ symbol ∈ formula.functions, symbol ∈ describedFunctions statements) →
          (∀ symbol ∈ formula.predicates, symbol ∈ describedPredicates statements) →
          ((∀ valuation, formula.Holds model.interpretation valuation) ↔ ∀ valuation, formula.Holds J valuation) := by
  obtain ⟨names, rows, printed, rowsHold, namedApart, determined⟩ := fixes
  refine ⟨names, rows, printed, witnessed rowsHold namedApart,
    fun D J holds apart formula functionsIn predicatesIn => ?_⟩
  obtain ⟨injective, surjective, functions, predicates, _⟩ := determined D J holds apart
  have transported := holds_map (source := model.interpretation) (target := J) injective surjective formula
    (fun symbol inside cells count => functions symbol (functionsIn symbol inside) cells count)
    (fun symbol inside cells count => predicates symbol (predicatesIn symbol inside) cells count)
  constructor
  · intro always valuation
    obtain ⟨original, image⟩ := valuation_image surjective valuation
    rw [← image]
    exact (transported original).mpr (always original)
  · intro always valuation
    exact (transported valuation).mp (always _)

/-! Membership in the document's statements. -/

theorem positiveInputs_statement {read : Roles.Bundle.RoleBundle × List Coverage.Item} {formula : Formula}
    (member : formula ∈ (Roles.positiveInputs (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
      Roles.Declaration.original) :
    formula ∈ roleStatements read.1 read.2 := by
  obtain ⟨declaration, inside, rfl⟩ := List.mem_map.mp member
  exact List.mem_map.mpr ⟨declaration, (List.mem_filter.mp inside).1, rfl⟩

theorem premises_statement {read : Roles.Bundle.RoleBundle × List Coverage.Item} {formula : Formula}
    (member : formula ∈ (Roles.premises (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
      Roles.Declaration.original) :
    formula ∈ roleStatements read.1 read.2 := by
  obtain ⟨declaration, inside, rfl⟩ := List.mem_map.mp member
  exact List.mem_map.mpr ⟨declaration, (List.mem_filter.mp inside).1, rfl⟩

theorem goalItems_entry {bundle : Roles.Bundle.RoleBundle} {items : List Coverage.Item}
    {pair : Coverage.Item × Roles.Bytes.Entry} (member : pair ∈ Roles.Bundle.goalItems bundle items) :
    pair.2 ∈ Roles.Bundle.entriesOf bundle items := by
  unfold Roles.Bundle.goalItems at member
  obtain ⟨inside, _⟩ := List.mem_filter.mp member
  obtain ⟨item, listed, found⟩ := List.mem_filterMap.mp inside
  unfold Roles.Bundle.entriesOf
  refine List.mem_filterMap.mpr ⟨item, listed, ?_⟩
  split at found
  · rename_i value same
    cases found
    simp_all
  · cases found

theorem goal_statement {read : Roles.Bundle.RoleBundle × List Coverage.Item} {index : Nat}
    {pair : Coverage.Item × Roles.Bytes.Entry}
    (selected : (Roles.Bundle.goalItems read.1 read.2)[index]? = some pair) :
    pair.2.original.body.formula ∈ roleStatements read.1 read.2 := by
  have entry := goalItems_entry (List.mem_of_getElem? selected)
  unfold roleStatements Roles.Bytes.source
  rw [List.map_map]
  exact List.mem_map.mpr ⟨pair.2, entry, rfl⟩

/-! The four paths. -/

theorem exportSingleV2_fixes {limits : Limits} {work : Nat} {layout : Layout} {declarationLimit : Nat}
    {bytes : List UInt8} {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportSingleV2 limits work layout declarationLimit bytes maximumBytes certificate = .ok text) :
    CnfBoolean.BytesSatisfiable bytes maximumBytes ∧
      ∃ values model, Integration.decodeBytesLimited declarationLimit bytes maximumBytes = .ok values ∧
        readModelC limits certificate (source values) = .ok model ∧
        (∀ formula ∈ source values, ∀ valuation, formula.Holds (expandModel model).interpretation valuation) ∧
        Fixes (expandModel model) (source values) [] none text := by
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
        refine ⟨acceptsSingleV2_satisfiable accepted, values, model, decoded, read, ?_,
          documentC_fixes (mapError_ok exported)⟩
        rw [expandModel_interpretation]
        exact acceptsSingleV2_holds accepted decoded read

theorem exportBundleV2_fixes {limits : Limits} {work : Nat} {layout : Layout} {files : List
    (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportBundleV2 limits work layout files maximumBytes certificate = .ok text) :
    Coverage.FramerLimit.ByteBundleSatisfiable Coverage.BundleLimit.limitedSpecification files maximumBytes
        Coverage.BundleV8.bundleFuel ∧
      ∃ bundle items model, Coverage.BundleLimit.limitedSpecification files maximumBytes = .ok bundle ∧
        Coverage.expand bundle Coverage.BundleV8.bundleFuel = .ok items ∧
        readModelC limits certificate (source (Coverage.declarationsOf bundle items)) = .ok model ∧
        (∀ formula ∈ source (Coverage.declarationsOf bundle items), ∀ valuation,
          formula.Holds (expandModel model).interpretation valuation) ∧
        Fixes (expandModel model) (source (Coverage.declarationsOf bundle items))
          (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)) none text := by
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
          refine ⟨acceptsBundleV2_satisfiable accepted, bundle, items, model, specification, expanded, read, ?_,
            documentC_fixes (mapError_ok exported)⟩
          rw [expandModel_interpretation]
          exact (acceptsBundleV2_holds accepted framed expanded read).1

theorem exportInputsV2_fixes {limits : Limits} {work : Nat} {layout : Layout} {files : List
    (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportInputsV2 limits work layout files maximumBytes certificate = .ok text) :
    Roles.Bundle.V3.ByteInputsSatisfiable Roles.Bundle.V3.limitedSpecification files maximumBytes
        Roles.Bundle.bundleFuel ∧
      ∃ read model, readRoles Roles.Bundle.V3.limitedSpecification files maximumBytes = .ok read ∧
        readModelC limits certificate (roleStatements read.1 read.2) = .ok model ∧
        (∀ formula ∈ (Roles.positiveInputs (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
          Roles.Declaration.original, ∀ valuation, formula.Holds (expandModel model).interpretation valuation) ∧
        Fixes (expandModel model) (roleStatements read.1 read.2) (Roles.Bundle.V2.objectsOf read.1 read.2) none
          text := by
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
        refine ⟨acceptsInputsV2_satisfiable accepted, read, model, specification, modelRun, ?_,
          documentC_fixes (mapError_ok exported)⟩
        rw [expandModel_interpretation]
        exact (acceptsInputsV2_holds accepted readRun modelRun).1

theorem exportGoalV2_fixes {limits : Limits} {work : Nat} {layout : Layout} {files : List
    (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String} {text : String}
    (exported : exportGoalV2 limits work layout files maximumBytes index certificate = .ok text) :
    Roles.Bundle.V3.ByteCounterSatisfiable Roles.Bundle.V3.limitedSpecification files maximumBytes
        Roles.Bundle.bundleFuel ∧
      ∃ read pair model comment, readRoles Roles.Bundle.V3.limitedSpecification files maximumBytes = .ok read ∧
        (Roles.Bundle.goalItems read.1 read.2)[index]? = some pair ∧
        goalComment pair.2.original.name = .ok comment ∧
        readModelC limits certificate (roleStatements read.1 read.2) = .ok model ∧
        (∀ formula ∈ (Roles.premises (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
          Roles.Declaration.original, ∀ valuation, formula.Holds (expandModel model).interpretation valuation) ∧
        (¬ ∀ valuation, pair.2.original.body.formula.Holds (expandModel model).interpretation valuation) ∧
        Fixes (expandModel model) (roleStatements read.1 read.2) (Roles.Bundle.V2.objectsOf read.1 read.2)
          (some comment) text := by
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
              selected, commented, modelRun, ?_, ?_, documentC_fixes (mapError_ok exported)⟩
            · rw [expandModel_interpretation]
              exact premises
            · rw [expandModel_interpretation]
              exact refuted

/-! What each printed text guarantees by itself. -/

/-- Single file: every interpretation that satisfies the printed rows with the element names apart satisfies every
    input statement whose function symbols name no distinct object. -/
theorem exportSingleV2_models {limits : Limits} {work : Nat} {layout : Layout} {declarationLimit : Nat}
    {bytes : List UInt8} {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportSingleV2 limits work layout declarationLimit bytes maximumBytes certificate = .ok text) :
    ∃ values, Integration.decodeBytesLimited declarationLimit bytes maximumBytes = .ok values ∧
      ∃ names rows, documentText false none rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names → ∀ formula ∈ source values,
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation := by
  obtain ⟨_, values, model, decoded, _, holds, fixes⟩ := exportSingleV2_fixes exported
  obtain ⟨names, rows, printed, witness, transported⟩ := fixes.holds_iff
  exact ⟨values, decoded, names, rows, printed, witness, fun D J rowsHold apart formula member plain =>
    (transported D J rowsHold apart formula member plain).mp (holds formula member)⟩

/-- Bundle: the same for every statement of the expanded bundle. -/
theorem exportBundleV2_models {limits : Limits} {work : Nat} {layout : Layout} {files : List
    (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportBundleV2 limits work layout files maximumBytes certificate = .ok text) :
    ∃ bundle items, Coverage.BundleLimit.limitedSpecification files maximumBytes = .ok bundle ∧
      Coverage.expand bundle Coverage.BundleV8.bundleFuel = .ok items ∧
      ∃ names rows, documentText false none rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names → ∀ formula ∈ source (Coverage.declarationsOf bundle items),
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation := by
  obtain ⟨_, bundle, items, model, framed, expanded, _, holds, fixes⟩ := exportBundleV2_fixes exported
  obtain ⟨names, rows, printed, witness, transported⟩ := fixes.holds_iff
  exact ⟨bundle, items, framed, expanded, names, rows, printed, witness, fun D J rowsHold apart formula member plain =>
    (transported D J rowsHold apart formula member plain).mp (holds formula member)⟩

/-- Inputs: the same for every positive input (axioms, hypotheses and the other non-conjecture roles). -/
theorem exportInputsV2_models {limits : Limits} {work : Nat} {layout : Layout} {files : List
    (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String} {text : String}
    (exported : exportInputsV2 limits work layout files maximumBytes certificate = .ok text) :
    ∃ read, readRoles Roles.Bundle.V3.limitedSpecification files maximumBytes = .ok read ∧
      ∃ names rows, documentText false none rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names →
          ∀ formula ∈ (Roles.positiveInputs (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
            Roles.Declaration.original,
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation := by
  obtain ⟨_, read, model, readRun, _, holds, fixes⟩ := exportInputsV2_fixes exported
  obtain ⟨names, rows, printed, witness, transported⟩ := fixes.holds_iff
  exact ⟨read, readRun, names, rows, printed, witness, fun D J rowsHold apart formula member plain =>
    (transported D J rowsHold apart formula (positiveInputs_statement member) plain).mp (holds formula member)⟩

/-- Goal: every interpretation that satisfies the printed rows with the element names apart satisfies every premise
    whose function symbols name no distinct object, and falsifies the selected conjecture when its function symbols
    name no distinct object. -/
theorem exportGoalV2_models {limits : Limits} {work : Nat} {layout : Layout} {files : List
    (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String} {text : String}
    (exported : exportGoalV2 limits work layout files maximumBytes index certificate = .ok text) :
    ∃ read pair comment, readRoles Roles.Bundle.V3.limitedSpecification files maximumBytes = .ok read ∧
      (Roles.Bundle.goalItems read.1 read.2)[index]? = some pair ∧
      goalComment pair.2.original.name = .ok comment ∧
      ∃ names rows, documentText false (some comment) rows = .ok text ∧
        (∃ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) ∧
          NamesApart J names) ∧
        ∀ (D : Type) (J : Source.Interpretation D), (∀ row ∈ rows, ∀ valuation, row.formula.Holds J valuation) →
          NamesApart J names →
          (∀ formula ∈ (Roles.premises (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
            Roles.Declaration.original,
            (∀ symbol ∈ formula.functions, isObjectName symbol.1 = false) → ∀ valuation, formula.Holds J valuation) ∧
          ((∀ symbol ∈ pair.2.original.body.formula.functions, isObjectName symbol.1 = false) →
            ¬ ∀ valuation, pair.2.original.body.formula.Holds J valuation) := by
  obtain ⟨_, read, pair, model, comment, readRun, selected, commented, _, premises, refuted, fixes⟩ :=
    exportGoalV2_fixes exported
  obtain ⟨names, rows, printed, witness, transported⟩ := fixes.holds_iff
  refine ⟨read, pair, comment, readRun, selected, commented, names, rows, printed,
    witness, fun D J rowsHold apart => ⟨fun formula member plain => ?_, fun plain falsified => ?_⟩⟩
  · exact (transported D J rowsHold apart formula (premises_statement member) plain).mp (premises formula member)
  · exact refuted ((transported D J rowsHold apart _ (goal_statement selected) plain).mpr falsified)

end Fang.TptpCandidate.FullFof.Model.Fast
