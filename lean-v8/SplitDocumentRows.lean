/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   TSTP rows of a version-9 split certificate. Each definition is printed as an introduced definition of a fresh
   nullary predicate, `( name => ! [X..] : body ) & ( ! [X..] : body => name )`, with role `definition` and source
   `introduced(definition,[new_symbols(definition,[name])])`. Ordinary steps are printed by `Rows.renderRow`;
   component and split steps cite the definitions they use. `renderSteps_correspondence` and
   `renderDefinitions_correspondence` are the split analogues of `Rows.render_correspondence`;
   `definitionFormula_spec` states that a definition row holds in a source model exactly when the name means the
   closure of its body; `step_row_local` states, for any model of the extended signature, that a checked step's
   clause holds when its parent clauses hold, every defined name means the closure of its body, and, for an
   input step, the prepared problem holds. `SplitDefinitionModel` proves that every source model extends to one
   of the definition rows and states `step_row_local` for printed rows. -/
import EqualityGroup
import SplitCertificateInput
import ModelSemantics
import EqualityLocal

namespace Fang.QuantifiedEqualityTstp.SplitRows
open Fang.TstpText Fang.Equality
open FangQuantifiedEqualityReplay (bind_success)

/-! Closed formulas do not depend on the valuation. -/

theorem holds_agree {D : Type} (model : Source.Interpretation D) (formula : NamedQuantifiedEquality.Formula) :
    ∀ {bound : List String} {left right : String → D}, (∀ key ∈ bound, left key = right key) →
      formula.Within bound → (formula.Holds model left ↔ formula.Holds model right) := by
  induction formula with
  | atom value =>
    intro bound left right same within
    cases value with
    | predicate key arguments =>
      simp only [NamedQuantifiedEquality.Formula.Within, NamedQuantifiedEquality.Atom.Within] at within
      have values : arguments.map (Source.Term.eval model left) = arguments.map (Source.Term.eval model right) :=
        List.map_congr_left fun term member =>
          TptpCandidate.FullFof.Model.term_eval_agree model same term (within term member)
      simp only [NamedQuantifiedEquality.Formula.Holds, NamedQuantifiedEquality.Atom.Holds, values]
    | equal first second =>
      simp only [NamedQuantifiedEquality.Formula.Within, NamedQuantifiedEquality.Atom.Within] at within
      simp only [NamedQuantifiedEquality.Formula.Holds, NamedQuantifiedEquality.Atom.Holds,
        TptpCandidate.FullFof.Model.term_eval_agree model same first within.1,
        TptpCandidate.FullFof.Model.term_eval_agree model same second within.2]
  | truth => intro _ _ _ _ _; exact Iff.rfl
  | falsity => intro _ _ _ _ _; exact Iff.rfl
  | neg body ih =>
    intro bound left right same within
    exact not_congr (ih same within)
  | conj first second ihFirst ihSecond =>
    intro bound left right same within
    simp only [NamedQuantifiedEquality.Formula.Within] at within
    simp only [NamedQuantifiedEquality.Formula.Holds]
    rw [ihFirst same within.1, ihSecond same within.2]
  | disj first second ihFirst ihSecond =>
    intro bound left right same within
    simp only [NamedQuantifiedEquality.Formula.Within] at within
    simp only [NamedQuantifiedEquality.Formula.Holds]
    rw [ihFirst same within.1, ihSecond same within.2]
  | implies first second ihFirst ihSecond =>
    intro bound left right same within
    simp only [NamedQuantifiedEquality.Formula.Within] at within
    simp only [NamedQuantifiedEquality.Formula.Holds]
    rw [ihFirst same within.1, ihSecond same within.2]
  | all key body ih =>
    intro bound left right same within
    simp only [NamedQuantifiedEquality.Formula.Within] at within
    exact forall_congr' fun value =>
      ih (TptpCandidate.FullFof.Model.update_agree same key value) within
  | ex key body ih =>
    intro bound left right same within
    simp only [NamedQuantifiedEquality.Formula.Within] at within
    exact exists_congr fun value =>
      ih (TptpCandidate.FullFof.Model.update_agree same key value) within

theorem closed_holds {D : Type} (model : Source.Interpretation D) {formula : NamedQuantifiedEquality.Formula}
    (closed : formula.Within []) (left right : String → D) :
    formula.Holds model left ↔ formula.Holds model right :=
  holds_agree model formula (by simp) closed

/-! The definition formula. -/

/-- `( name => closure ) & ( closure => name )` for the nullary predicate `name` and the closure of the body. -/
def definitionFormula (names : Body.Names) (definition : Split.Definition) :
    Except String NamedQuantifiedEquality.Formula := do
  let atom ← Group.namedLiteral names (Split.nameLiteral definition.name true)
  let body ← Group.clauseFormula names definition.body
  pure (.conj (.implies (Group.literalFormula atom) body) (.implies body (Group.literalFormula atom)))

theorem nameLiteral_holds {names : Body.Names} {key : Nat} {atom : EqualitySource.Literal}
    (same : Body.NamedLiteral names (Split.nameLiteral key true) atom) {D : Type}
    (model : Source.Interpretation D) (valuation : String → D) :
    (Group.literalFormula atom).Holds model valuation ↔ (tableModel names.view model).predicate key [] := by
  rw [Group.literalFormula_holds, same.holds model valuation]
  simp [Split.nameLiteral, Equality.Literal.Holds, Equality.Atom.Holds, Fang.Atom.Holds]

theorem nameLiteral_within {names : Body.Names} {key : Nat} {atom : EqualitySource.Literal}
    (run : Group.namedLiteral names (Split.nameLiteral key true) = .ok atom) :
    (Group.literalFormula atom).Within [] := by
  unfold Group.namedLiteral Split.nameLiteral at run
  simp only at run
  split at run
  · rename_i symbol arguments _ argumentsRun
    have empty : arguments = [] := by
      simp only [Group.namedTerms, Except.ok.injEq] at argumentsRun
      exact argumentsRun.symm
    subst empty
    cases run
    simp [Group.literalFormula, NamedQuantifiedEquality.Formula.Within, NamedQuantifiedEquality.Atom.Within]
  · cases run
  · cases run

/-- A printed definition formula is closed, has printable names, and holds in a source model exactly when the
    defined name is read as the universal closure of its body. -/
theorem definitionFormula_spec {names : Body.Names} {definition : Split.Definition}
    {formula : NamedQuantifiedEquality.Formula} (success : definitionFormula names definition = .ok formula) :
    FormulaText.FormulaNames formula ∧ formula.Within [] ∧
      ∀ {D : Type} [Nonempty D] (model : Source.Interpretation D),
        (∀ valuation, formula.Holds model valuation) ↔
          ((tableModel names.view model).predicate definition.name [] ↔
            Equality.clauseValid (tableModel names.view model) definition.body) := by
  unfold definitionFormula at success
  obtain ⟨atom, atomRun, success⟩ := bind_success success
  obtain ⟨body, bodyRun, success⟩ := bind_success success
  cases success
  obtain ⟨same, printable⟩ := Group.namedLiteral_spec atomRun
  obtain ⟨bodyNames, bodyClosed, bodyMeaning⟩ := Group.clauseFormula_spec bodyRun
  have atomNames := Group.literalFormula_names printable
  have atomClosed := nameLiteral_within atomRun
  refine ⟨⟨⟨atomNames, bodyNames⟩, ⟨bodyNames, atomNames⟩⟩, ⟨⟨atomClosed, bodyClosed⟩, ⟨bodyClosed, atomClosed⟩⟩, ?_⟩
  intro D _ model
  rw [← bodyMeaning model]
  simp only [NamedQuantifiedEquality.Formula.Holds, nameLiteral_holds same model]
  constructor
  · intro holds
    obtain ⟨value⟩ := (inferInstance : Nonempty D)
    exact ⟨fun named valuation => (holds valuation).1 named,
      fun valid => (holds (fun _ => value)).2 (valid _)⟩
  · intro meaning valuation
    exact ⟨fun named => meaning.mp named valuation,
      fun bodyHolds => meaning.mpr fun other => (closed_holds model bodyClosed valuation other).mp bodyHolds⟩

/-! Definition rows. -/

def definitionAnnotation (symbol : String) : String :=
  Rows.call "introduced" ["definition", Rows.bracket [Rows.call "new_symbols" ["definition", Rows.bracket [symbol]]]]

def definitionDatum (symbol : String) : Datum :=
  .function "introduced" [.atom "definition",
    .list [.function "new_symbols" [.atom "definition", .list [.atom symbol]]]]

def definitionRowText (quoted body annotation : String) : String :=
  "fof(" ++ quoted ++ ",definition,(" ++ body ++ ")," ++ annotation ++ ").\n"

def definitionRow (names : Body.Names) (label : String) (definition : Split.Definition) : Except String String := do
  let quoted ← TstpExport.quote label
  let formula ← definitionFormula names definition
  let body ← FormulaText.render formula
  let symbol ← TstpExport.quote (Frontend.tableName names.predicates definition.name)
  pure (definitionRowText quoted body (definitionAnnotation symbol))

theorem definition_annotation {key symbol : String} (quoted : TstpExport.quote key = .ok symbol) :
    DataText (definitionAnnotation symbol) (definitionDatum key) := by
  unfold definitionAnnotation definitionDatum Rows.call Rows.bracket
  exact .function (checked_lower "introduced" (by decide)) (by simp)
    (.cons (.atom (checked_lower "definition" (by decide)))
      (.cons (.list (.cons (.function (checked_lower "new_symbols" (by decide)) (by simp)
          (.cons (.atom (checked_lower "definition" (by decide)))
            (.cons (.list (.cons (quoted_data quoted) .nil)) .nil))) .nil)) .nil))

/-- Field grammar, framing and meaning of one printed definition row. -/
inductive DefinitionReads (names : Body.Names) : String → String → Split.Definition → Prop where
  | row {quoted label body annotation formula} {definition : Split.Definition}
      (labelText : QuotedAtom quoted.toList label.toList)
      (built : definitionFormula names definition = .ok formula)
      (parsed : FormulaText.ParsesFormula (Source.Grammar.spelling body) formula)
      (unique : ∀ other, FormulaText.ParsesFormula (Source.Grammar.spelling body) other → other = formula)
      (source : DataText annotation (definitionDatum (Frontend.tableName names.predicates definition.name))) :
      DefinitionReads names (definitionRowText quoted body annotation) label definition

theorem definitionRow_reads {names label definition text}
    (success : definitionRow names label definition = .ok text) : DefinitionReads names text label definition := by
  unfold definitionRow at success
  obtain ⟨quoted, quotedRun, success⟩ := bind_success success
  obtain ⟨formula, formulaRun, success⟩ := bind_success success
  obtain ⟨body, bodyRun, success⟩ := bind_success success
  obtain ⟨symbol, symbolRun, success⟩ := bind_success success
  cases success
  have printable := (definitionFormula_spec formulaRun).1
  exact .row (quote_grammar quotedRun) formulaRun (FormulaText.render_formula printable bodyRun)
    (fun other parsed => (FormulaText.render_unique printable bodyRun parsed).symm)
    (definition_annotation symbolRun)

def renderDefinitions (names : Body.Names) (labels : List String) (definitions : List Split.Definition) :
    Except String (List String) :=
  if labels.length = definitions.length then
    (labels.zip definitions).mapM (fun pair => definitionRow names pair.1 pair.2)
  else .error "export-error: definition label count differs"

theorem renderDefinitions_correspondence {names labels definitions texts}
    (success : renderDefinitions names labels definitions = .ok texts) :
    labels.length = definitions.length ∧
      Source.RelatedLists (fun pair text => DefinitionReads names text pair.1 pair.2) (labels.zip definitions) texts := by
  unfold renderDefinitions at success
  split at success
  · rename_i lengths
    exact ⟨lengths, Rows.mapM_related
      (relation := fun (pair : String × Split.Definition) (text : String) => DefinitionReads names text pair.1 pair.2)
      (action := fun (pair : String × Split.Definition) => definitionRow names pair.1 pair.2)
      (fun run => definitionRow_reads run) success⟩
  · cases success

/-! Step rows. -/

/-- The label of the definition of `key`, for definitions named from `base`. -/
def definitionLabel (base : Nat) (labels : List String) (key : Nat) : Option String :=
  if base ≤ key then labels[key - base]? else none

def definitionText (base : Nat) (labels : List String) (key : Nat) : Except String String :=
  match definitionLabel base labels key with
  | some label => TstpExport.quote label
  | none => .error "export-error: definition label is missing"

def componentRow (names : Body.Names) (base : Nat) (definitionLabels : List String) (rowName : String)
    (key : Nat) (clause : Equality.Clause) : Except String String := do
  let quoted ← TstpExport.quote rowName
  let body ← Body.clause names clause
  let parent ← definitionText base definitionLabels key
  pure (Rows.rowText quoted body
    (Rows.call "inference" ["fang_split_component", Rows.bracket ["status(thm)"], Rows.bracket [parent]]))

def splitRow (names : Body.Names) (base : Nat) (definitionLabels labels : List String) (rowName : String)
    (parent : Nat) (parts : List Split.Part) (clause : Equality.Clause) : Except String String := do
  let quoted ← TstpExport.quote rowName
  let body ← Body.clause names clause
  let parentText ← Rows.parentLabel labels parent
  let cited ← parts.mapM (fun part => definitionText base definitionLabels part.name)
  pure (Rows.rowText quoted body
    (Rows.call "inference" ["fang_split", Rows.bracket ["status(thm)"], Rows.bracket (parentText :: cited)]))

def renderStep (names : Body.Names) (group : String) (base : Nat) (definitionLabels labels : List String)
    (rowName : String) : Split.Step × Equality.Clause → Except String String
  | (.ordinary step, clause) => Rows.renderRow names group labels rowName (step, clause)
  | (.component key _ _, clause) => componentRow names base definitionLabels rowName key clause
  | (.split parent parts _, clause) => splitRow names base definitionLabels labels rowName parent parts clause

/-- What a printed step row states: the ordinary row's meaning, or the inference and the rows it cites. -/
inductive StepMeaning (names : Body.Names) (group : String) (base : Nat) (definitionLabels labels : List String) :
    Split.Step × Equality.Clause → Datum → Prop where
  | ordinary {step clause data} (meaning : Rows.RowMeaning names group labels (step, clause) data) :
      StepMeaning names group base definitionLabels labels (.ordinary step, clause) data
  | component {key positive claimed clause label} (cited : definitionLabel base definitionLabels key = some label) :
      StepMeaning names group base definitionLabels labels (.component key positive claimed, clause)
        (.function "inference" [.atom "fang_split_component", .list [statusThm], .list [.atom label]])
  | split {parent parts claimed clause parentLabel cited}
      (parentNamed : labels[parent]? = some parentLabel)
      (definitionsCited : parts.map (fun part => definitionLabel base definitionLabels part.name) = cited.map some) :
      StepMeaning names group base definitionLabels labels (.split parent parts claimed, clause)
        (.function "inference" [.atom "fang_split", .list [statusThm], .list ((parentLabel :: cited).map Datum.atom)])

def StepCorrespondence (names : Body.Names) (group : String) (base : Nat) (definitionLabels labels : List String)
    (rowName : String) (row : Split.Step × Equality.Clause) (text : String) : Prop :=
  ∃ named data, Body.NamedClause names row.2 named ∧ StepMeaning names group base definitionLabels labels row data ∧
    Rows.RowText text rowName named data

theorem definitionText_data {base labels key text} (success : definitionText base labels key = .ok text) :
    ∃ label, definitionLabel base labels key = some label ∧ DataText text (.atom label) := by
  unfold definitionText at success
  split at success
  · rename_i label found
    exact ⟨label, found, quoted_data success⟩
  · cases success

theorem definitionTexts_data {base labels} :
    ∀ {parts : List Split.Part} {texts : List String},
      parts.mapM (fun part => definitionText base labels part.name) = .ok texts →
      ∃ cited : List String, parts.map (fun part => definitionLabel base labels part.name) = cited.map some ∧
        DataTexts texts (cited.map Datum.atom)
  | [], texts, success => by
    simp [pure, Except.pure] at success
    subst texts
    exact ⟨[], rfl, .nil⟩
  | part :: rest, texts, success => by
    cases headRun : definitionText base labels part.name with
    | error reason => simp [List.mapM_cons, headRun, bind, Except.bind] at success
    | ok head =>
      cases tailRun : rest.mapM (fun part => definitionText base labels part.name) with
      | error reason => simp [List.mapM_cons, headRun, tailRun, bind, Except.bind] at success
      | ok tail =>
        simp [List.mapM_cons, headRun, tailRun, bind, Except.bind, pure, Except.pure] at success
        subst texts
        obtain ⟨label, found, grammar⟩ := definitionText_data headRun
        obtain ⟨cited, same, tailGrammar⟩ := definitionTexts_data tailRun
        exact ⟨label :: cited, by simp [found, same], .cons grammar tailGrammar⟩

theorem componentRow_correspondence {names group base definitionLabels labels rowName key positive claimed clause text}
    (success : componentRow names base definitionLabels rowName key clause = .ok text) :
    StepCorrespondence names group base definitionLabels labels rowName (.component key positive claimed, clause) text := by
  unfold componentRow at success
  obtain ⟨quoted, quotedRun, success⟩ := bind_success success
  obtain ⟨body, bodyRun, success⟩ := bind_success success
  obtain ⟨parent, parentRun, success⟩ := bind_success success
  cases success
  obtain ⟨named, sameClause, grammar⟩ := Body.clause_correspondence bodyRun
  obtain ⟨label, found, parentGrammar⟩ := definitionText_data parentRun
  exact ⟨named, _, sameClause, .component found, .row (quote_grammar quotedRun) grammar (by
    unfold Rows.call Rows.bracket
    exact .function (checked_lower "inference" (by decide)) (by simp)
      (.cons (.atom (checked_lower "fang_split_component" (by decide)))
        (.cons (.list (.cons status_text .nil)) (.cons (.list (.cons parentGrammar .nil)) .nil))))⟩

theorem splitRow_correspondence {names group base definitionLabels labels rowName parent parts claimed clause text}
    (success : splitRow names base definitionLabels labels rowName parent parts clause = .ok text) :
    StepCorrespondence names group base definitionLabels labels rowName (.split parent parts claimed, clause) text := by
  unfold splitRow at success
  obtain ⟨quoted, quotedRun, success⟩ := bind_success success
  obtain ⟨body, bodyRun, success⟩ := bind_success success
  obtain ⟨parentText, parentRun, success⟩ := bind_success success
  obtain ⟨cited, citedRun, success⟩ := bind_success success
  cases success
  obtain ⟨named, sameClause, grammar⟩ := Body.clause_correspondence bodyRun
  have parentFacts : ∃ parentLabel, labels[parent]? = some parentLabel ∧
      DataText parentText (.atom parentLabel) := by
    unfold Rows.parentLabel at parentRun
    split at parentRun
    · rename_i value found
      exact ⟨value, found, quoted_data parentRun⟩
    · cases parentRun
  obtain ⟨parentLabel, parentSame, headGrammar⟩ := parentFacts
  obtain ⟨labelsCited, citedSame, citedGrammar⟩ := definitionTexts_data citedRun
  exact ⟨named, _, sameClause, .split parentSame citedSame, .row (quote_grammar quotedRun) grammar (by
    unfold Rows.call Rows.bracket
    exact .function (checked_lower "inference" (by decide)) (by simp)
      (.cons (.atom (checked_lower "fang_split" (by decide)))
        (.cons (.list (.cons status_text .nil))
          (.cons (.list (.cons headGrammar citedGrammar)) .nil))))⟩

theorem renderStep_correspondence {names group base definitionLabels labels rowName row text}
    (success : renderStep names group base definitionLabels labels rowName row = .ok text) :
    StepCorrespondence names group base definitionLabels labels rowName row text := by
  obtain ⟨step, clause⟩ := row
  cases step with
  | ordinary step =>
    obtain ⟨named, data, same, meaning, grammar⟩ := Rows.renderRow_correspondence success
    exact ⟨named, data, same, .ordinary meaning, grammar⟩
  | component key positive claimed => exact componentRow_correspondence success
  | split parent parts claimed => exact splitRow_correspondence success

def renderSteps (names : Body.Names) (group : String) (base : Nat) (definitionLabels labels : List String)
    (rows : List (Split.Step × Equality.Clause)) : Except String (List String) :=
  if labels.length = rows.length then
    (labels.zip rows).mapM (fun pair => renderStep names group base definitionLabels labels pair.1 pair.2)
  else .error "export-error: row label count differs"

theorem renderSteps_correspondence {names group base definitionLabels labels rows texts}
    (success : renderSteps names group base definitionLabels labels rows = .ok texts) :
    labels.length = rows.length ∧
      Source.RelatedLists (fun pair text => StepCorrespondence names group base definitionLabels labels pair.1 pair.2 text)
        (labels.zip rows) texts := by
  unfold renderSteps at success
  split at success
  · rename_i lengths
    exact ⟨lengths, Rows.mapM_related
      (relation := fun (pair : String × (Split.Step × Equality.Clause)) (text : String) =>
        StepCorrespondence names group base definitionLabels labels pair.1 pair.2 text)
      (action := fun (pair : String × (Split.Step × Equality.Clause)) =>
        renderStep names group base definitionLabels labels pair.1 pair.2)
      (fun run => renderStep_correspondence run) success⟩
  · cases success

/-! Local soundness of the printed clause rows. -/

/-- A component clause holds in every model where its name means the universal closure of its body. -/
theorem component_valid_of_iff {D : Type} (model : Fang.Interpretation D) {key : Nat} {body output : Equality.Clause}
    {positive : Bool} (defined : model.predicate key [] ↔ Equality.clauseValid model body)
    (built : Split.componentClause body key positive = some output) : Equality.clauseValid model output := by
  intro valuation
  cases positive with
  | true =>
    simp only [Split.componentClause, ↓reduceIte, Option.some.injEq] at built
    subst built
    by_cases valid : Equality.clauseValid model body
    · obtain ⟨literal, member, holds⟩ := valid valuation
      exact ⟨literal, List.mem_append.mpr (Or.inl member), holds⟩
    · refine ⟨Split.nameLiteral key false, List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), ?_⟩
      simp only [Split.nameLiteral, Equality.Literal.Holds, Equality.Atom.Holds, Fang.Atom.Holds, List.map_nil,
        Bool.false_eq_true, ↓reduceIte]
      exact fun named => valid (defined.mp named)
  | false =>
    simp only [Split.componentClause, Bool.false_eq_true, ↓reduceIte] at built
    cases unit : Split.groundUnit body with
    | none => simp [unit] at built
    | some atom =>
      simp only [unit, Option.map_some, Option.some.injEq] at built
      subst built
      obtain ⟨shape, ground⟩ := Split.groundUnit_spec unit
      subst shape
      by_cases holds : atom.Holds model valuation
      · refine ⟨Split.nameLiteral key true, List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr rfl)), ?_⟩
        simp only [Split.nameLiteral, Equality.Literal.Holds, Equality.Atom.Holds, Fang.Atom.Holds, List.map_nil,
          ↓reduceIte]
        apply defined.mpr
        intro other
        refine ⟨⟨true, atom⟩, List.mem_singleton.mpr rfl, ?_⟩
        simp only [Equality.Literal.Holds, ↓reduceIte]
        exact (Split.ground_atom_holds model ground valuation other).mp holds
      · refine ⟨⟨false, atom⟩, List.mem_cons.mpr (Or.inl rfl), ?_⟩
        simpa [Equality.Literal.Holds] using holds

/-- A split clause holds in every model of its parent where each name means the closure of its body. -/
theorem split_valid_of_iff {D : Type} [Nonempty D] (model : Fang.Interpretation D) {lookup : Nat → Option Equality.Clause}
    {parent output : Equality.Clause} {parts : List Split.Part}
    (defined : ∀ part ∈ parts, ∀ body, lookup part.name = some body →
      (model.predicate part.name [] ↔ Equality.clauseValid model body))
    (parentValid : Equality.clauseValid model parent)
    (built : Split.splitClauseWith lookup parent parts = some output) : Equality.clauseValid model output := by
  unfold Split.splitClauseWith at built
  simp only at built
  split at built
  · rename_i conditions
    simp only [Option.some.injEq] at built
    subst built
    simp only [Bool.and_eq_true] at conditions
    obtain ⟨⟨⟨matched, separated⟩, _⟩, _⟩ := conditions
    let groups := parts.map (fun part => Split.pick parent part.positions) ++
      [Split.rest parent (parts.flatMap Split.Part.positions)]
    have covered : ∀ valuation : Nat → D, ∃ group ∈ groups, Equality.clauseHolds model valuation group := by
      intro valuation
      obtain ⟨literal, member, holds⟩ := parentValid valuation
      obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
      by_cases chosen : index ∈ parts.flatMap Split.Part.positions
      · obtain ⟨part, partMember, inside⟩ := List.mem_flatMap.mp chosen
        exact ⟨Split.pick parent part.positions,
          List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨part, partMember, rfl⟩)),
          literal, List.mem_filterMap.mpr ⟨index, inside, found⟩, holds⟩
      · exact ⟨Split.rest parent (parts.flatMap Split.Part.positions),
          List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), literal,
          Split.mem_restFrom 0 parent index found (by simpa using chosen), holds⟩
    obtain ⟨group, groupMember, groupValid⟩ := Split.some_part_valid model groups separated covered
    intro valuation
    rcases List.mem_append.mp groupMember with fromPart | isRest
    · obtain ⟨part, partMember, rfl⟩ := List.mem_map.mp fromPart
      have partMatched := (List.all_eq_true.mp matched) part partMember
      refine ⟨Split.nameLiteral part.name part.positive,
        List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨part, partMember, rfl⟩)), ?_⟩
      unfold Split.partMatchesWith at partMatched
      cases found : lookup part.name with
      | none => simp [found] at partMatched
      | some body =>
        simp only [found] at partMatched
        have meaning := defined part partMember body found
        simp only [Split.nameLiteral, Equality.Literal.Holds, Equality.Atom.Holds, Fang.Atom.Holds, List.map_nil]
        cases positiveCase : part.positive with
        | true =>
          simp only [positiveCase, ↓reduceIte, decide_eq_true_eq] at partMatched ⊢
          apply meaning.mpr
          have instantiated : Equality.clauseValid model (Split.renumbered (Split.pick parent part.positions)) :=
            Equality.clause_valid_subst model (Split.renumbering (Split.pick parent part.positions))
              (Split.pick parent part.positions) groupValid
          rwa [partMatched] at instantiated
        | false =>
          simp only [positiveCase, Bool.false_eq_true, ↓reduceIte] at partMatched ⊢
          intro named
          obtain ⟨atom, pickShape, bodyShape⟩ := Split.complementOf_spec partMatched
          subst bodyShape
          have bodyValid := meaning.mp named
          obtain ⟨value⟩ := (inferInstance : Nonempty D)
          have groupHolds := groupValid (fun _ => value)
          rw [pickShape] at groupHolds
          obtain ⟨literal, member, holds⟩ := groupHolds
          rw [List.mem_singleton] at member
          subst member
          obtain ⟨bodyLiteral, bodyMember, bodyHolds⟩ := bodyValid (fun _ => value)
          rw [List.mem_singleton] at bodyMember
          subst bodyMember
          simp [Equality.Literal.Holds] at holds bodyHolds
          exact holds bodyHolds
    · rw [List.mem_singleton] at isRest
      subst isRest
      obtain ⟨literal, member, holds⟩ := groupValid valuation
      exact ⟨literal, List.mem_append.mpr (Or.inr member), holds⟩
  · cases built

/-- The parents of a step: the parent rows of an ordinary step, and the parent row of a split step. -/
def stepParents : Split.Step → List Nat
  | .ordinary step => step.parents
  | .component _ _ _ => []
  | .split parent _ _ => [parent]

/-- The body `bodyOf` returns belongs to a definition of that name. -/
theorem bodyOf_named {definitions : List Split.Definition} {key : Nat} {body : Equality.Clause}
    (found : Split.bodyOf definitions key = some body) :
    ∃ definition ∈ definitions, definition.name = key ∧ definition.body = body := by
  unfold Split.bodyOf at found
  cases search : definitions.find? (fun definition => definition.name == key) with
  | none => simp [search] at found
  | some definition =>
    simp only [search, Option.map_some, Option.some.injEq] at found
    have named := List.find?_some search
    simp only [beq_iff_eq] at named
    exact ⟨definition, List.mem_of_find?_eq_some search, named, found⟩

/-- The clause of a checked step holds in any numeric interpretation of the extended signature in which its parent
    clauses hold, every name defined by the certificate means the closure of its body and, for an input step, the
    prepared problem holds. `SplitExtension.step_row_printed` states it for printed rows in a source model. -/
theorem step_row_local {D : Type} [Nonempty D] (model : Fang.Interpretation D) {problem : Equality.Problem}
    {definitions : List Split.Definition}
    {checked : List Equality.Clause} {step : Split.Step} {clause : Equality.Clause}
    (accepted : Split.checkStep problem definitions checked step = .ok clause)
    (parents : ∀ parent ∈ stepParents step, ∀ row, checked[parent]? = some row → Equality.clauseValid model row)
    (definitionsHold : ∀ definition ∈ definitions,
      (model.predicate definition.name [] ↔ Equality.clauseValid model definition.body))
    (group : ∀ index, step = .ordinary (.input index) → Equality.models model problem) :
    Equality.clauseValid model clause := by
  have lookup : ∀ key body, Split.bodyOf definitions key = some body →
      (model.predicate key [] ↔ Equality.clauseValid model body) := by
    intro key body found
    obtain ⟨definition, member, named, same⟩ := bodyOf_named found
    rw [← same, ← named]
    exact definitionsHold definition member
  cases step with
  | ordinary step =>
    simp only [Split.checkStep] at accepted
    cases ordered : Ordered.checkStep problem checked step with
    | error error => simp [ordered, Except.mapError] at accepted
    | ok output =>
      simp only [ordered, Except.mapError, Except.ok.injEq] at accepted
      subst accepted
      exact Local.step_local ordered model
        (fun parent member row found => parents parent (by simpa [stepParents] using member) row found)
        (fun index isInput row found => group index (by rw [isInput]) row (List.mem_of_getElem? found))
  | component key positive claimed =>
    simp only [Split.checkStep] at accepted
    cases found : Split.bodyOf definitions key with
    | none => simp [found] at accepted
    | some body =>
      simp only [found] at accepted
      exact component_valid_of_iff model (lookup key body found) (Split.claim_exact accepted)
  | split parent parts claimed =>
    simp only [Split.checkStep] at accepted
    cases found : checked[parent]? with
    | none => simp [found] at accepted
    | some row =>
      simp only [found] at accepted
      rw [← Split.splitClauseWith_bodyOf] at accepted
      exact split_valid_of_iff model (fun part _ body bodyFound => lookup part.name body bodyFound)
        (parents parent (by simp [stepParents]) row found) (Split.claim_exact accepted)

end Fang.QuantifiedEqualityTstp.SplitRows
