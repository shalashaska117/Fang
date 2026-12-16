/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   A compact table layout for model certificates, with one domain as before. A folded table gives each argument position
   a bound K; an argument at or above its bound reads as element 0, and the cells below the bounds form an inner dense
   or sparse table in row-major order over the bounds. A model whose sorts have different sizes, extended to one domain
   by copying element 0 (the finder's per-sort sizes), therefore needs only the cells of its own sizes:
     function NAME ARITY folded K_1 ... K_ARITY dense V ...
     function NAME ARITY folded K_1 ... K_ARITY sparse DEFAULT COUNT (A_1 ... A_ARITY V) ...
     predicate NAME ARITY folded K_1 ... K_ARITY dense B ...
     predicate NAME ARITY folded K_1 ... K_ARITY sparse DEFAULT COUNT (A_1 ... A_ARITY) ...
   with 1 <= K_j <= N and A_j < K_j. A certificate without folded tables is read as by the parser of
   `ModelCertificate` (`readCertificateT_eq`). `Folded.expand_read` and `CModel.function_expand` state that a folded
   table means its expansion: the dense table of every cell, read through the lookup of `ModelSemantics`. -/
import ModelCertificate
import ModelFastEval

namespace Fang.TptpCandidate.FullFof.Model.Fast

open Fang.TptpCandidate.FullFof.Model

/-! Folded tables. -/

/-- Row-major index over per-position bounds, first argument most significant. -/
def mixedIndex (bounds arguments : List Nat) : Nat :=
  (bounds.zip arguments).foldl (fun index pair => index * pair.1 + pair.2) 0

/-- Arguments at or above their bound read as element 0. -/
def clamp (bounds arguments : List Nat) : List Nat :=
  List.zipWith (fun bound value => if value < bound then value else 0) bounds arguments

structure Folded where
  bounds : List Nat
  inner : Table

def Folded.read (folded : Folded) (arguments : List Nat) : Nat :=
  folded.inner.read (mixedIndex folded.bounds (clamp folded.bounds arguments))

/-! Models with folded tables. -/

/-- A model of `ModelSemantics` and the folded tables, which take precedence over its own. -/
structure CModel where
  base : FiniteModel
  functions : Std.HashMap (String × Nat) Folded
  predicates : Std.HashMap (String × Nat) Folded

/-- The folded table of a key; an empty map is not hashed into, which the check of a plain certificate relies on for
    speed. -/
def foldedAt (tables : Std.HashMap (String × Nat) Folded) (key : String × Nat) : Option Folded :=
  if tables.isEmpty then none else tables[key]?

theorem foldedAt_eq (tables : Std.HashMap (String × Nat) Folded) (key : String × Nat) :
    foldedAt tables key = tables[key]? := by
  unfold foldedAt
  cases empty : tables.isEmpty
  · rfl
  · simp only [↓reduceIte]
    exact (Std.HashMap.getElem?_of_isEmpty empty).symm

def CModel.function (model : CModel) (name : String) (arguments : List model.base.Element) : model.base.Element :=
  match foldedAt model.functions (name, arguments.length) with
  | some folded => model.base.element (folded.read (arguments.map Fin.val))
  | none => model.base.function name arguments

def CModel.predicate (model : CModel) (name : String) (arguments : List model.base.Element) : Bool :=
  match foldedAt model.predicates (name, arguments.length) with
  | some folded => folded.read (arguments.map Fin.val) != 0
  | none => model.base.predicate name arguments

abbrev CModel.lookup (model : CModel) : Lookup := ⟨model.base.size, model.function, model.predicate⟩

/-- A model of `ModelSemantics` without folded tables. -/
def embed (model : FiniteModel) : CModel := ⟨model, {}, {}⟩

theorem embed_lookup (model : FiniteModel) : (embed model).lookup = ofModel model := by
  have function : (embed model).function = model.function := by
    funext name arguments
    simp only [CModel.function, foldedAt_eq, embed, Std.HashMap.getElem?_empty]
  have predicate : (embed model).predicate = model.predicate := by
    funext name arguments
    simp only [CModel.predicate, foldedAt_eq, embed, Std.HashMap.getElem?_empty]
  show Lookup.mk model.size (embed model).function (embed model).predicate =
    Lookup.mk model.size model.function model.predicate
  rw [function, predicate]

/-- Distinct objects, as `separated` of `ModelSemantics`. -/
def separatedL (lookup : Lookup) (names : List String) : Bool :=
  names.all fun left => names.all fun right =>
    left == right || lookup.function left [] != lookup.function right []

theorem separatedL_ofModel (model : FiniteModel) (names : List String) :
    separatedL (ofModel model) names = separated model names := rfl

theorem separatedL_iff (lookup : Lookup) (names : List String) :
    separatedL lookup names = true ↔ ∀ left ∈ names, ∀ right ∈ names, left ≠ right →
      lookup.interpretation.function left [] ≠ lookup.interpretation.function right [] := by
  simp only [separatedL, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · intro accepted left leftMember right rightMember different
    rcases accepted left leftMember right rightMember with same | apart
    · exact absurd same different
    · exact apart
  · intro separate left leftMember right rightMember
    by_cases same : left = right
    · exact Or.inl same
    · exact Or.inr (separate left leftMember right rightMember same)

/-! A folded table means its expansion. -/

/-- The base-`base` digits of `index`, `count` of them, most significant first. -/
def digits (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | count + 1, index => digits base count (index / base) ++ [index % base]

theorem cellIndex_append (base : Nat) (front : List Nat) (last : Nat) :
    cellIndex base (front ++ [last]) = cellIndex base front * base + last := by
  simp [cellIndex, List.foldl_append]

theorem digits_cellIndex (base : Nat) :
    ∀ values : List Nat, (∀ value ∈ values, value < base) →
      digits base values.length (cellIndex base values) = values := by
  intro values
  rw [← List.reverse_reverse values]
  generalize values.reverse = reversed
  induction reversed with
  | nil => intro _; rfl
  | cons last front ih =>
    rw [List.reverse_cons]
    intro small
    have lastSmall : last < base := small last (by simp)
    have frontSmall : ∀ value ∈ front.reverse, value < base := fun value member => small value (by simp [member])
    have positive : 0 < base := Nat.lt_of_le_of_lt (Nat.zero_le _) lastSmall
    rw [List.length_append, List.length_singleton, cellIndex_append]
    simp only [digits]
    have quotient : (cellIndex base front.reverse * base + last) / base = cellIndex base front.reverse := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt lastSmall, Nat.zero_add]
    have remainder : (cellIndex base front.reverse * base + last) % base = last := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lastSmall]
    rw [quotient, remainder, ih frontSmall]

theorem cellIndex_lt (base : Nat) :
    ∀ values : List Nat, (∀ value ∈ values, value < base) → cellIndex base values < base ^ values.length := by
  intro values
  rw [← List.reverse_reverse values]
  generalize values.reverse = reversed
  induction reversed with
  | nil => intro _; simp [cellIndex]
  | cons last front ih =>
    rw [List.reverse_cons]
    intro small
    have lastSmall : last < base := small last (by simp)
    have bound := ih (fun value member => small value (by simp [member]))
    rw [List.length_append, List.length_singleton, cellIndex_append, Nat.pow_succ]
    have step : (cellIndex base front.reverse + 1) * base ≤ base ^ front.reverse.length * base :=
      Nat.mul_le_mul_right base (Nat.succ_le_of_lt bound)
    rw [Nat.add_mul, Nat.one_mul] at step
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left lastSmall _) step

/-- Every cell of a folded table over `base` elements and `arity` arguments, as a dense table. -/
def Folded.expand (folded : Folded) (base arity : Nat) : Table :=
  .dense (Array.ofFn fun index : Fin (base ^ arity) => folded.read (digits base arity index.val))

theorem Folded.expand_read (folded : Folded) (base : Nat) (values : List Nat)
    (small : ∀ value ∈ values, value < base) :
    (folded.expand base values.length).read (cellIndex base values) = folded.read values := by
  have bound := cellIndex_lt base values small
  simp only [Folded.expand, Table.read, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, bound, ↓reduceDIte,
    Option.getD_some]
  rw [digits_cellIndex base values small]

/-- `model` with the table of one function symbol replaced. -/
def _root_.Fang.TptpCandidate.FullFof.Model.FiniteModel.withFunction (model : FiniteModel) (key : String × Nat)
    (table : Table) : FiniteModel :=
  { model with functions := model.functions.insert key table }

/-- `model` with the table of one predicate symbol replaced. -/
def _root_.Fang.TptpCandidate.FullFof.Model.FiniteModel.withPredicate (model : FiniteModel) (key : String × Nat)
    (table : Table) : FiniteModel :=
  { model with predicates := model.predicates.insert key table }

/-- Reading a folded function symbol is reading the expansion of its table through the lookup of `ModelSemantics`. -/
theorem CModel.function_expand (model : CModel) (name : String) (arguments : List model.base.Element)
    (folded : Folded) (found : model.functions[(name, arguments.length)]? = some folded) :
    model.function name arguments =
      (model.base.withFunction (name, arguments.length)
        (folded.expand (model.base.size + 1) arguments.length)).function name arguments := by
  have small : ∀ value ∈ arguments.map Fin.val, value < model.base.size + 1 := by
    intro value member
    obtain ⟨element, _, rfl⟩ := List.mem_map.mp member
    exact element.isLt
  have read := Folded.expand_read folded (model.base.size + 1) (arguments.map Fin.val) small
  rw [List.length_map] at read
  simp only [CModel.function, foldedAt_eq, found, FiniteModel.function, FiniteModel.withFunction,
    Std.HashMap.getElem?_insert_self,
    read]
  rfl

/-- Reading a folded predicate symbol is reading the expansion of its table through the lookup of `ModelSemantics`. -/
theorem CModel.predicate_expand (model : CModel) (name : String) (arguments : List model.base.Element)
    (folded : Folded) (found : model.predicates[(name, arguments.length)]? = some folded) :
    model.predicate name arguments =
      (model.base.withPredicate (name, arguments.length)
        (folded.expand (model.base.size + 1) arguments.length)).predicate name arguments := by
  have small : ∀ value ∈ arguments.map Fin.val, value < model.base.size + 1 := by
    intro value member
    obtain ⟨element, _, rfl⟩ := List.mem_map.mp member
    exact element.isLt
  have read := Folded.expand_read folded (model.base.size + 1) (arguments.map Fin.val) small
  rw [List.length_map] at read
  simp only [CModel.predicate, foldedAt_eq, found, FiniteModel.predicate, FiniteModel.withPredicate,
    Std.HashMap.getElem?_insert_self, read]

/-! Arities. `boundedPower` recurses once per unit of the exponent, so a table line with an arity of 100000000
    overflows the stack before the cell bound can refuse it. `boundedPowerT` has the same value (`boundedPowerT_eq`)
    and recurses at most `Nat.log2 bound + 1` deep; the parser below is the one of `ModelCertificate` with
    `boundedPowerT` in its place, and `readCertificateT_eq` states that it reads every text alike. -/

theorem boundedPower_closed (base bound : Nat) (positive : 1 ≤ base) :
    ∀ exponent, boundedPower base bound exponent = if base ^ exponent ≤ bound then some (base ^ exponent) else none
  | 0 => by rw [boundedPower, Nat.pow_zero]
  | exponent + 1 => by
    rw [boundedPower, boundedPower_closed base bound positive exponent, Nat.pow_succ]
    by_cases small : base ^ exponent ≤ bound
    · simp [small]
    · have large : ¬ base ^ exponent * base ≤ bound := fun within =>
        small (Nat.le_trans (Nat.le_mul_of_pos_right _ positive) within)
      simp [small, large]

theorem boundedPower_zero (bound : Nat) :
    ∀ exponent, boundedPower 0 bound (exponent + 1) = if 1 ≤ bound then some 0 else none
  | 0 => by by_cases one : 1 ≤ bound <;> simp [boundedPower, one]
  | exponent + 1 => by
    rw [boundedPower, boundedPower_zero bound exponent]
    by_cases one : 1 ≤ bound <;> simp [one]

/-- `boundedPower` without the deep recursion: a base of 0 or 1 gives the power of exponent at most 1, and a larger
    base with an exponent above `Nat.log2 bound` exceeds the bound. -/
def boundedPowerT (base bound exponent : Nat) : Option Nat :=
  if base ≤ 1 then boundedPower base bound (min exponent 1)
  else if Nat.log2 bound < exponent then none
  else boundedPower base bound exponent

theorem boundedPowerT_eq (base bound exponent : Nat) :
    boundedPowerT base bound exponent = boundedPower base bound exponent := by
  unfold boundedPowerT
  by_cases small : base ≤ 1
  · simp only [small, ↓reduceIte]
    cases exponent with
    | zero => rfl
    | succ exponent =>
      rw [show min (exponent + 1) 1 = 0 + 1 by omega]
      rcases (by omega : base = 0 ∨ base = 1) with zero | one
      · subst zero
        rw [boundedPower_zero bound 0, boundedPower_zero bound exponent]
      · subst one
        rw [boundedPower_closed 1 bound (Nat.le_refl 1), boundedPower_closed 1 bound (Nat.le_refl 1), Nat.one_pow,
          Nat.one_pow]
  · simp only [small, ↓reduceIte]
    split
    · rename_i large
      rw [boundedPower_closed base bound (by omega)]
      have exceeds : bound < base ^ exponent :=
        Nat.lt_of_lt_of_le Nat.lt_log2_self
          (Nat.le_trans (Nat.pow_le_pow_right (by omega) large) (Nat.pow_le_pow_left (by omega) exponent))
      simp [Nat.not_le.mpr exceeds]
    · rfl

/-- `parseTable` with `boundedPowerT`. -/
def parseTableT (limits : Limits) (base line : Nat) (tokens : List String) : Except CertificateError TableLine :=
  match tokens with
  | kind :: nameToken :: arityToken :: layout :: rest =>
    let predicate? : Option Bool := if kind == "function" then some false
      else if kind == "predicate" then some true else none
    match predicate?, parseName nameToken, parseNumber arityToken with
    | none, _, _ => .error (.syntax line "function or predicate")
    | _, none, _ => .error (.syntax line "hexadecimal name")
    | _, _, none => .error (.syntax line "arity")
    | some predicate, some name, some arity =>
      let valueBound := if predicate then 2 else base
      match boundedPowerT base limits.maximumCells arity with
      | none => .error (.cells line)
      | some cells =>
        if layout == "dense" then
          if cells ≤ limits.maximumDenseCells then
            if rest.length == cells then
              match denseCells line valueBound rest #[] with
              | .ok values => .ok ⟨predicate, (name, arity), .dense values⟩
              | .error problem => .error problem
            else .error (.syntax line "one value per cell")
          else .error (.cells line)
        else if layout == "sparse" then
          match rest with
          | fallbackToken :: countToken :: groups =>
            match parseNumber fallbackToken, parseNumber countToken with
            | some fallback, some count =>
              if fallback < valueBound then
                if count ≤ cells then
                  match sparseCells line base arity (!predicate) fallback count groups {} with
                  | .ok exceptions => .ok ⟨predicate, (name, arity), .sparse fallback exceptions⟩
                  | .error problem => .error problem
                else .error (.syntax line "at most one exception per cell")
              else .error (.syntax line "default below the domain size")
            | _, _ => .error (.syntax line "default and count")
          | _ => .error (.syntax line "default and count")
        else .error (.syntax line "dense or sparse")
  | _ => .error (.syntax line "table")

theorem parseTableT_eq (limits : Limits) (base line : Nat) (tokens : List String) :
    parseTableT limits base line tokens = parseTable limits base line tokens := by
  unfold parseTableT parseTable
  simp only [boundedPowerT_eq]
  rfl

/-- `addTables` with `parseTableT`. -/
def addTablesT (limits : Limits) (base : Nat) : Nat → List String → Parsed → Except CertificateError Parsed
  | _, [], _ => .error (.syntax 0 "end")
  | line, [text], parsed =>
    if text == "end" then .ok parsed else .error (.syntax line "end")
  | line, text :: rest, parsed =>
    match parseTableT limits base line (words text) with
    | .error problem => .error problem
    | .ok entry =>
      if entry.predicate then
        if parsed.model.predicates.contains entry.key then .error (.duplicate line)
        else addTablesT limits base (line + 1) rest
          ⟨{ parsed.model with predicates := parsed.model.predicates.insert entry.key entry.table },
            parsed.tables ++ [(true, entry.key, line)]⟩
      else
        if parsed.model.functions.contains entry.key then .error (.duplicate line)
        else addTablesT limits base (line + 1) rest
          ⟨{ parsed.model with functions := parsed.model.functions.insert entry.key entry.table },
            parsed.tables ++ [(false, entry.key, line)]⟩

theorem addTablesT_eq (limits : Limits) (base : Nat) (texts : List String) :
    ∀ (line : Nat) (parsed : Parsed),
      addTablesT limits base line texts parsed = addTables limits base line texts parsed := by
  induction texts with
  | nil => intro line parsed; simp only [addTablesT, addTables]
  | cons text rest ih =>
    intro line parsed
    cases rest with
    | nil => simp only [addTablesT, addTables]
    | cons next more =>
      simp only [addTablesT, addTables, parseTableT_eq, ih]
      rfl

/-- `parseModel` with `addTablesT`. -/
def parseModelT (limits : Limits) (text : String) : Except CertificateError Parsed :=
  match text.splitOn "\n" with
  | header :: domainLine :: rest =>
    if header != "fang-model 1" then .error (.syntax 1 "fang-model 1")
    else match rest.getLast?, words domainLine with
      | some "", ["domain", sizeToken] =>
        match parseNumber sizeToken with
        | some size =>
          if size = 0 then .error (.syntax 2 "a domain of at least one element")
          else if size > limits.maximumDomain then .error (.domain size)
          else addTablesT limits size 3 rest.dropLast ⟨⟨size - 1, {}, {}⟩, []⟩
        | none => .error (.syntax 2 "domain size")
      | some "", _ => .error (.syntax 2 "domain N")
      | _, _ => .error (.syntax 0 "a final newline")
  | _ => .error (.syntax 1 "fang-model 1")

theorem parseModelT_eq (limits : Limits) (text : String) : parseModelT limits text = parseModel limits text := by
  unfold parseModelT parseModel
  simp only [addTablesT_eq]
  rfl

/-- `readCertificate` with `parseModelT`. -/
def readCertificateT (limits : Limits) (text : String) (statements : List Formula) :
    Except CertificateError FiniteModel := do
  let parsed ← parseModelT limits text
  coverage statements parsed
  pure parsed.model

theorem readCertificateT_eq (limits : Limits) (text : String) (statements : List Formula) :
    readCertificateT limits text statements = readCertificate limits text statements := by
  unfold readCertificateT readCertificate
  rw [parseModelT_eq]

/-! The compact parser. Its result is data, like the parser of `ModelCertificate`. -/

/-- No table line uses the folded layout. -/
def oldFormat (text : String) : Bool :=
  (text.splitOn "\n").all fun line => (words line)[3]? != some "folded"

/-- `count` bounds, each between 1 and `base`. -/
def takeBounds (line base : Nat) : Nat → List String → Except CertificateError (List Nat × List String)
  | 0, rest => .ok ([], rest)
  | count + 1, token :: rest =>
    match parseNumber token with
    | some value =>
      if 1 ≤ value ∧ value ≤ base then
        match takeBounds line base count rest with
        | .ok (more, final) => .ok (value :: more, final)
        | .error problem => .error problem
      else .error (.syntax line "bound between 1 and the domain size")
    | none => .error (.syntax line "number")
  | _ + 1, [] => .error (.syntax line "bound")

/-- One argument below each bound. -/
def takeMixed (line : Nat) : List Nat → List String → Except CertificateError (List Nat × List String)
  | [], rest => .ok ([], rest)
  | bound :: bounds, token :: rest =>
    match parseNumber token with
    | some value =>
      if value < bound then
        match takeMixed line bounds rest with
        | .ok (more, final) => .ok (value :: more, final)
        | .error problem => .error problem
      else .error (.syntax line "argument below its bound")
    | none => .error (.syntax line "number")
  | _ :: _, [] => .error (.syntax line "argument")

/-- `count` exceptions of an inner sparse table. -/
def sparseMixed (line base : Nat) (bounds : List Nat) (function : Bool) (fallback : Nat) :
    Nat → List String → Std.HashMap Nat Nat → Except CertificateError (Std.HashMap Nat Nat)
  | 0, [], cells => .ok cells
  | 0, _ :: _, _ => .error (.syntax line "end of line")
  | count + 1, tokens, cells =>
    match takeMixed line bounds tokens with
    | .error problem => .error problem
    | .ok (arguments, rest) =>
      let index := mixedIndex bounds arguments
      if cells.contains index then .error (.duplicate line)
      else if function then
        match rest with
        | token :: rest =>
          match parseNumber token with
          | some value =>
            if value < base then sparseMixed line base bounds function fallback count rest (cells.insert index value)
            else .error (.syntax line "value below the domain size")
          | none => .error (.syntax line "number")
        | [] => .error (.syntax line "value")
      else sparseMixed line base bounds function fallback count rest (cells.insert index (1 - fallback))

inductive Entry where
  | plain : Table → Entry
  | folded : Folded → Entry

structure CTableLine where
  predicate : Bool
  key : String × Nat
  entry : Entry

def parseFolded (limits : Limits) (base line : Nat) (predicate : Bool) (arity : Nat) (tokens : List String) :
    Except CertificateError Folded :=
  let valueBound := if predicate then 2 else base
  match boundedPowerT base limits.maximumCells arity with
  | none => .error (.cells line)
  | some _ =>
    match takeBounds line base arity tokens with
    | .error problem => .error problem
    | .ok (bounds, layout :: rest) =>
      let cells := bounds.foldl (· * ·) 1
      if layout == "dense" then
        if cells ≤ limits.maximumDenseCells then
          if rest.length == cells then
            match denseCells line valueBound rest #[] with
            | .ok values => .ok ⟨bounds, .dense values⟩
            | .error problem => .error problem
          else .error (.syntax line "one value per cell")
        else .error (.cells line)
      else if layout == "sparse" then
        match rest with
        | fallbackToken :: countToken :: groups =>
          match parseNumber fallbackToken, parseNumber countToken with
          | some fallback, some count =>
            if fallback < valueBound then
              if count ≤ cells then
                match sparseMixed line base bounds (!predicate) fallback count groups {} with
                | .ok exceptions => .ok ⟨bounds, .sparse fallback exceptions⟩
                | .error problem => .error problem
              else .error (.syntax line "at most one exception per cell")
            else .error (.syntax line "default below the domain size")
          | _, _ => .error (.syntax line "default and count")
        | _ => .error (.syntax line "default and count")
      else .error (.syntax line "dense or sparse")
    | .ok (_, []) => .error (.syntax line "dense or sparse")

def parseTableC (limits : Limits) (base line : Nat) (tokens : List String) : Except CertificateError CTableLine :=
  match tokens with
  | kind :: nameToken :: arityToken :: "folded" :: rest =>
    let predicate? : Option Bool := if kind == "function" then some false
      else if kind == "predicate" then some true else none
    match predicate?, parseName nameToken, parseNumber arityToken with
    | none, _, _ => .error (.syntax line "function or predicate")
    | _, none, _ => .error (.syntax line "hexadecimal name")
    | _, _, none => .error (.syntax line "arity")
    | some predicate, some name, some arity =>
      match parseFolded limits base line predicate arity rest with
      | .ok folded => .ok ⟨predicate, (name, arity), .folded folded⟩
      | .error problem => .error problem
  | _ =>
    match parseTableT limits base line tokens with
    | .ok entry => .ok ⟨entry.predicate, entry.key, .plain entry.table⟩
    | .error problem => .error problem

structure CParsed where
  model : CModel
  tables : List (Bool × (String × Nat) × Nat)

def CModel.hasFunction (model : CModel) (key : String × Nat) : Bool :=
  model.base.functions.contains key || model.functions.contains key

def CModel.hasPredicate (model : CModel) (key : String × Nat) : Bool :=
  model.base.predicates.contains key || model.predicates.contains key

def CModel.add (model : CModel) (line : CTableLine) : CModel :=
  match line.predicate, line.entry with
  | false, .plain table => { model with base := model.base.withFunction line.key table }
  | true, .plain table => { model with base := model.base.withPredicate line.key table }
  | false, .folded folded => { model with functions := model.functions.insert line.key folded }
  | true, .folded folded => { model with predicates := model.predicates.insert line.key folded }

def addTablesC (limits : Limits) (base : Nat) : Nat → List String → CParsed → Except CertificateError CParsed
  | _, [], _ => .error (.syntax 0 "end")
  | line, [text], parsed =>
    if text == "end" then .ok parsed else .error (.syntax line "end")
  | line, text :: rest, parsed =>
    match parseTableC limits base line (words text) with
    | .error problem => .error problem
    | .ok entry =>
      let present := if entry.predicate then parsed.model.hasPredicate entry.key else parsed.model.hasFunction entry.key
      if present then .error (.duplicate line)
      else addTablesC limits base (line + 1) rest
        ⟨parsed.model.add entry, parsed.tables ++ [(entry.predicate, entry.key, line)]⟩

def parseModelC (limits : Limits) (text : String) : Except CertificateError CParsed :=
  match text.splitOn "\n" with
  | header :: domainLine :: rest =>
    if header != "fang-model 1" then .error (.syntax 1 "fang-model 1")
    else match rest.getLast?, words domainLine with
      | some "", ["domain", sizeToken] =>
        match parseNumber sizeToken with
        | some size =>
          if size = 0 then .error (.syntax 2 "a domain of at least one element")
          else if size > limits.maximumDomain then .error (.domain size)
          else addTablesC limits size 3 rest.dropLast ⟨⟨⟨size - 1, {}, {}⟩, {}, {}⟩, []⟩
        | none => .error (.syntax 2 "domain size")
      | some "", _ => .error (.syntax 2 "domain N")
      | _, _ => .error (.syntax 0 "a final newline")
  | _ => .error (.syntax 1 "fang-model 1")

/-- One table for every symbol of `statements`, and no other. -/
def coverageC (statements : List Formula) (parsed : CParsed) : Except CertificateError Unit := do
  let functions := statements.flatMap Formula.functions
  let predicates := statements.flatMap Formula.predicates
  match functions.find? (fun symbol => !parsed.model.hasFunction symbol) with
  | some symbol => .error (.missing false symbol.1 symbol.2)
  | none => pure ()
  match predicates.find? (fun symbol => !parsed.model.hasPredicate symbol) with
  | some symbol => .error (.missing true symbol.1 symbol.2)
  | none => pure ()
  let functionSet : Std.HashSet (String × Nat) := Std.HashSet.ofList functions
  let predicateSet : Std.HashSet (String × Nat) := Std.HashSet.ofList predicates
  match parsed.tables.find? (fun (predicate, key, _) =>
      if predicate then !predicateSet.contains key else !functionSet.contains key) with
  | some (_, _, line) => .error (.unused line)
  | none => pure ()

/-- A certificate without folded tables is read exactly as by `readCertificate`. -/
def readCertificateC (limits : Limits) (text : String) (statements : List Formula) :
    Except CertificateError CModel :=
  if oldFormat text then
    match readCertificateT limits text statements with
    | .ok model => .ok (embed model)
    | .error problem => .error problem
  else do
    let parsed ← parseModelC limits text
    coverageC statements parsed
    pure parsed.model

theorem readCertificateC_old {limits : Limits} {text : String} {statements : List Formula}
    (old : oldFormat text = true) :
    readCertificateC limits text statements = (readCertificate limits text statements).map embed := by
  simp only [readCertificateC, old, ↓reduceIte, readCertificateT_eq]
  cases readCertificate limits text statements <;> rfl

end Fang.TptpCandidate.FullFof.Model.Fast
