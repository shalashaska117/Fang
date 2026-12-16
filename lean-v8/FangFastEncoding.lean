/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Symbol identifiers through a hash index. The encoder looks up every symbol
   occurrence with `Arity.id`, a linear search of the table, so reading a problem
   costs time proportional to the occurrences times the distinct symbols. The
   functions below take the identifier functions as arguments; `encodeTerm_by`
   through `readBody_by` prove that passing `Arity.id` gives the original
   functions, and `lookup_eq_id` proves that the hash index built once per table
   returns `Arity.id` for every symbol, present or not. -/
import ExpandedSource

namespace FangFastEncoding
open Fang Fang.TptpCandidate Fang.TptpCandidate.FullFof Fang.TptpCandidate.FullFof.Integration

/-! ## The index -/

/-- Each symbol of `rest` not yet indexed gets its position, counted from `position`. -/
def indexOnto (index : Std.HashMap Arity.Symbol Nat) (position : Nat) :
    List Arity.Symbol → Std.HashMap Arity.Symbol Nat
  | [] => index
  | symbol :: rest => indexOnto (index.insertIfNew symbol position) (position + 1) rest

def indexOf (table : Arity.Table) : Std.HashMap Arity.Symbol Nat :=
  indexOnto ∅ 0 table

/-- The identifier of a symbol: its indexed position, or `absent` (the caller passes the
    table length, computed once). -/
def lookup (absent : Nat) (index : Std.HashMap Arity.Symbol Nat) (symbol : Arity.Symbol) : Nat :=
  index.getD symbol absent

theorem indexOnto_getD : ∀ (rest earlier : List Arity.Symbol) (index : Std.HashMap Arity.Symbol Nat),
    (∀ symbol, symbol ∈ index ↔ symbol ∈ earlier) →
    (∀ symbol, symbol ∈ earlier → index[symbol]? = some (earlier.idxOf symbol)) →
    ∀ symbol, (indexOnto index earlier.length rest).getD symbol (earlier ++ rest).length =
      (earlier ++ rest).idxOf symbol
  | [], earlier, index, members, positions, symbol => by
    simp only [indexOnto, List.append_nil]
    by_cases present : symbol ∈ earlier
    · rw [Std.HashMap.getD_eq_getD_getElem?, positions symbol present, Option.getD_some]
    · rw [Std.HashMap.getD_eq_fallback (fun inside => present ((members symbol).mp inside)),
        List.idxOf_eq_length present]
  | head :: tail, earlier, index, members, positions, symbol => by
    have shifted := indexOnto_getD tail (earlier ++ [head]) (index.insertIfNew head earlier.length)
      (by
        intro other
        rw [Std.HashMap.mem_insertIfNew, members other, List.mem_append, List.mem_singleton, beq_iff_eq]
        exact ⟨fun h => h.elim (fun e => Or.inr e.symm) Or.inl,
          fun h => h.elim Or.inr (fun e => Or.inl e.symm)⟩)
      (by
        intro other member
        rw [Std.HashMap.getElem?_insertIfNew, List.idxOf_append]
        by_cases old : other ∈ earlier
        · have blocked : ¬ ((head == other) = true ∧ ¬ head ∈ index) := by
            rintro ⟨same, absent⟩
            exact absent ((members head).mpr ((eq_of_beq same) ▸ old))
          simp only [blocked, ↓reduceIte, old]
          exact positions other old
        · have same : other = head := by simpa [old] using member
          subst same
          have absent : other ∉ index := fun inside => old ((members other).mp inside)
          simp [absent, old])
      symbol
    simpa [indexOnto, List.length_append] using shifted

theorem lookup_eq_id (table : Arity.Table) (symbol : Arity.Symbol) :
    lookup table.length (indexOf table) symbol = Arity.id table symbol := by
  have result := indexOnto_getD table [] ∅ (by simp) (by simp) symbol
  simpa [lookup, indexOf, Arity.id] using result

theorem lookup_fun_eq_id (table : Arity.Table) : lookup table.length (indexOf table) = Arity.id table := by
  funext symbol
  exact lookup_eq_id table symbol

/-! ## Encoding with identifier functions -/

def encodeTermBy (functionId : Arity.Symbol → Nat) (variables : Source.Variables) : Source.Term → Fang.Term
  | .var name => .var (variables.id name)
  | .app name arguments => .app (functionId (name, arguments.length))
      (arguments.map (encodeTermBy functionId variables))

theorem encodeTerm_by (functions : Arity.Table) (variables : Source.Variables) (term : Source.Term) :
    Arity.encodeTerm functions variables term = encodeTermBy (Arity.id functions) variables term := by
  cases term with
  | var name => simp only [Arity.encodeTerm, encodeTermBy]
  | app name arguments =>
    simp only [Arity.encodeTerm, encodeTermBy]
    congr 1
    apply List.map_congr_left
    intro child member
    exact encodeTerm_by functions variables child
termination_by sizeOf term

def encodeBy (functionId predicateId : Arity.Symbol → Nat) (equalitySlot : Nat) (variables : Source.Variables) :
    Formula → QuantifiedFOF.Formula
  | .atom name args => .atom ⟨predicateId (name, args.length), args.map (encodeTermBy functionId variables)⟩
  | .equal left right => .atom ⟨equalitySlot,
      [encodeTermBy functionId variables left, encodeTermBy functionId variables right]⟩
  | .truth => .truth
  | .falsity => .falsity
  | .neg body => .neg (encodeBy functionId predicateId equalitySlot variables body)
  | .pair operator left right => operator.lower (encodeBy functionId predicateId equalitySlot variables left)
      (encodeBy functionId predicateId equalitySlot variables right)
  | .all name body => .all (variables.id name) (encodeBy functionId predicateId equalitySlot variables body)
  | .ex name body => .ex (variables.id name) (encodeBy functionId predicateId equalitySlot variables body)

theorem encode_by (functions predicates : Arity.Table) (variables : Source.Variables) (formula : Formula) :
    formula.encode functions predicates variables =
      encodeBy (Arity.id functions) (Arity.id predicates) predicates.length variables formula := by
  induction formula with
  | atom name args =>
    simp only [Formula.encode, encodeBy]
    rw [List.map_congr_left (fun argument _ => encodeTerm_by functions variables argument)]
  | equal left right =>
    simp only [Formula.encode, encodeBy, encodeTerm_by]
  | truth | falsity => rfl
  | neg body ih => simp only [Formula.encode, encodeBy, ih]
  | pair operator left right leftIh rightIh => simp only [Formula.encode, encodeBy, leftIh, rightIh]
  | all name body ih => simp only [Formula.encode, encodeBy, ih]
  | ex name body ih => simp only [Formula.encode, encodeBy, ih]

def readRawBy (functionId predicateId : Arity.Symbol → Nat) (equalitySlot : Nat) (variables : Source.Variables)
    (source : Formula) : Option (BooleanCnf.Literal Fang.Literal) :=
  match BooleanCnf.classify source with
  | .boolean positive value => some (.boolean positive value)
  | .ordinary value =>
    (readLiteral (encodeBy functionId predicateId equalitySlot variables value)).map .ordinary

def readRawsBy (functionId predicateId : Arity.Symbol → Nat) (equalitySlot : Nat) (variables : Source.Variables) :
    List Formula → Option (List (BooleanCnf.Literal Fang.Literal))
  | [] => some []
  | source :: rest => do
    let first ← readRawBy functionId predicateId equalitySlot variables source
    let tail ← readRawsBy functionId predicateId equalitySlot variables rest
    pure (first :: tail)

def readClauseBy (functionId predicateId : Arity.Symbol → Nat) (equalitySlot : Nat) (variables : Source.Variables)
    (sources : List Formula) : Option (Option Fang.Clause) :=
  (readRawsBy functionId predicateId equalitySlot variables sources).map BooleanCnf.normalize

def readBodyBy (functionId predicateId : Arity.Symbol → Nat) (equalitySlot : Nat) (body : Body) :
    Option (List NumericDeclaration) :=
  match body with
  | .fof formula => some [.fof (encodeBy functionId predicateId equalitySlot formula.variables formula)]
  | .cnf literals => do
    let result ← readClauseBy functionId predicateId equalitySlot body.formula.variables literals
    pure (cnfBlock result)

theorem readRaw_by (functions predicates : Arity.Table) (variables : Source.Variables) (source : Formula) :
    readRaw functions predicates variables source =
      readRawBy (Arity.id functions) (Arity.id predicates) predicates.length variables source := by
  unfold readRaw readRawBy
  cases BooleanCnf.classify source with
  | boolean positive value => rfl
  | ordinary value => simp only [encode_by]

theorem readRaws_by (functions predicates : Arity.Table) (variables : Source.Variables) :
    ∀ sources, readRaws functions predicates variables sources =
      readRawsBy (Arity.id functions) (Arity.id predicates) predicates.length variables sources
  | [] => rfl
  | source :: rest => by
    simp only [readRaws, readRawsBy, readRaw_by, readRaws_by functions predicates variables rest]

theorem readClause_by (functions predicates : Arity.Table) (variables : Source.Variables) (sources : List Formula) :
    readClause functions predicates variables sources =
      readClauseBy (Arity.id functions) (Arity.id predicates) predicates.length variables sources := by
  simp only [readClause, readClauseBy, readRaws_by]

theorem readBody_by (functions predicates : Arity.Table) (body : Body) :
    readBody functions predicates body =
      readBodyBy (Arity.id functions) (Arity.id predicates) predicates.length body := by
  cases body <;> simp only [readBody, readBodyBy, readClause_by, encode_by]

end FangFastEncoding

#print axioms FangFastEncoding.lookup_fun_eq_id
#print axioms FangFastEncoding.readBody_by
