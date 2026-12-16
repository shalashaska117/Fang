/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The signature check of a whole problem with the arity tables as arrays. The
   list check `clauseWellFormed` reads an arity with `List` indexing, which walks
   the table up to the symbol, so checking a problem costs time proportional to
   the occurrences times the symbols. `problemWellFormed` converts each table
   once; `problemWellFormed_eq` proves it equal to the list check. -/
import EqualityCertificateInput

namespace FangFastWellFormed
open Fang

mutual
  def termWellFormedIn (arities : Array Nat) : Term → Bool
    | .var _ => true
    | .app symbol args => arities[symbol]? == some args.length && termsWellFormedIn arities args

  def termsWellFormedIn (arities : Array Nat) : List Term → Bool
    | [] => true
    | first :: rest => termWellFormedIn arities first && termsWellFormedIn arities rest
end

mutual
  theorem termWellFormedIn_eq (arities : List Nat) :
      ∀ term, termWellFormedIn arities.toArray term = termWellFormed arities term
    | .var _ => by simp only [termWellFormedIn, termWellFormed]
    | .app symbol args => by
      simp only [termWellFormedIn, termWellFormed, List.getElem?_toArray, termsWellFormedIn_eq arities args]

  theorem termsWellFormedIn_eq (arities : List Nat) :
      ∀ terms, termsWellFormedIn arities.toArray terms = termsWellFormed arities terms
    | [] => by simp only [termsWellFormedIn, termsWellFormed]
    | first :: rest => by
      simp only [termsWellFormedIn, termsWellFormed, termWellFormedIn_eq arities first,
        termsWellFormedIn_eq arities rest]
end

def clauseWellFormedIn (functions predicates : Array Nat) (clause : Equality.Clause) : Bool :=
  clause.all fun literal => match literal.atom with
    | .predicate atom => predicates[atom.pred]? == some atom.args.length &&
        termsWellFormedIn functions atom.args
    | .equal left right => termWellFormedIn functions left && termWellFormedIn functions right

theorem clauseWellFormedIn_eq (functions predicates : List Nat) :
    clauseWellFormedIn functions.toArray predicates.toArray =
      EqualityCertificateInput.clauseWellFormed functions predicates := by
  funext clause
  unfold clauseWellFormedIn EqualityCertificateInput.clauseWellFormed
  congr 1
  funext literal
  cases literal.atom <;> simp only [List.getElem?_toArray, termWellFormedIn_eq, termsWellFormedIn_eq]

/-- Every clause of `problem` is well formed; each table is converted once. -/
def problemWellFormed (functions predicates : List Nat) (problem : Equality.Problem) : Bool :=
  let functionArray := functions.toArray
  let predicateArray := predicates.toArray
  problem.all (clauseWellFormedIn functionArray predicateArray)

theorem problemWellFormed_eq (functions predicates : List Nat) (problem : Equality.Problem) :
    problemWellFormed functions predicates problem =
      problem.all (EqualityCertificateInput.clauseWellFormed functions predicates) := by
  simp only [problemWellFormed, clauseWellFormedIn_eq]

end FangFastWellFormed

#print axioms FangFastWellFormed.problemWellFormed_eq
