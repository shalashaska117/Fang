/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Valid clauses explaining equality paths and predicate congruence. -/
import OrderedTrace

namespace Fang.Equality.Epr

structure Link where
  reverse : Bool
  next : Term
  deriving Repr

def negativeEdge (start : Term) (link : Link) : Literal :=
  ⟨false, if link.reverse then .equal link.next start else .equal start link.next⟩

def premises : Term → List Link → Clause
  | _, [] => []
  | start, link :: rest => negativeEdge start link :: premises link.next rest

def endpoint : Term → List Link → Term
  | start, [] => start
  | _, link :: rest => endpoint link.next rest

theorem chain_sound {D : Type} (model : Interpretation D) (valuation : Nat → D)
    (start : Term) (links : List Link)
    (noneTrue : ¬ clauseHolds model valuation (premises start links)) :
    start.eval model valuation = (endpoint start links).eval model valuation := by
  induction links generalizing start with
  | nil => rfl
  | cons link rest ih =>
    have first : ¬ (negativeEdge start link).Holds model valuation := by
      intro holds
      exact noneTrue ⟨_, by simp [premises], holds⟩
    have tail : ¬ clauseHolds model valuation (premises link.next rest) := by
      intro holds
      exact noneTrue ((clause_cons_holds model valuation _ _).mpr (Or.inr holds))
    have equal : start.eval model valuation = link.next.eval model valuation := by
      cases link with
      | mk reverse next =>
        cases reverse with
        | false => simpa [negativeEdge, Literal.Holds, Atom.Holds] using first
        | true =>
          have backward : next.eval model valuation = start.eval model valuation := by
            simpa [negativeEdge, Literal.Holds, Atom.Holds] using first
          exact backward.symm
    exact equal.trans (ih link.next tail)

structure Chain where
  start : Term
  links : List Link
  deriving Repr

def Chain.finish (chain : Chain) : Term := endpoint chain.start chain.links

def allPremises : List Chain → Clause
  | [] => []
  | chain :: rest => premises chain.start chain.links ++ allPremises rest

theorem all_chains_sound {D : Type} (model : Interpretation D) (valuation : Nat → D)
    (chains : List Chain) (noneTrue : ¬ clauseHolds model valuation (allPremises chains)) :
    (chains.map Chain.start).map (Term.eval model valuation) =
      (chains.map Chain.finish).map (Term.eval model valuation) := by
  induction chains with
  | nil => rfl
  | cons chain rest ih =>
    have first : ¬ clauseHolds model valuation (premises chain.start chain.links) := by
      intro holds
      exact noneTrue ((clause_append_holds model valuation _ _).mpr (Or.inl holds))
    have tail : ¬ clauseHolds model valuation (allPremises rest) := by
      intro holds
      exact noneTrue ((clause_append_holds model valuation _ _).mpr (Or.inr holds))
    simp only [List.map_cons]
    rw [chain_sound model valuation chain.start chain.links first, ih tail]
    rfl

inductive Witness where
  | equality : Chain → Witness
  | predicate : Nat → List Chain → Witness
  deriving Repr

def Witness.clause : Witness → Clause
  | .equality chain => premises chain.start chain.links ++
      [⟨true, .equal chain.start chain.finish⟩]
  | .predicate symbol chains => allPremises chains ++
      [⟨false, .predicate ⟨symbol, chains.map Chain.start⟩⟩,
       ⟨true, .predicate ⟨symbol, chains.map Chain.finish⟩⟩]

theorem witness_valid {D : Type} (model : Interpretation D) (witness : Witness) :
    clauseValid model witness.clause := by
  classical
  intro valuation
  cases witness with
  | equality chain =>
    by_cases holds : clauseHolds model valuation (premises chain.start chain.links)
    · exact (clause_append_holds model valuation _ _).mpr (Or.inl holds)
    · apply (clause_append_holds model valuation _ _).mpr
      apply Or.inr
      refine ⟨⟨true, .equal chain.start chain.finish⟩, by simp, ?_⟩
      simpa [Literal.Holds, Atom.Holds, Chain.finish] using
        chain_sound model valuation chain.start chain.links holds
  | predicate symbol chains =>
    by_cases holds : clauseHolds model valuation (allPremises chains)
    · exact (clause_append_holds model valuation _ _).mpr (Or.inl holds)
    · apply (clause_append_holds model valuation _ _).mpr
      apply Or.inr
      have same := all_chains_sound model valuation chains holds
      by_cases source : model.predicate symbol ((chains.map Chain.start).map (Term.eval model valuation))
      · refine ⟨⟨true, .predicate ⟨symbol, chains.map Chain.finish⟩⟩, by simp, ?_⟩
        simpa [Literal.Holds, Atom.Holds, Fang.Atom.Holds, same] using source
      · refine ⟨⟨false, .predicate ⟨symbol, chains.map Chain.start⟩⟩, by simp, ?_⟩
        simpa [Literal.Holds, Atom.Holds, Fang.Atom.Holds] using source

def augment (problem : Problem) (witnesses : List Witness) : Problem :=
  problem ++ witnesses.map Witness.clause

theorem augment_models {D : Type} (model : Interpretation D) (problem : Problem)
    (witnesses : List Witness) (original : models model problem) :
    models model (augment problem witnesses) := by
  intro clause member
  rcases List.mem_append.mp member with old | added
  · exact original clause old
  · obtain ⟨witness, _, rfl⟩ := List.mem_map.mp added
    exact witness_valid model witness

theorem check_original_unsat (problem : Problem) (witnesses : List Witness)
    (certificate : Ordered.Certificate)
    (accepted : Ordered.check (augment problem witnesses) certificate = .ok ()) :
    ¬ Satisfiable problem := by
  rintro ⟨D, nonempty, model, original⟩
  exact Ordered.check_unsat _ certificate accepted
    ⟨D, nonempty, model, augment_models model problem witnesses original⟩

#print axioms chain_sound
#print axioms all_chains_sound
#print axioms witness_valid
#print axioms augment_models
#print axioms check_original_unsat

end Fang.Equality.Epr
