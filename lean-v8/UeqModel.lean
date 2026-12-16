/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The normal-form model of a terminating rule list whose critical pairs join: the irreducible ground terms, with
   each function symbol applied and then normalized. Joinable equations hold in it, and distinct irreducible
   normal forms are distinct elements. The model is noncomputable; only the checker runs. -/
import UeqKbo
import UeqCritical
import FofSyntax

namespace Fang.Ueq

open Relation

def Irreducible (R : List Rule) (t : Ground) : Prop := ∀ v, ¬ Step R t v

structure Convergent (R : List Rule) : Prop where
  wf : WellFounded (fun a b : Ground => Step R b a)
  joins : PairsJoin R

theorem exists_nf {R : List Rule} (c : Convergent R) (t : Ground) : ∃ u, Steps R t u ∧ Irreducible R u := by
  induction t using c.wf.induction with
  | _ t ih =>
    by_cases h : ∃ v, Step R t v
    · obtain ⟨v, step⟩ := h
      obtain ⟨u, steps, irr⟩ := ih v step
      exact ⟨u, .head step steps, irr⟩
    · exact ⟨t, .refl, fun v step => h ⟨v, step⟩⟩

noncomputable def nf {R : List Rule} (c : Convergent R) (t : Ground) : Ground := Classical.choose (exists_nf c t)

theorem nf_spec {R : List Rule} (c : Convergent R) (t : Ground) : Steps R t (nf c t) ∧ Irreducible R (nf c t) :=
  Classical.choose_spec (exists_nf c t)

theorem steps_from_irreducible {R : List Rule} {a b : Ground} (steps : Steps R a b) (irr : Irreducible R a) :
    a = b := by
  rcases steps.cases_head with rfl | ⟨c, step, _⟩
  · rfl
  · exact absurd step (irr c)

theorem nf_unique {R : List Rule} (c : Convergent R) {t u : Ground} (steps : Steps R t u) (irr : Irreducible R u) :
    nf c t = u := by
  obtain ⟨d, a, b⟩ := confluent c.joins c.wf (nf_spec c t).1 steps
  rw [steps_from_irreducible a (nf_spec c t).2, steps_from_irreducible b irr]

theorem nf_steps {R : List Rule} (c : Convergent R) {s t : Ground} (steps : Steps R s t) : nf c s = nf c t :=
  nf_unique c (steps.trans (nf_spec c t).1) (nf_spec c t).2

abbrev Domain (R : List Rule) : Type := {t : Ground // Irreducible R t}

theorem domain_nonempty {R : List Rule} (c : Convergent R) : Nonempty (Domain R) :=
  ⟨⟨nf c (.app "" []), (nf_spec c _).2⟩⟩

noncomputable def model {R : List Rule} (c : Convergent R) : Source.Interpretation (Domain R) where
  function f args := ⟨nf c (.app f (args.map Subtype.val)), (nf_spec c _).2⟩
  predicate _ _ := False

theorem Source.Term.induction {P : Source.Term → Prop} (var : ∀ x, P (.var x))
    (app : ∀ f args, (∀ a ∈ args, P a) → P (.app f args)) : ∀ t, P t
  | .var x => var x
  | .app f args => app f args fun a member =>
    have := List.sizeOf_lt_of_mem member
    Source.Term.induction var app a
termination_by t => sizeOf t
decreasing_by simp_wf; omega

def ofSource : Source.Term → Term String
  | .var x => .var x
  | .app f args => .app f (args.map ofSource)
termination_by t => sizeOf t

@[simp] theorem ofSource_var (x : String) : ofSource (.var x) = .var x := by simp [ofSource]
@[simp] theorem ofSource_app (f : String) (args : List Source.Term) :
    ofSource (.app f args) = .app f (args.map ofSource) := by simp [ofSource]

/-- The value of a term is the normal form of its instance. -/
theorem value_eq_nf {R : List Rule} (c : Convergent R) (v : String → Domain R) (t : Source.Term) :
    (t.eval (model c) v).val = nf c ((ofSource t).subst fun x => (v x).val) := by
  induction t using Source.Term.induction with
  | var x =>
    simp only [Source.Term.eval, ofSource_var, Term.subst_var]
    exact (nf_unique c .refl (v x).property).symm
  | app f args ih =>
    have unfold : ((Source.Term.app f args).eval (model c) v).val =
        nf c (.app f (args.map fun a => (a.eval (model c) v).val)) := by
      simp only [Source.Term.eval]
      show nf c (.app f ((args.map (Source.Term.eval (model c) v)).map Subtype.val)) = _
      rw [List.map_map]; rfl
    rw [unfold]
    simp only [ofSource_app, Term.subst_app, List.map_map]
    symm
    apply nf_steps c
    have := Steps.args (R := R) f [] (forall₂_map (l := args)
      (g := fun a => (ofSource a).subst fun x => (v x).val)
      (k := fun a => (a.eval (model c) v).val) fun a member => by
        rw [ih a member]; exact (nf_spec c _).1)
    simpa [Function.comp_def] using this

theorem equation_holds {R : List Rule} (c : Convergent R) {l r : Source.Term}
    (joined : Joinable R (ofSource l) (ofSource r)) (v : String → Domain R) :
    l.eval (model c) v = r.eval (model c) v := by
  apply Subtype.ext
  rw [value_eq_nf, value_eq_nf]
  obtain ⟨u, a, b⟩ := joined.subst fun x => (v x).val
  rw [nf_steps c a, nf_steps c b]

theorem Term.subst_closed {V W : Type} {t : Term V} (closed : t.vars = []) (σ τ : V → Term W) :
    t.subst σ = t.subst τ := by
  induction t using Term.induction with
  | var x => simp at closed
  | app f args ih =>
    simp only [Term.vars_app, List.flatMap_eq_nil_iff] at closed
    simp only [Term.subst_app, Term.app.injEq, true_and]
    exact List.map_congr_left fun a member => ih a member (closed a member)

/-- The value of a closed term at any valuation, from any ground instance's computed irreducible form. -/
theorem closed_value {R : List Rule} (c : Convergent R) {t : Source.Term} (closed : (ofSource t).vars = [])
    (θ : String → Ground) {u : Ground} (steps : Steps R ((ofSource t).subst θ) u) (irr : Irreducible R u)
    (v : String → Domain R) : (t.eval (model c) v).val = u := by
  rw [value_eq_nf, Term.subst_closed closed _ θ]
  exact nf_unique c steps irr

/-- The value of a term at the valuation that sends each variable to the normal form of its witness. -/
theorem witness_value {R : List Rule} (c : Convergent R) (t : Source.Term) (θ : String → Ground) {u : Ground}
    (steps : Steps R ((ofSource t).subst θ) u) (irr : Irreducible R u) :
    (t.eval (model c) (fun x => ⟨nf c (θ x), (nf_spec c _).2⟩)).val = u := by
  rw [value_eq_nf]
  apply nf_unique c _ irr
  have back : Steps R ((ofSource t).subst θ) ((ofSource t).subst fun x => nf c (θ x)) :=
    Steps.pointwise (fun x => (nf_spec c (θ x)).1) _
  obtain ⟨d, a, b⟩ := confluent c.joins c.wf back steps
  have same := steps_from_irreducible b irr
  subst same
  exact a

end Fang.Ueq
