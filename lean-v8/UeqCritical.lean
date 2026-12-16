/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The critical-pair lemma for ground terms and Newman's lemma. Rules are renamed apart by n ↦ 2n and n ↦ 2n+1;
   every overlap of one left side into a non-variable position of another is an instance of a most general one. -/
import UeqRewrite
import UeqUnify

namespace Fang.Ueq

open Relation

def ren₁ : Nat → Term Nat := fun n => .var (2 * n)
def ren₂ : Nat → Term Nat := fun n => .var (2 * n + 1)

def MostGeneral (μ : Nat → Term Nat) (a b : Term Nat) : Prop :=
  a.subst μ = b.subst μ ∧ ∀ {W : Type} (θ : Nat → Term W), a.subst θ = b.subst θ → ∀ y, θ y = (μ y).subst θ

/-- The critical pair of `ρ₂` into the decomposition `p` of `ρ₁`'s renamed left side, under `μ`. -/
def criticalPair (ρ₁ ρ₂ : Rule) (p : Ctx Nat × Term Nat) (μ : Nat → Term Nat) : Term Nat × Term Nat :=
  ((p.1.plug (ρ₂.rhs.subst ren₂)).subst μ, (ρ₁.rhs.subst ren₁).subst μ)

/-- What the checker establishes: every overlap either has no unifier or has a most general one whose critical
    pair joins. -/
def PairsJoin (R : List Rule) : Prop :=
  ∀ ρ₁ ∈ R, ∀ ρ₂ ∈ R, ∀ p ∈ decomps (ρ₁.lhs.subst ren₁),
    (∀ {W : Type} (θ : Nat → Term W), p.2.subst θ ≠ (ρ₂.lhs.subst ren₂).subst θ) ∨
    ∃ μ, MostGeneral μ p.2 (ρ₂.lhs.subst ren₂) ∧
      Joinable R (criticalPair ρ₁ ρ₂ p μ).1 (criticalPair ρ₁ ρ₂ p μ).2

theorem Ctx.subst_subst {U V W : Type} (σ : U → Term V) (τ : V → Term W) (c : Ctx U) :
    (c.subst σ).subst τ = c.subst (fun x => (σ x).subst τ) := by
  induction c with
  | hole => rfl
  | app f pre c post ih => simp [Ctx.subst, ih, List.map_map, Function.comp_def, Term.subst_subst]

theorem split_at {α β : Type} (g : α → β) (args : List α) (i : Nat) (h : i < args.length) (t : β) :
    args = args.take i ++ args[i] :: args.drop (i + 1) ∧
      (args.map g).set i t = (args.take i).map g ++ t :: (args.drop (i + 1)).map g := by
  constructor
  · conv => lhs; rw [← List.take_append_drop i args]
    rw [List.drop_eq_getElem_cons h]
  · rw [List.set_eq_take_append_cons_drop]
    simp [h, List.map_take, List.map_drop]

/-- A step inside an instance either rewrites at a non-variable position of the pattern or inside the image of one
    of its variables. -/
theorem step_instance {R : List Rule} {W : Type} (σ : Nat → Term W) :
    ∀ (u : Term Nat) {s : Term W}, Step R (u.subst σ) s →
      (∃ (c : Ctx Nat) (u' : Term Nat) (ρ : Rule) (σ₂ : Nat → Term W), u = c.plug u' ∧ u'.isApp = true ∧ ρ ∈ R ∧
        u'.subst σ = ρ.lhs.subst σ₂ ∧ s = (c.subst σ).plug (ρ.rhs.subst σ₂)) ∨
      (∃ (c : Ctx Nat) (x : Nat) (w : Term W), u = c.plug (.var x) ∧ Step R (σ x) w ∧ s = (c.subst σ).plug w) := by
  intro u
  induction u using Term.induction with
  | var x =>
    intro s step
    exact Or.inr ⟨.hole, x, s, rfl, by simpa using step, rfl⟩
  | app f args ih =>
    intro s step
    generalize e : (Term.app f args).subst σ = T at step
    cases step with
    | root member σ₂ =>
      exact Or.inl ⟨.hole, .app f args, _, σ₂, rfl, rfl, member, e, rfl⟩
    | arg g targs i hi inner =>
      simp only [Term.subst_app, Term.app.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have hi' : i < args.length := by simpa using hi
      have at_i : (args.map (Term.subst σ))[i] = args[i].subst σ := by simp
      rw [at_i] at inner
      have whole := (split_at (Term.subst σ) args i hi' (default : Term W)).1
      rcases ih args[i] (List.getElem_mem hi') inner with
          ⟨c, u', ρ, σ₂, split, isApp, member, same, rfl⟩ | ⟨c, x, w, split, inner', rfl⟩
      · refine Or.inl ⟨.app f (args.take i) c (args.drop (i + 1)), u', ρ, σ₂, ?_, isApp, member, same, ?_⟩
        · simp only [Ctx.plug]; rw [← split]; exact congrArg _ whole
        · simp only [Ctx.subst, Ctx.plug]; rw [(split_at (Term.subst σ) args i hi' _).2]
      · refine Or.inr ⟨.app f (args.take i) c (args.drop (i + 1)), x, w, ?_, inner', ?_⟩
        · simp only [Ctx.plug]; rw [← split]; exact congrArg _ whole
        · simp only [Ctx.subst, Ctx.plug]; rw [(split_at (Term.subst σ) args i hi' _).2]

theorem Step.inv_app {R : List Rule} {W : Type} {f : String} {args : List (Term W)} {t : Term W}
    (step : Step R (.app f args) t) :
    (∃ (ρ : Rule) (σ : Nat → Term W), ρ ∈ R ∧ Term.app f args = ρ.lhs.subst σ ∧ t = ρ.rhs.subst σ) ∨
    (∃ (j : Nat) (hj : j < args.length) (t' : Term W), Step R args[j] t' ∧ t = .app f (args.set j t')) := by
  generalize e : Term.app f args = T at step
  cases step with
  | root member σ => exact Or.inl ⟨_, σ, member, rfl, rfl⟩
  | arg g targs j hj inner =>
    simp only [Term.app.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Or.inr ⟨j, hj, _, inner, rfl⟩

theorem ren_split {W : Type} (σ₁ σ₂ : Nat → Term W) :
    let θ : Nat → Term W := fun n => if n % 2 = 0 then σ₁ (n / 2) else σ₂ (n / 2)
    (∀ t : Term Nat, (t.subst ren₁).subst θ = t.subst σ₁) ∧ (∀ t : Term Nat, (t.subst ren₂).subst θ = t.subst σ₂) ∧
      (∀ c : Ctx Nat, (c.subst ren₁).subst θ = c.subst σ₁) := by
  intro θ
  have one : ∀ n, (ren₁ n).subst θ = σ₁ n := fun n => by
    simp only [ren₁, Term.subst_var, θ]
    rw [ite_eq_left (by omega)]; congr 1; omega
  have two : ∀ n, (ren₂ n).subst θ = σ₂ n := fun n => by
    simp only [ren₂, Term.subst_var, θ]
    rw [ite_eq_right (by omega)]; congr 1; omega
  refine ⟨fun t => ?_, fun t => ?_, fun c => ?_⟩
  · rw [Term.subst_subst]; exact Term.subst_congr one t
  · rw [Term.subst_subst]; exact Term.subst_congr two t
  · rw [Ctx.subst_subst]; rw [show (fun x => (ren₁ x).subst θ) = σ₁ from funext one]

/-- A root step against any other step from the same ground term. -/
theorem root_overlap {R : List Rule} (joins : PairsJoin R) {ρ₁ : Rule} (member₁ : ρ₁ ∈ R) (σ₁ : Nat → Ground)
    {t₂ : Ground} (step : Step R (ρ₁.lhs.subst σ₁) t₂) : Joinable R (ρ₁.rhs.subst σ₁) t₂ := by
  rcases step_instance σ₁ ρ₁.lhs step with
      ⟨c, u', ρ₂, σ₂, split, isApp, member₂, same, rfl⟩ | ⟨c, x, w, split, inner, rfl⟩
  · obtain ⟨on₁, on₂, onCtx⟩ := ren_split σ₁ σ₂
    set θ : Nat → Ground := fun n => if n % 2 = 0 then σ₁ (n / 2) else σ₂ (n / 2)
    have mem : (c.subst ren₁, u'.subst ren₁) ∈ decomps (ρ₁.lhs.subst ren₁) := by
      rw [split, Ctx.plug_subst]
      apply decomps_complete
      cases u' with
      | var => simp [Term.isApp] at isApp
      | app => simp [Term.isApp]
    have overlap : (u'.subst ren₁).subst θ = (ρ₂.lhs.subst ren₂).subst θ := by
      rw [on₁, on₂, same]
    rcases joins ρ₁ member₁ ρ₂ member₂ _ mem with none | ⟨μ, ⟨_, general⟩, joined⟩
    · exact absurd overlap (none θ)
    · have back : ∀ t : Term Nat, (t.subst μ).subst θ = t.subst θ := fun t => by
        rw [Term.subst_subst]; exact Term.subst_congr (fun y => (general θ overlap y).symm) t
      have backCtx : ∀ c : Ctx Nat, (c.subst μ).subst θ = c.subst θ := fun c => by
        rw [Ctx.subst_subst, show (fun y => (μ y).subst θ) = θ from funext fun y => (general θ overlap y).symm]
      have := joined.subst θ
      simp only [criticalPair, Ctx.plug_subst, back, backCtx, onCtx, on₂, on₁] at this
      exact this.symm
  · let σ₁' : Nat → Ground := fun y => if y = x then w else σ₁ y
    have each : ∀ y, Steps R (σ₁ y) (σ₁' y) := fun y => by
      by_cases e : y = x
      · subst e; simpa [σ₁'] using ReflTransGen.single inner
      · simp [σ₁', e]; exact .refl
    refine ⟨ρ₁.rhs.subst σ₁', Steps.pointwise each _, ?_⟩
    have toLhs : (c.subst σ₁').plug w = ρ₁.lhs.subst σ₁' := by
      rw [split, Ctx.plug_subst]; simp [σ₁']
    refine (Steps.ctx_pointwise each w c).tail ?_
    rw [toLhs]
    exact .root member₁ σ₁'

theorem local_confluence {R : List Rule} (joins : PairsJoin R) {t t₁ t₂ : Ground}
    (h₁ : Step R t t₁) (h₂ : Step R t t₂) : Joinable R t₁ t₂ := by
  induction h₁ generalizing t₂ with
  | root member σ => exact root_overlap joins member σ h₂
  | arg f args i hi inner ih =>
    rename_i t₁'
    rcases Step.inv_app h₂ with ⟨ρ, σ, member, e, rfl⟩ | ⟨j, hj, t', step', rfl⟩
    · have := root_overlap joins member σ (e ▸ Step.arg f args i hi inner)
      exact this.symm
    · by_cases same : i = j
      · subst same
        obtain ⟨u, a, b⟩ := ih step'
        refine ⟨.app f (args.set i u), ?_, ?_⟩
        · have := a.arg f (args.set i t₁') i (by simpa using hi) (by simp)
          simpa using this
        · have := b.arg f (args.set i t') i (by simpa using hi) (by simp)
          simpa using this
      · refine ⟨.app f ((args.set i t₁').set j t'), .single ?_, .single ?_⟩
        · have := Step.arg (R := R) f (args.set i t₁') j (by simpa using hj) (t := t')
            (by rw [List.getElem_set_ne same]; exact step')
          exact this
        · have := Step.arg (R := R) f (args.set j t') i (by simpa using hi) (t := t₁')
            (by rw [List.getElem_set_ne (Ne.symm same)]; exact inner)
          rwa [List.set_comm _ _ (Ne.symm same)] at this

theorem newman {α : Type} {r : α → α → Prop} (wf : WellFounded (fun a b => r b a))
    (local' : ∀ a b c, r a b → r a c → ∃ d, ReflTransGen r b d ∧ ReflTransGen r c d) :
    ∀ a b c, ReflTransGen r a b → ReflTransGen r a c → ∃ d, ReflTransGen r b d ∧ ReflTransGen r c d := by
  intro a
  induction a using wf.induction with
  | _ a ih =>
    intro b c hb hc
    rcases hb.cases_head with rfl | ⟨b₁, ab₁, b₁b⟩
    · exact ⟨c, hc, .refl⟩
    rcases hc.cases_head with rfl | ⟨c₁, ac₁, c₁c⟩
    · exact ⟨b, .refl, .head ab₁ b₁b⟩
    obtain ⟨d, b₁d, c₁d⟩ := local' a b₁ c₁ ab₁ ac₁
    obtain ⟨e, be, de⟩ := ih b₁ ab₁ b d b₁b b₁d
    obtain ⟨f, cf, ef⟩ := ih c₁ ac₁ c e c₁c (c₁d.trans de)
    exact ⟨f, be.trans ef, cf⟩

/-- Joinable critical pairs and an oriented rule list give a confluent ground rewrite relation. -/
theorem confluent {R : List Rule} (joins : PairsJoin R) (wf : WellFounded (fun a b : Ground => Step R b a))
    {a b c : Ground} (hb : Steps R a b) (hc : Steps R a c) : Joinable R b c :=
  newman wf (fun _ _ _ h₁ h₂ => local_confluence joins h₁ h₂) a b c hb hc

end Fang.Ueq
