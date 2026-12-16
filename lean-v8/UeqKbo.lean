/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Knuth-Bendix order with positive symbol weights, variables of weight 1 and a rank per symbol. The executable
   test `Kbo.gt` decides orientation on open terms; on ground terms the same test is a well-founded relation that
   every rewrite step of an oriented rule list decreases. Neither totality nor transitivity is used. -/
import UeqRewrite
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Algebra.Order.BigOperators.Group.List

namespace Fang.Ueq

/-- A symbol is a name and an arity. -/
structure Kbo where
  weight : String → Nat → Nat
  rank : String → Nat → Nat
  positive : ∀ f n, 0 < weight f n



def Kbo.w (k : Kbo) {V : Type} : Term V → Nat
  | .var _ => 1
  | .app f args => k.weight f args.length + (args.map k.w).sum
termination_by t => sizeOf t

@[simp] theorem Kbo.w_var (k : Kbo) {V : Type} (x : V) : k.w (.var x) = 1 := by simp [Kbo.w]
@[simp] theorem Kbo.w_app (k : Kbo) {V : Type} (f : String) (args : List (Term V)) :
    k.w (.app f args) = k.weight f args.length + (args.map k.w).sum := by simp [Kbo.w]

theorem Kbo.w_pos (k : Kbo) {V : Type} (t : Term V) : 0 < k.w t := by
  cases t with
  | var => simp
  | app f args => have := k.positive f args.length; simp; omega

theorem sum_le_of_mem {α : Type} (g : α → Nat) {a : α} {l : List α} (member : a ∈ l) :
    g a ≤ (l.map g).sum := by
  induction l with
  | nil => cases member
  | cons b rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp member with rfl | inner
    · omega
    · have := ih inner; omega

theorem Kbo.w_arg (k : Kbo) {V : Type} {a : Term V} {f : String} {args : List (Term V)} (member : a ∈ args) :
    k.w a < k.w (.app f args) := by
  have := sum_le_of_mem k.w member
  have := k.positive f args.length
  simp; omega

def Term.vars {V : Type} : Term V → List V
  | .var x => [x]
  | .app _ args => args.flatMap Term.vars
termination_by t => sizeOf t

@[simp] theorem Term.vars_var {V : Type} (x : V) : (Term.var x).vars = [x] := by simp [Term.vars]
@[simp] theorem Term.vars_app {V : Type} (f : String) (args : List (Term V)) :
    (Term.app f args).vars = args.flatMap Term.vars := by simp [Term.vars]

def varCond {V : Type} [DecidableEq V] (s t : Term V) : Bool :=
  t.vars.all fun x => t.vars.count x ≤ s.vars.count x

mutual
def Kbo.gt (k : Kbo) {V : Type} [DecidableEq V] : Term V → Term V → Bool
  | .var _, _ => false
  | .app f ss, .var x =>
    varCond (.app f ss) (.var x) && decide (k.w (Term.var x) < k.w (Term.app f ss))
  | .app f ss, .app g ts =>
    varCond (.app f ss) (.app g ts) &&
      (decide (k.w (Term.app g ts) < k.w (Term.app f ss)) ||
        (decide (k.w (Term.app f ss) = k.w (Term.app g ts)) &&
          (if f = g ∧ ss.length = ts.length then k.lexGt ss ts
           else decide (k.rank g ts.length < k.rank f ss.length))))
def Kbo.lexGt (k : Kbo) {V : Type} [DecidableEq V] : List (Term V) → List (Term V) → Bool
  | a :: as, b :: bs => if a = b then k.lexGt as bs else k.gt a b
  | _, _ => false
end

theorem Kbo.lexGt_cons (k : Kbo) {V : Type} [DecidableEq V] (a b : Term V) (as bs : List (Term V)) :
    k.lexGt (a :: as) (b :: bs) = if a = b then k.lexGt as bs else k.gt a b := by
  rw [Kbo.lexGt]

@[simp] theorem Kbo.lexGt_nil (k : Kbo) {V : Type} [DecidableEq V] (bs : List (Term V)) :
    k.lexGt [] bs = false := by
  cases bs <;> simp [Kbo.lexGt]

theorem Kbo.gt_app_app (k : Kbo) {V : Type} [DecidableEq V] (f g : String) (ss ts : List (Term V)) :
    k.gt (.app f ss) (.app g ts) =
      (varCond (.app f ss) (.app g ts) &&
        (decide (k.w (Term.app g ts) < k.w (Term.app f ss)) ||
          (decide (k.w (Term.app f ss) = k.w (Term.app g ts)) &&
            (if f = g ∧ ss.length = ts.length then k.lexGt ss ts
             else decide (k.rank g ts.length < k.rank f ss.length))))) := by
  rw [Kbo.gt]

theorem ground_vars (t : Ground) : t.vars = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun x _ => x.elim

theorem ground_varCond (s t : Ground) : varCond s t = true := by
  simp [varCond, ground_vars]

/-! Irreflexivity. -/

theorem Kbo.gt_irrefl (k : Kbo) {V : Type} [DecidableEq V] (t : Term V) : k.gt t t = false := by
  induction t using Term.induction with
  | var x => simp [Kbo.gt]
  | app f args ih =>
    rw [Kbo.gt_app_app]
    have lex : ∀ l : List (Term V), (∀ a ∈ l, k.gt a a = false) → k.lexGt l l = false := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ihl =>
        intro each
        rw [Kbo.lexGt_cons]
        simp only [ite_true]
        exact ihl fun b member => each b (by simp [member])
    simp [lex args ih]

theorem Kbo.ne_of_gt (k : Kbo) {V : Type} [DecidableEq V] {s t : Term V} (greater : k.gt s t = true) : s ≠ t := by
  rintro rfl
  simp [k.gt_irrefl] at greater

/-! Monotonicity on ground terms. -/

theorem sum_set {α : Type} (g : α → Nat) :
    ∀ (l : List α) (i : Nat) (h : i < l.length) (a : α),
      ((l.set i a).map g).sum + g l[i] = (l.map g).sum + g a
  | [], _, h, _ => by simp at h
  | b :: rest, 0, _, a => by simp; omega
  | b :: rest, i + 1, h, a => by
    have := sum_set g rest i (by simpa using h) a
    simp at this ⊢; omega

theorem Kbo.lexGt_set (k : Kbo) {V : Type} [DecidableEq V] {s t : Term V} (greater : k.gt s t = true) :
    ∀ (l : List (Term V)) (i : Nat) (h : i < l.length), l[i] = s → k.lexGt l (l.set i t) = true
  | [], _, h, _ => by simp at h
  | a :: rest, 0, _, at_i => by
    simp only [List.getElem_cons_zero] at at_i
    subst at_i
    simp [Kbo.lexGt_cons, k.ne_of_gt greater, greater]
  | a :: rest, i + 1, h, at_i => by
    simp only [List.set_cons_succ, Kbo.lexGt_cons, ite_true]
    exact k.lexGt_set greater rest i (by simpa using h) (by simpa using at_i)

theorem Kbo.gt_arg (k : Kbo) {s t : Ground} (greater : k.gt s t = true) (f : String) (args : List Ground)
    (i : Nat) (h : i < args.length) (at_i : args[i] = s) :
    k.gt (.app f args) (.app f (args.set i t)) = true := by
  have weights := sum_set k.w args i h t
  rw [at_i] at weights
  have original := greater
  rw [Kbo.gt_app_app]
  cases s with
  | var x => exact x.elim
  | app g ss =>
    cases t with
    | var x => exact x.elim
    | app g' ts =>
      rw [Kbo.gt_app_app] at greater
      simp only [ground_varCond, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at greater
      simp only [ground_varCond, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
        Kbo.w_app, List.length_set, and_self, ite_true]
      rcases greater with lighter | ⟨same, _⟩
      · left; simp only [Kbo.w_app] at lighter weights; omega
      · right
        refine ⟨by simp only [Kbo.w_app] at same weights; omega, ?_⟩
        exact k.lexGt_set original args i h at_i

/-! Stability under ground substitution. -/

theorem Kbo.w_subst (k : Kbo) {V : Type} (σ : V → Ground) (t : Term V) :
    k.w (t.subst σ) = k.w t + (t.vars.map fun x => k.w (σ x) - 1).sum := by
  induction t using Term.induction with
  | var x => have := k.w_pos (σ x); simp; omega
  | app f args ih =>
    simp only [Term.subst_app, Kbo.w_app, List.length_map, Term.vars_app, List.map_map]
    have sums : ∀ l : List (Term V), (∀ a ∈ l, k.w (a.subst σ) = k.w a + (a.vars.map fun x => k.w (σ x) - 1).sum) →
        (l.map (k.w ∘ Term.subst σ)).sum =
          (l.map k.w).sum + ((l.flatMap Term.vars).map fun x => k.w (σ x) - 1).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ihl =>
        intro each
        have := ihl fun b member => each b (by simp [member])
        have := each a (by simp)
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.flatMap_cons, List.map_append,
          List.sum_append] at *
        omega
    rw [sums args ih]
    omega

theorem sublist_sum_le {α : Type} (g : α → Nat) {l₁ l₂ : List α} (sub : l₁.Sublist l₂) :
    (l₁.map g).sum ≤ (l₂.map g).sum := by
  induction sub with
  | slnil => simp
  | cons a _ ih => simp; omega
  | cons_cons a _ ih => simp; omega

theorem vars_sum_le {V : Type} [DecidableEq V] {s t : Term V} (cond : varCond s t = true) (g : V → Nat) :
    (t.vars.map g).sum ≤ (s.vars.map g).sum := by
  have sub : t.vars.Subperm s.vars := by
    rw [List.subperm_ext_iff]
    intro x member
    simp only [varCond, List.all_eq_true, decide_eq_true_eq] at cond
    exact cond x member
  obtain ⟨m, perm, sublist⟩ := sub
  rw [← (perm.map g).sum_eq]
  exact sublist_sum_le g sublist

theorem Kbo.gt_subst (k : Kbo) {V : Type} [DecidableEq V] (σ : V → Ground) :
    ∀ (l r : Term V), k.gt l r = true → k.gt (l.subst σ) (r.subst σ) = true := by
  intro l
  induction l using Term.induction with
  | var x => intro r greater; simp [Kbo.gt] at greater
  | app f ss ih =>
    intro r greater
    have lw := k.w_subst σ (.app f ss)
    have rw' := k.w_subst σ r
    cases r with
    | var x =>
      rw [Kbo.gt] at greater
      simp only [Bool.and_eq_true, decide_eq_true_eq] at greater
      have le := vars_sum_le greater.1 (fun x => k.w (σ x) - 1)
      have heavier := greater.2
      simp only [Term.subst_var, Term.vars_var, Kbo.w_var, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] at le heavier ⊢
      simp only [Term.subst_app] at lw ⊢
      cases hx : σ x with
      | var e => exact e.elim
      | app g ts =>
        rw [hx] at le
        rw [Kbo.gt_app_app]
        simp only [ground_varCond, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
        left
        omega
    | app g ts =>
      rw [Kbo.gt_app_app] at greater
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at greater
      obtain ⟨cond, rest⟩ := greater
      have le := vars_sum_le cond (fun x => k.w (σ x) - 1)
      simp only [Term.subst_app] at lw rw' ⊢
      rw [Kbo.gt_app_app]
      simp only [ground_varCond, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
        List.length_map]
      rcases rest with lighter | ⟨same, side⟩
      · left; omega
      · by_cases strict : k.w ((Term.app g ts).subst σ) < k.w ((Term.app f ss).subst σ)
        · left; simpa using strict
        · right
          simp only [Term.subst_app] at strict
          refine ⟨by omega, ?_⟩
          by_cases heads : f = g ∧ ss.length = ts.length
          · rw [ite_eq_left heads] at side ⊢
            -- lexicographic part, element by element
            have lex : ∀ (as bs : List (Term V)), (∀ a ∈ as, a ∈ ss) → k.lexGt as bs = true →
                k.lexGt (as.map (Term.subst σ)) (bs.map (Term.subst σ)) = true := by
              intro as
              induction as with
              | nil => intro bs _ h; simp at h
              | cons a as iha =>
                intro bs inside h
                cases bs with
                | nil => simp [Kbo.lexGt] at h
                | cons b bs =>
                  rw [Kbo.lexGt_cons] at h
                  simp only [List.map_cons, Kbo.lexGt_cons]
                  by_cases e : a = b
                  · subst e
                    rw [ite_eq_left rfl] at h
                    rw [ite_eq_left rfl]
                    exact iha bs (fun x m => inside x (by simp [m])) h
                  · rw [ite_eq_right e] at h
                    have inst := ih a (inside a (by simp)) b h
                    rw [ite_eq_right (k.ne_of_gt inst)]
                    exact inst
            exact lex ss ts (fun _ m => m) side
          · rw [ite_eq_right heads] at side ⊢
            simpa using side

/-- Every step of a rule list whose rules are all oriented decreases on ground terms. -/
theorem Kbo.step_gt (k : Kbo) {R : List Rule} (oriented : ∀ ρ ∈ R, k.gt ρ.lhs ρ.rhs = true) {s t : Ground}
    (step : Step R s t) : k.gt s t = true := by
  induction step with
  | root member σ => exact k.gt_subst σ _ _ (oriented _ member)
  | arg f args i h inner ih =>
    exact k.gt_arg ih f args i h rfl

/-! Well-foundedness on ground terms. -/

/-- Lists of accessible terms under the lexicographic part of the order. -/
def LexBelow (k : Kbo) (as bs : List Ground) : Prop :=
  (∀ a ∈ as, Acc (fun a b => k.gt b a = true) a) ∧ as.length = bs.length ∧ k.lexGt bs as = true

theorem Kbo.lex_acc (k : Kbo) :
    ∀ (n : Nat) (bs : List Ground), bs.length = n → (∀ b ∈ bs, Acc (fun a b => k.gt b a = true) b) →
      Acc (LexBelow k) bs := by
  intro n
  induction n with
  | zero =>
    intro bs len _
    cases bs with
    | cons => simp at len
    | nil => exact ⟨_, fun as below => by simp [LexBelow] at below⟩
  | succ n ih =>
    intro bs len each
    cases bs with
    | nil => simp at len
    | cons b rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      have outer : ∀ b, Acc (fun a b => k.gt b a = true) b → ∀ rest : List Ground, rest.length = n →
          Acc (LexBelow k) rest → Acc (LexBelow k) (b :: rest) := by
        intro b accB
        induction accB with
        | intro b _ ihb =>
          intro rest len accRest
          induction accRest with
          | intro rest _ ihr =>
            refine ⟨_, fun as below => ?_⟩
            obtain ⟨elems, lens, lex⟩ := below
            cases as with
            | nil => simp at lens
            | cons a as =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at lens
              rw [Kbo.lexGt_cons] at lex
              by_cases e : b = a
              · subst e
                rw [ite_eq_left rfl] at lex
                exact ihr as ⟨fun x m => elems x (by simp [m]), lens, lex⟩ (by omega)
              · rw [ite_eq_right e] at lex
                exact ihb a lex as (by omega)
                  (ih as (by omega) fun x m => elems x (by simp [m]))
      exact outer b (each b (by simp)) rest len (ih rest len fun x m => each x (by simp [m]))

theorem Kbo.wellFounded (k : Kbo) : WellFounded (fun a b : Ground => k.gt b a = true) := by
  refine ⟨fun t => ?_⟩
  -- strong induction on the weight
  have byWeight : ∀ n, ∀ t : Ground, k.w t = n → Acc (fun a b : Ground => k.gt b a = true) t := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihw =>
      -- arguments of a term of weight n are accessible
      have argsAcc : ∀ (f : String) (args : List Ground), k.w (.app f args) = n →
          ∀ a ∈ args, Acc (fun a b : Ground => k.gt b a = true) a := fun f args hw a member =>
        ihw (k.w a) (by have := k.w_arg (f := f) member; omega) a rfl
      have byRank : ∀ r, ∀ (f : String) (args : List Ground), k.w (.app f args) = n →
          k.rank f args.length = r → Acc (fun a b : Ground => k.gt b a = true) (.app f args) := by
        intro r
        induction r using Nat.strong_induction_on with
        | _ r ihr =>
          intro f args hw hr
          have accArgs := k.lex_acc args.length args rfl (argsAcc f args hw)
          induction accArgs with
          | intro args _ ihl =>
            refine ⟨_, fun v greater => ?_⟩
            cases v with
            | var e => exact e.elim
            | app g vs =>
              rw [Kbo.gt_app_app] at greater
              simp only [ground_varCond, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq,
                Bool.and_eq_true] at greater
              rcases greater with lighter | ⟨same, side⟩
              · exact ihw _ (by omega) _ rfl
              · by_cases heads : f = g ∧ args.length = vs.length
                · rw [ite_eq_left heads] at side
                  obtain ⟨rfl, lens⟩ := heads
                  exact ihl vs ⟨argsAcc f vs (by omega), lens.symm, side⟩ (by omega) (by rw [← lens]; exact hr)
                · rw [ite_eq_right heads] at side
                  simp only [decide_eq_true_eq] at side
                  exact ihr _ (by omega) g vs (by omega) rfl
      intro t hw
      cases t with
      | var e => exact e.elim
      | app f args => exact byRank _ f args hw rfl
  exact byWeight _ t rfl

/-- No infinite rewrite sequence on ground terms. -/
theorem Kbo.steps_wellFounded (k : Kbo) {R : List Rule} (oriented : ∀ ρ ∈ R, k.gt ρ.lhs ρ.rhs = true) :
    WellFounded (fun a b : Ground => Step R b a) :=
  Subrelation.wf (fun step => k.step_gt oriented step) k.wellFounded

end Fang.Ueq
