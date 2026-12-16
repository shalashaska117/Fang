/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   First-order terms for the unit-equality completion checker: names are strings, the arity of an occurrence is
   its argument count, variables come from any type. Ground terms are `Term Empty`. -/
import Mathlib.Logic.Relation

namespace Fang.Ueq

inductive Term (V : Type) where
  | var : V → Term V
  | app : String → List (Term V) → Term V
  deriving Repr

instance {V : Type} : Inhabited (Term V) := ⟨.app "" []⟩

abbrev Ground := Term Empty

mutual
def Term.decEq {V : Type} [DecidableEq V] : (a b : Term V) → Decidable (a = b)
  | .var x, .var y => if h : x = y then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .var _, .app _ _ => isFalse (by intro e; cases e)
  | .app _ _, .var _ => isFalse (by intro e; cases e)
  | .app f as, .app g bs =>
    if hf : f = g then
      match Term.decEqList as bs with
      | isTrue h => isTrue (by subst hf; subst h; rfl)
      | isFalse h => isFalse (by intro e; cases e; exact h rfl)
    else isFalse (by intro e; cases e; exact hf rfl)
def Term.decEqList {V : Type} [DecidableEq V] : (as bs : List (Term V)) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro e; cases e)
  | _ :: _, [] => isFalse (by intro e; cases e)
  | a :: as, b :: bs =>
    match Term.decEq a b, Term.decEqList as bs with
    | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
    | isFalse h₁, _ => isFalse (by intro e; cases e; exact h₁ rfl)
    | _, isFalse h₂ => isFalse (by intro e; cases e; exact h₂ rfl)
end

instance {V : Type} [DecidableEq V] : DecidableEq (Term V) := Term.decEq

theorem Term.induction {V : Type} {P : Term V → Prop} (var : ∀ x, P (.var x))
    (app : ∀ f args, (∀ a ∈ args, P a) → P (.app f args)) : ∀ t, P t
  | .var x => var x
  | .app f args => app f args fun a member =>
    have := List.sizeOf_lt_of_mem member
    Term.induction var app a
termination_by t => sizeOf t
decreasing_by simp_wf; omega

def Term.subst {V W : Type} (σ : V → Term W) : Term V → Term W
  | .var x => σ x
  | .app f args => .app f (args.map (Term.subst σ))
termination_by t => sizeOf t

@[simp] theorem Term.subst_var {V W : Type} (σ : V → Term W) (x : V) : (Term.var x).subst σ = σ x := by
  simp [Term.subst]

@[simp] theorem Term.subst_app {V W : Type} (σ : V → Term W) (f : String) (args : List (Term V)) :
    (Term.app f args).subst σ = .app f (args.map (Term.subst σ)) := by
  simp [Term.subst]

theorem Term.subst_subst {U V W : Type} (σ : U → Term V) (τ : V → Term W) (t : Term U) :
    (t.subst σ).subst τ = t.subst (fun x => (σ x).subst τ) := by
  induction t using Term.induction with
  | var x => simp
  | app f args ih =>
    simp only [Term.subst_app, List.map_map, Term.app.injEq, true_and]
    exact List.map_congr_left fun a member => by simpa using ih a member

theorem Term.subst_id {V : Type} (t : Term V) : t.subst Term.var = t := by
  induction t using Term.induction with
  | var x => simp
  | app f args ih =>
    simp only [Term.subst_app, Term.app.injEq, true_and]
    conv => rhs; rw [← List.map_id args]
    exact List.map_congr_left ih

theorem Term.subst_congr {V W : Type} {σ τ : V → Term W} (same : ∀ x, σ x = τ x) (t : Term V) :
    t.subst σ = t.subst τ := by
  rw [show σ = τ from funext same]

def Term.occurs {V : Type} [DecidableEq V] (x : V) : Term V → Bool
  | .var y => decide (x = y)
  | .app _ args => args.attach.any fun ⟨a, _⟩ => Term.occurs x a
termination_by t => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega

theorem Term.occurs_app {V : Type} [DecidableEq V] (x : V) (f : String) (args : List (Term V)) :
    (Term.app f args).occurs x = args.any (Term.occurs x) := by
  rw [Term.occurs]
  simp [List.any_eq]

/-- Substituting for a variable that does not occur changes nothing. -/
theorem Term.subst_not_occurs {V : Type} [DecidableEq V] {x : V} {t : Term V}
    (absent : t.occurs x = false) (σ : V → Term V) (fixed : ∀ y, y ≠ x → σ y = .var y) : t.subst σ = t := by
  induction t using Term.induction with
  | var y =>
    simp only [Term.occurs, decide_eq_false_iff_not] at absent
    simp [fixed y (Ne.symm absent)]
  | app f args ih =>
    rw [Term.occurs_app] at absent
    simp only [List.any_eq_false, Bool.not_eq_true] at absent
    simp only [Term.subst_app, Term.app.injEq, true_and]
    conv => rhs; rw [← List.map_id args]
    exact List.map_congr_left fun a member => ih a member (absent a member)

def Term.size {V : Type} : Term V → Nat
  | .var _ => 1
  | .app _ args => 1 + (args.map Term.size).sum
termination_by t => sizeOf t

@[simp] theorem Term.size_var {V : Type} (x : V) : (Term.var x).size = 1 := by simp [Term.size]
@[simp] theorem Term.size_app {V : Type} (f : String) (args : List (Term V)) :
    (Term.app f args).size = 1 + (args.map Term.size).sum := by simp [Term.size]

theorem Term.size_le_sum {V : Type} {a : Term V} {args : List (Term V)} (member : a ∈ args) :
    a.size ≤ (args.map Term.size).sum := by
  induction args with
  | nil => cases member
  | cons b rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp member with rfl | inner
    · omega
    · have := ih inner; omega

/-- A variable's image is no larger than the instance of a term in which it occurs, and smaller when the term is
    not the variable itself. -/
theorem Term.size_occurs {V W : Type} [DecidableEq V] {x : V} {t : Term V} (present : t.occurs x = true)
    (σ : V → Term W) : (σ x).size ≤ (t.subst σ).size ∧ (t ≠ .var x → (σ x).size < (t.subst σ).size) := by
  induction t using Term.induction with
  | var y =>
    simp only [Term.occurs, decide_eq_true_eq] at present
    subst present
    simp
  | app f args ih =>
    rw [Term.occurs_app, List.any_eq_true] at present
    obtain ⟨a, member, inner⟩ := present
    have le := (ih a member inner).1
    have bound := Term.size_le_sum (List.mem_map_of_mem (f := Term.subst σ) member)
    simp only [Term.subst_app, Term.size_app, List.map_map] at bound ⊢
    exact ⟨by omega, fun _ => by omega⟩

/-- One position in a term: the siblings before and after it at each level. -/
inductive Ctx (V : Type) where
  | hole : Ctx V
  | app : String → List (Term V) → Ctx V → List (Term V) → Ctx V
  deriving Repr

def Ctx.plug {V : Type} : Ctx V → Term V → Term V
  | .hole, t => t
  | .app f pre c post, t => .app f (pre ++ c.plug t :: post)

def Ctx.subst {V W : Type} (σ : V → Term W) : Ctx V → Ctx W
  | .hole => .hole
  | .app f pre c post => .app f (pre.map (Term.subst σ)) (c.subst σ) (post.map (Term.subst σ))

theorem Ctx.plug_subst {V W : Type} (σ : V → Term W) (c : Ctx V) (t : Term V) :
    (c.plug t).subst σ = (c.subst σ).plug (t.subst σ) := by
  induction c with
  | hole => rfl
  | app f pre c post ih => simp [Ctx.plug, Ctx.subst, ih]

def Term.isApp {V : Type} : Term V → Bool
  | .app _ _ => true
  | .var _ => false

mutual
/-- Every decomposition of a term into a context and a non-variable subterm. -/
def decomps {V : Type} : Term V → List (Ctx V × Term V)
  | .var _ => []
  | .app f args => (.hole, .app f args) :: decompsArgs f [] args
def decompsArgs {V : Type} (f : String) (pre : List (Term V)) : List (Term V) → List (Ctx V × Term V)
  | [] => []
  | a :: post => (decomps a).map (fun p => (.app f pre p.1 post, p.2)) ++ decompsArgs f (pre ++ [a]) post
end

theorem decompsArgs_mem {V : Type} {f : String} {c : Ctx V} {u a : Term V} {post : List (Term V)}
    (inner : (c, u) ∈ decomps a) :
    ∀ (mid pre : List (Term V)), (.app f (pre ++ mid) c post, u) ∈ decompsArgs f pre (mid ++ a :: post)
  | [], pre => by
    simp only [List.nil_append, List.append_nil, decompsArgs, List.mem_append, List.mem_map]
    exact Or.inl ⟨(c, u), inner, rfl⟩
  | m :: mid, pre => by
    simp only [List.cons_append, decompsArgs, List.mem_append]
    right
    have := decompsArgs_mem (f := f) (post := post) inner mid (pre ++ [m])
    simpa using this

/-- Every non-variable subterm occurrence is enumerated. -/
theorem decomps_complete {V : Type} (c : Ctx V) {u : Term V} (isApp : u.isApp = true) :
    (c, u) ∈ decomps (c.plug u) := by
  induction c with
  | hole =>
    cases u with
    | var _ => simp [Term.isApp] at isApp
    | app f args => simp [Ctx.plug, decomps]
  | app f pre c post ih =>
    simp only [Ctx.plug, decomps, List.mem_cons]
    right
    simpa using decompsArgs_mem (f := f) (post := post) ih pre []

def Term.head? {V : Type} : Term V → Option (String × Nat)
  | .app f args => some (f, args.length)
  | .var _ => none

end Fang.Ueq
