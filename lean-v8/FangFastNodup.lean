/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Duplicate detection in linear expected time. `nodup` walks the list once with a
   hash set of the elements seen so far; `nodup_iff` proves it true exactly when the
   list has no duplicates, so it decides `List.Nodup` like the quadratic
   `List.nodupDecidable`. Declaration names are compared through an injective key. -/
import TptpLexical

namespace FangFastNodup
open Fang.TptpCandidate

/-- False at the first element already in `seen`. -/
def nodupGo {α : Type} [BEq α] [Hashable α] : List α → Std.HashSet α → Bool
  | [], _ => true
  | value :: rest, seen => if seen.contains value then false else nodupGo rest (seen.insert value)

def nodup {α : Type} [BEq α] [Hashable α] (values : List α) : Bool :=
  nodupGo values ∅

theorem nodupGo_iff {α : Type} [BEq α] [LawfulBEq α] [Hashable α] :
    ∀ (values : List α) (seen : Std.HashSet α),
      nodupGo values seen = true ↔ values.Nodup ∧ ∀ value ∈ values, seen.contains value = false
  | [], seen => by simp [nodupGo]
  | value :: rest, seen => by
    by_cases present : seen.contains value = true
    · simp only [nodupGo, present, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
      intro _ absent
      have := absent value (by simp)
      rw [present] at this
      cases this
    · have ih := nodupGo_iff rest (seen.insert value)
      simp only [nodupGo, present, Bool.false_eq_true, ↓reduceIte, ih, List.nodup_cons,
        List.mem_cons, forall_eq_or_imp, Std.HashSet.contains_insert, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne]
      simp only [Bool.not_eq_true] at present
      constructor
      · rintro ⟨unique, fresh⟩
        exact ⟨⟨fun member => (fresh value member).1 rfl, unique⟩, trivial,
          fun other member => (fresh other member).2⟩
      · rintro ⟨⟨absent, unique⟩, _, fresh⟩
        refine ⟨unique, fun other member => ⟨?_, fresh other member⟩⟩
        rintro rfl
        exact absent member

theorem nodup_iff {α : Type} [BEq α] [LawfulBEq α] [Hashable α] (values : List α) :
    nodup values = true ↔ values.Nodup := by
  simp [nodup, nodupGo_iff]

/-- Equal to the decision of `List.Nodup` under any instance. -/
theorem nodup_eq_decide {α : Type} [BEq α] [LawfulBEq α] [Hashable α] (values : List α)
    [Decidable values.Nodup] : nodup values = decide values.Nodup := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact nodup_iff values

/-- An injective key for declaration names: atoms and integers stay apart. -/
def nameKey : Name → Bool × String
  | .atom value => (true, value)
  | .integer value => (false, value)

theorem nameKey_injective : Function.Injective nameKey := by
  intro left right same
  cases left <;> cases right <;> simp_all [nameKey]

theorem nodup_map_injective {α β : Type} {f : α → β} (injective : Function.Injective f) (values : List α) :
    (values.map f).Nodup ↔ values.Nodup := by
  simp only [List.Nodup, List.pairwise_map]
  constructor
  · exact List.Pairwise.imp (fun different same => different (congrArg f same))
  · exact List.Pairwise.imp (fun different same => different (injective same))

def nodupNames (names : List Name) : Bool :=
  nodup (names.map nameKey)

theorem nodupNames_iff (names : List Name) : nodupNames names = true ↔ names.Nodup := by
  rw [nodupNames, nodup_iff, nodup_map_injective nameKey_injective]

/-- The branch taken by `if names.Nodup then` is the branch taken by `nodupNames`. -/
theorem ite_nodupNames {β : Type} (names : List Name) (yes no : β) :
    (if nodupNames names = true then yes else no) = (if names.Nodup then yes else no) := by
  by_cases unique : names.Nodup
  · simp [unique, (nodupNames_iff names).mpr unique]
  · simp [unique, mt (nodupNames_iff names).mp unique]

/-- The same for `if decide names.Nodup then`, under any decision instance. -/
theorem ite_nodupNames_decide {β : Type} (names : List Name) [Decidable names.Nodup] (yes no : β) :
    (if nodupNames names = true then yes else no) = (if decide names.Nodup = true then yes else no) := by
  by_cases unique : names.Nodup
  · simp [unique, (nodupNames_iff names).mpr unique]
  · simp [unique, mt (nodupNames_iff names).mp unique]

end FangFastNodup

#print axioms FangFastNodup.nodup_iff
#print axioms FangFastNodup.nodup_eq_decide
#print axioms FangFastNodup.nodupNames_iff
#print axioms FangFastNodup.ite_nodupNames
#print axioms FangFastNodup.ite_nodupNames_decide
