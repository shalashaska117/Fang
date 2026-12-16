import EprNamingCall

open Aeneas Aeneas.Std
namespace FangEprNamingGenerator

theorem check_shape_within (clauses literals width : Usize) (limits : fang_fof_core.Limits)
    (clausesFit : clauses.val ≤ limits.max_clauses.val)
    (widthFits : width.val ≤ limits.max_literals_per_clause.val)
    (literalsFit : literals.val ≤ limits.max_literals.val) :
    fang_fof_core.check_shape clauses literals width limits = .ok (.Ok ()) := by
  have hc : ¬ clauses > limits.max_clauses := by
    simpa only [gt_iff_lt, UScalar.lt_equiv] using (Nat.not_lt.mpr clausesFit)
  have hw : ¬ width > limits.max_literals_per_clause := by
    simpa only [gt_iff_lt, UScalar.lt_equiv] using (Nat.not_lt.mpr widthFits)
  have hl : ¬ literals > limits.max_literals := by
    simpa only [gt_iff_lt, UScalar.lt_equiv] using (Nat.not_lt.mpr literalsFit)
  simp only [fang_fof_core.check_shape, hc, hw, hl, ↓reduceIte]

theorem check_shape_clause_limit (clauses literals width : Usize) (limits : fang_fof_core.Limits)
    (exceeded : limits.max_clauses.val < clauses.val) :
    fang_fof_core.check_shape clauses literals width limits =
      .ok (.Err (.Resource .Clauses)) := by
  have hc : clauses > limits.max_clauses := by
    simpa only [gt_iff_lt, UScalar.lt_equiv] using exceeded
  simp only [fang_fof_core.check_shape, hc, ↓reduceIte]

#print axioms check_shape_within
#print axioms check_shape_clause_limit

end FangEprNamingGenerator
