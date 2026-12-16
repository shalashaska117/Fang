import NamedReplay

open Aeneas Aeneas.Std
namespace FangEprBlocksGenerator
open Fang.TptpCandidate.FullFof.Integration.Named

theorem replay_cons
    (limits : FangOriginalReplay.Limits) (threshold : Usize) (base : Nat) (next : U32)
    (formula : fang_skolem_core.fang_quantified_fof_core.Nnf)
    (rest : List fang_skolem_core.fang_quantified_fof_core.Nnf)
    (removed : fang_binder_removal_core.Removed) (fofFormula : fang_fof_core.Nnf)
    (named : fang_fof_core.naming.Named) (after : List Fang.Problem × U32 × List Usize)
    (removalRun : fang_binder_removal_core.remove_universals
      (FangQuantifiedPipeline.skolemNnf formula) limits.removal = .ok (.Ok removed))
    (formulaEq : FangQuantifiedPipeline.removedNnf removed.formula = fofFormula)
    (below : nnfBelow base fofFormula = true)
    (namingRun : fang_fof_core.naming.name_then_clausify fofFormula threshold next
      limits.clausification FangOriginalReplay.initialStatistics = .ok (.Ok named))
    (tailRun : replayNamedBlocks limits threshold base named.next rest = .ok after) :
    replayNamedBlocks limits threshold base next (formula :: rest) =
      .ok (FangScopedFof.decodeClauses named.clauses.val :: after.1, after.2.1,
        named.definitions.val.map (fun definition => alloc.vec.Vec.len definition.arguments) ++ after.2.2) := by
  rw [replayNamedBlocks]
  simp only [removalRun, FangOriginalReplay.observe, Result.match.ok, Bind.bind, Except.bind,
    formulaEq, below, ite_true, namingRun, tailRun]
  rfl

#print axioms replay_cons
end FangEprBlocksGenerator
