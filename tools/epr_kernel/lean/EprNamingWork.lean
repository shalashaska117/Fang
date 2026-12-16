import EprNamingCopies
import EprNamingControl

open Aeneas Aeneas.Std
namespace FangEprNamingGenerator

theorem work_tick_value (work : fang_fof_core.Work) (limits : fang_fof_core.Limits)
    (fits : work.statistics.operations.val + 1 ≤ limits.max_operations.val) :
    work.tick limits = .ok (.Ok (), {
      statistics := { work.statistics with
        operations := (UScalar.ofNatCore (ty := .Usize)
          (work.statistics.operations.val + 1) (by scalar_tac)) } }) := by
  unfold fang_fof_core.Work.tick
  rw [FangQuantifiedKernel.Clausifier.bounded_add_value
    work.statistics.operations 1#usize limits.max_operations fang_fof_core.Resource.Operations
    (by scalar_tac)]
  have one_value : (1#usize).val = 1 := by scalar_tac
  simp only [bind_ok, branch_ok_value, one_value]

theorem work_allocate_value (work : fang_fof_core.Work) (count : Usize)
    (limits : fang_fof_core.Limits)
    (fits : work.statistics.allocated_nodes.val + count.val ≤ limits.max_stored_nodes.val) :
    work.allocate count limits = .ok (.Ok (), {
      statistics := { work.statistics with
        allocated_nodes := (UScalar.ofNatCore (ty := .Usize)
          (work.statistics.allocated_nodes.val + count.val) (by scalar_tac)) } }) := by
  unfold fang_fof_core.Work.allocate
  rw [FangQuantifiedKernel.Clausifier.bounded_add_value
    work.statistics.allocated_nodes count limits.max_stored_nodes fang_fof_core.Resource.StoredNodes fits]
  simp only [bind_ok, branch_ok_value]

#print axioms work_tick_value
#print axioms work_allocate_value

end FangEprNamingGenerator
