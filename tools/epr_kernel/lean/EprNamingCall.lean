/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Proof-producing, bounded unfolding of closed calls to the captured model.
   No generated definition is replaced. Lean checks each resulting proof term. -/
import Fof
import Lean.Elab.Tactic
import Lean.Meta.Tactic.Unfold

open Lean Meta Elab Tactic
open Aeneas Aeneas.Std
namespace FangEprNamingGenerator

private def allowed : List Name := [
  ``core.result.Result.Insts.CoreOpsTry.branch,
  ``Aeneas.Std.uncurry,
  ``alloc.vec.Vec.len,
  ``fang_fof_core.Work.tick,
  ``fang_fof_core.Work.allocate,
  ``fang_fof_core.check_shape,
  ``fang_fof_core.check_storage,
  ``fang_fof_core.singleton,
  ``fang_fof_core.add,
  ``fang_fof_core.multiply,
  ``alloc.vec.IntoIteratorVec.into_iter,
  ``alloc.vec.into_iter.IteratorIntoIter.next,
  ``fang_fof_core.naming.name_then_clausify,
  ``fang_fof_core.naming.name_nnf,
  ``fang_fof_core.naming.name_nnf_loop,
  ``fang_fof_core.naming.saturating_add,
  ``fang_fof_core.naming.saturating_mul,
  ``fang_fof_core.naming.Renamer.rename,
  ``fang_fof_core.naming.Renamer.name,
  ``fang_fof_core.naming.collect_term,
  ``fang_fof_core.naming.collect_term_loop,
  ``fang_fof_core.naming.collect_nnf,
  ``fang_fof_core.naming.collect_nnf_loop,
  ``fang_fof_core.naming.insert_variable,
  ``fang_fof_core.naming.insert_variable_loop,
  ``fang_fof_core.naming.variable_terms,
  ``fang_fof_core.naming.variable_terms_loop,
  ``fang_fof_core.copy_term,
  ``fang_fof_core.copy_term_loop,
  ``fang_fof_core.copy_arguments,
  ``fang_fof_core.copy_arguments_loop,
  ``fang_fof_core.copy_literal,
  ``fang_fof_core.append_literals_loop,
  ``fang_fof_core.append_literals,
  ``fang_fof_core.append_clauses_loop,
  ``fang_fof_core.append_clauses,
  ``fang_fof_core.append_cnf,
  ``fang_fof_core.product_row_loop,
  ``fang_fof_core.product_row,
  ``fang_fof_core.product_cnf_loop,
  ``fang_fof_core.product_cnf,
  ``fang_fof_core.clausify_nnf,
  ``fang_fof_core.nnf_entry.clausify_nnf_from]

private def rewriteClosed (e : Expr) (equation : Name) : MetaM (Option Simp.Result) :=
  withNewMCtxDepth <| withTransparency .default do
    let value ← mkConstWithFreshMVarLevels equation
    let (arguments, _, type) ← forallMetaTelescopeReducing (← inferType value)
    let type ← whnf (← instantiateMVars type)
    if !type.isAppOfArity ``Eq 3 then return none
    let lhs := type.appFn!.appArg!
    if !(← isDefEq lhs e) then return none
    let proof ← instantiateMVars (mkAppN value arguments)
    if ← hasAssignableMVar proof then return none
    let rhs ← instantiateMVars type.appArg!
    if rhs == e || (← hasAssignableMVar rhs) then return none
    return some { expr := rhs, proof? := some proof }

def closedUnfold (e : Expr) : SimpM Simp.Step := do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return .continue
  let some declaration := e.getAppFn.constName? | return .continue
  if !allowed.contains declaration && declaration != ``Slice.val then return .continue
  -- Descending into an open application also visits its closed function head.
  -- Expanding that head would expose symbolic branches before its inputs exist.
  if (← whnf (← inferType e)).isForall then return .continue
  if declaration == ``Slice.val then
    if e.getAppNumArgs != 2 then return .continue
    let slice := e.getAppArgs[1]!
    if !slice.isAppOfArity ``Slice.from 3 then return .continue
    let arguments := slice.getAppArgs
    let proof ← mkAppM ``Slice.from_val #[arguments[1]!, arguments[2]!]
    return .visit { expr := arguments[1]!, proof? := some proof }
  let some equation ← getUnfoldEqnFor? declaration | do
    let reduced ← deltaExpand e (· == declaration)
    if reduced == e then return .continue
    return .visit { expr := reduced }
  let some result ← rewriteClosed e equation | return .continue
  match ← reduceMatcher? result.expr with
  | .reduced reduced => return .visit { result with expr := reduced }
  | _ => return .visit result

elab "closed_epr_naming_step" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let context ← Simp.mkContext (congrTheorems := (← getSimpCongrTheorems))
      (config := { Simp.neutralConfig with letToHave := true })
    let (result, _) ← Simp.main target context (methods := { pre := closedUnfold })
    if result.expr == target then
      throwError "No supported closed generated call is ready\n{target}"
    replaceMainGoal [← applySimpResultToTarget goal target result]

end FangEprNamingGenerator
