import EprNamingCopies
import EprNamingResources
import EprNamingControl
import EprNamingWork
import EprNamingVectors

open Aeneas Aeneas.Std
open Lean Meta Elab Tactic
open FangKernelGenerator
namespace FangEprNamingGenerator

initialize registerTraceClass `FangEprNaming.calls

private def reportProgress (message : String) : CoreM Unit := do
  unless ← isTracingEnabledFor `FangEprNaming.calls do return
  if let some path ← IO.getEnv "FANG_EPR_NAMING_TRACE" then
    IO.FS.withFile path .append fun handle => do
      handle.putStrLn message
      handle.flush

elab "naming_scalar" : tactic => do
  Lean.Elab.Term.withoutErrToSorry <| withoutRecover do
    let target ← instantiateMVars (← getMainTarget)
    let negated := target.isAppOfArity ``Not 1
    let comparison := if negated then target.appArg! else target
    if comparison.isAppOfArity ``LT.lt 4 && comparison.getAppArgs[3]!.isAppOfArity ``Slice.len 2 then
      reportProgress "slice comparison: rewrite scalar order"
      evalTactic (← `(tactic| erw [UScalar.lt_equiv]))
      reportProgress "slice comparison: rewrite right length value"
      if negated then
        evalTactic (← `(tactic| conv =>
          arg 1
          rhs
          rw [Slice.len_val]))
      else
        evalTactic (← `(tactic| conv =>
          rhs
          rw [Slice.len_val]))
      reportProgress "slice comparison: rewrite slice value"
      evalTactic (← `(tactic|
        simp (config := { failIfUnchanged := false }) only [Slice.length]))
      evalTactic (← `(tactic| try closed_epr_naming_step))
      reportProgress "slice comparison: discharge normalized arithmetic"
      evalTactic (← `(tactic|
        simp only [List.length_cons, List.length_nil] <;> scalar_tac_preprocess <;> omega))
    else
      evalTactic (← `(tactic| kernel_scalar))

elab "reduce_epr_naming_primitives" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let simpSyntax ← `(tactic|
  simp (config := { singlePass := true }) (disch := naming_scalar) only [
    ↓Aeneas.Std.bind_tc_eq,
    Slice.len,
    ↓FangEprNamingGenerator.insert_from,
    List.insertIdx_zero, List.insertIdx_succ_cons,
    ↓FangEprNamingGenerator.copy_empty_arguments,
    ↓FangEprNamingGenerator.copy_arguments_finished,
    ↓FangEprNamingGenerator.check_shape_within,
    ↓FangEprNamingGenerator.check_shape_clause_limit,
    ↓FangEprNamingGenerator.branch_ok_value,
    ↓FangEprNamingGenerator.branch_err_value,
    ↓FangEprNamingGenerator.work_tick_value,
    ↓FangEprNamingGenerator.work_allocate_value,
    FangKernelGenerator.index_from, FangKernelGenerator.push_from, FangKernelGenerator.usize_checked_add_value, FangKernelGenerator.checked_add_value, FangKernelGenerator.usize_checked_mul_value, FangOriginalKernelProbe.add_value, FangOriginalKernelProbe.sub_value, FangOriginalReplay.initialStatistics, FangQuantifiedKernel.Clausifier.bounded_add_value, FangQuantifiedKernel.Clausifier.limits, FangQuantifiedKernel.vector, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero, List.length_cons, List.length_nil, List.nil_append, Nat.add_one_sub_one, Nat.not_ofNat_le_one, Nat.not_ofNat_lt_one, Nat.reduceAdd, Nat.reduceLT, Nat.reduceMul, Nat.reduceSub, Order.lt_one_iff, Order.lt_two_iff, Result.ok.injEq, Slice.from_val, Slice.getElem?_Usize_eq, Slice.index_usize, Slice.val_from, Std.bind_assoc, Std.le_refl, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, UScalar.val_not_eq_imp_not_eq, Usize.ofNatCore_val_eq, add_zero, alloc.vec.Vec.deref, alloc.vec.Vec.from, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.val, and_self, and_true, bind_ok, core.cmp.impls.OrdUsize.max, core.option.Option.ok_or, core.result.Result.Ok.injEq, fang_fof_core.Preprocessed.mk.injEq, fang_fof_core.Statistics.mk.injEq, getElem?_pos, gt_iff_lt, lift, lt_self_iff_false, mul_one, one_ne_zero, true_and, tsub_self, zero_add, zero_le, zero_mul, ↓reduceIte])
    let { ctx, simprocs, dischargeWrapper, .. } ← mkSimpContext simpSyntax (eraseLocal := false)
    dischargeWrapper.with fun discharge? => do
      let target ← instantiateMVars (← goal.getType)
      let discharge := discharge?.getD Simp.dischargeDefault?
      let closedDischarge : Simp.Discharge := fun proposition => do
        let proposition ← instantiateMVars proposition
        if proposition.hasFVar || proposition.hasMVar || proposition.hasLooseBVars then
          return none
        if ← isTracingEnabledFor `FangEprNaming.calls then
          reportProgress s!"arithmetic begin {(toString (← ppExpr proposition)).take 4096}"
        let result ← withLCtx {} {} <| discharge proposition
        let some proof := result | do
          reportProgress "arithmetic end proved=false"
          return none
        let proof ← instantiateMVars proof
        if (proof.find? (fun expression => expression.isConstOf ``sorryAx)).isSome then
          reportProgress "arithmetic proof rejected: sorryAx"
          return none
        if proof.hasFVar || proof.hasMVar || proof.hasLooseBVars then
          reportProgress "arithmetic proof rejected: open proof"
          return none
        if !(← withTransparency .default <| isDefEq (← inferType proof) proposition) then
          throwError "Arithmetic discharger returned a proof of a different proposition"
        reportProgress "arithmetic end proved=true; closed proof"
        return some proof
      let defaults := Simp.mkMethods simprocs closedDischarge false
      let unfolded ← IO.mkRef (0 : Nat)
      let closedCondition : Simp.Simproc := fun expression => do
        let expression ← instantiateMVars expression
        if !expression.isAppOfArity ``ite 5 then return .continue
        let arguments := expression.getAppArgs
        let condition := arguments[1]!
        if ← isTracingEnabledFor `FangEprNaming.calls then
          reportProgress s!"condition begin {(toString (← ppExpr condition)).take 4096}"
        if let some proof ← closedDischarge condition then
          reportProgress "condition proved true"
          let equality ← mkEqTrue proof
          let branchLemma := mkConst ``ite_eq_left_of_eq_true expression.getAppFn.constLevels!
          return .visit { expr := arguments[3]!, proof? := some (mkAppN branchLemma (arguments.push equality)) }
        if let some proof ← closedDischarge (mkApp (mkConst ``Not) condition) then
          reportProgress "condition proved false"
          let equality ← mkEqFalse proof
          let branchLemma := mkConst ``ite_eq_right_of_eq_false expression.getAppFn.constLevels!
          return .visit { expr := arguments[4]!, proof? := some (mkAppN branchLemma (arguments.push equality)) }
        reportProgress "condition not discharged"
        return .continue
      let sequentialBind : Simp.Simproc := fun expression => do
        let expression ← instantiateMVars expression
        if !expression.isAppOfArity ``Aeneas.Std.bind 4 then return .continue
        let arguments := expression.getAppArgs
        let source ← Simp.simp arguments[2]!
        let rebuilt := mkAppN expression.getAppFn (arguments.set! 2 source.expr)
        let proof? ← match source.proof? with
          | none => pure none
          | some proof =>
            withLocalDeclD `action (← inferType arguments[2]!) fun action => do
              let context ← mkLambdaFVars #[action]
                (mkAppN expression.getAppFn (arguments.set! 2 action))
              return some (← mkCongrArg context proof)
        let result : Simp.Result := { expr := rebuilt, proof? }
        if source.expr.isAppOfArity ``Aeneas.Std.Result.ok 2 then
          let proof ← mkAppM ``Aeneas.Std.bind_ok #[source.expr.appArg!, arguments[3]!]
          let next := (← inferType proof).appArg!
          return ← Simp.mkEqTransResultStep result (.visit { expr := next, proof? := some proof })
        -- An unfinished source must not expose its continuation.
        return .done result
      let projection : Simp.Simproc := fun expression => do
        let expression ← instantiateMVars expression
        -- Preserve continuations until their arguments are supplied.
        if expression.isLambda then return .done { expr := expression }
        if expression.isAppOf ``Slice.val then return ← closedUnfold expression
        if expression.hasFVar || expression.hasMVar || expression.hasLooseBVars then
          return .continue
        if expression.isAppOf ``Aeneas.Std.uncurry then
          return ← closedUnfold expression
        let resourceStructure := fun structureName =>
          structureName == ``Prod ||
          structureName == ``fang_fof_core.Cnf ||
          structureName == ``fang_fof_core.Limits ||
          structureName == ``fang_fof_core.Work ||
          structureName == ``fang_fof_core.Statistics
        if let .proj structureName _ _ := expression then
          if resourceStructure structureName then
            if let some reduced ← withTransparency .default <| reduceProj? expression then
              return .visit { expr := reduced }
        if let some reduced ← withTransparency .default <|
            reduceProjOf? expression resourceStructure then
          return .visit { expr := reduced }
        match ← withTransparency .default <| reduceMatcher? expression with
        | .reduced reduced => return .visit { expr := reduced }
        | _ => return .continue
      let boundedClosed : Simp.Simproc := fun expression => do
        if expression.isAppOf ``Slice.val then return ← closedUnfold expression
        if (← unfolded.get) >= 8 then return .continue
        let step ← closedUnfold expression
        match step with
        | .continue none => pure ()
        | _ =>
          unfolded.modify (· + 1)
          trace[FangEprNaming.calls] "expanded {expression.getAppFn.constName?}"
          reportProgress s!"naming expanded {expression.getAppFn.constName?}"
        return step
      let methods := { defaults with
        pre := Simp.andThen sequentialBind
          (Simp.andThen projection
            (Simp.andThen defaults.pre (Simp.andThen closedCondition boundedClosed))) }
      let (result, _) ← Simp.main target ctx (methods := methods)
      if result.expr.isTrue then
        match result.proof? with
        | some proof => goal.assign (← mkOfEqTrue proof)
        | none => goal.assign (mkConst ``True.intro)
        replaceMainGoal []
      else
        replaceMainGoal [← applySimpResultToTarget goal target result]

elab "generated_epr_naming" : tactic => do
  let mut failedPhases : Nat := 0
  let mut lastPrimitiveError : Option Exception := none
  for phase in [:512] do
    if (← getGoals).isEmpty then return
    reportProgress s!"naming phase {phase}"
    let saved ← saveState
    let before ← instantiateMVars (← (← getMainGoal).getType)
    let mut primitiveError : Option Exception := none
    try
      Lean.Elab.Term.withoutErrToSorry <| withoutRecover <|
        evalTactic (← `(tactic| reduce_epr_naming_primitives))
    catch error =>
      saved.restore
      primitiveError := some error
      failedPhases := failedPhases + 1
      lastPrimitiveError := some error
    if (← getGoals).isEmpty then return
    let after ← instantiateMVars (← (← getMainGoal).getType)
    trace[FangEprNaming.calls] "phase {phase}; changed={after != before}"
    reportProgress s!"naming primitive finished {phase}; changed={after != before}"
    let reduced ← saveState
    reportProgress s!"naming reflexivity begin {phase}"
    try
      Lean.Elab.Term.withoutErrToSorry <| withoutRecover <|
        evalTactic (← `(tactic| first | rfl | (apply UScalar.eq_of_val_eq; rfl)))
    catch _ => reduced.restore
    reportProgress s!"naming reflexivity finished {phase}"
    if (← getGoals).isEmpty then return
    if after != before then continue
    try
      reportProgress s!"naming closed fallback begin {phase}"
      evalTactic (← `(tactic| closed_epr_naming_step))
      reportProgress s!"naming closed fallback finished {phase}"
    catch error =>
      match primitiveError with
      | some previous => throwError "Naming primitive reduction failed:\n{previous.toMessageData}\nFinal step failed:\n{error.toMessageData}"
      | none => throw error
  let target ← getMainTarget
  if let some (_, left, _) := target.eq? then
    logInfo m!"Residual left head={left.getAppFn.constName?}, arguments={left.getAppNumArgs}"
  logInfo m!"Failed primitive phases: {failedPhases} / 512"
  if let some previous := lastPrimitiveError then
    logInfo m!"Last primitive failure:\n{previous.toMessageData}"
  if let some branch := target.find? (fun expression =>
      expression.isAppOf ``core.result.Result.Insts.CoreOpsTry.branch) then
    logInfo m!"Residual branch free={branch.hasFVar}, meta={branch.hasMVar}, loose={branch.hasLooseBVars}, arguments={branch.getAppNumArgs}"
    if !(branch.hasFVar || branch.hasMVar || branch.hasLooseBVars) then
      let context ← Simp.mkContext (congrTheorems := (← getSimpCongrTheorems))
        (config := { Simp.neutralConfig with letToHave := true })
      let (result, _) ← Simp.main branch context (methods := { pre := closedUnfold })
      logInfo m!"Isolated branch changed={result.expr != branch}\n{result.expr}"
  if let some condition := target.find? (fun expression => expression.isAppOf ``ite) then
    let proposition := condition.getAppArgs[1]!
    logInfo m!"Residual condition head={proposition.getAppFn.constName?}, free={proposition.hasFVar}, meta={proposition.hasMVar}, loose={proposition.hasLooseBVars}\n{proposition}"
    if !(proposition.hasFVar || proposition.hasMVar || proposition.hasLooseBVars) then
      for side in [proposition, mkApp (mkConst ``Not) proposition] do
        let saved ← saveState
        let mut diagnostic := m!"Isolated condition discharged: {side}"
        try
          let probe ← mkFreshExprSyntheticOpaqueMVar side
          replaceMainGoal [probe.mvarId!]
          Lean.Elab.Term.withoutErrToSorry <| withoutRecover <|
            evalTactic (← `(tactic| kernel_scalar))
          if !(← getGoals).isEmpty then
            diagnostic := m!"Isolated condition left goals: {side}"
        catch error =>
          diagnostic := m!"Isolated condition failure: {error.toMessageData}"
        saved.restore
        logInfo diagnostic
  if let some length := target.find? (fun expression => expression.isAppOf ``List.length) then
    let value := length.getAppArgs.back!
    logInfo m!"Residual length head={value.getAppFn.constName?}, free={value.hasFVar}, meta={value.hasMVar}, loose={value.hasLooseBVars}\n{value}"
    if value.getAppNumArgs > 0 then
      let slice := value.getAppArgs.back!
      logInfo m!"Residual slice head={slice.getAppFn.constName?}, annotatedHead={slice.getAppFn'.constName?}, arguments={slice.getAppNumArgs}"
  throwError "Generated naming call-step budget exhausted\n{target}"

end FangEprNamingGenerator
