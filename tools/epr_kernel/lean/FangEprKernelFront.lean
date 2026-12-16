import EprBundle
import NativeLimits

namespace FangEprKernelFront
open Aeneas Aeneas.Std
open Fang.TptpCandidate
open FullFof Roles Roles.Numeric Roles.Bundle Roles.Bundle.V3 Roles.Bundle.V3.Depth
set_option autoImplicit false

structure Inputs where
  input : SignedInput
  task : List SignedNumeric

structure Goal extends Inputs where
  item : Coverage.Item

def inputs (frame : Frame) (files : List (Coverage.Key × List UInt8)) (maximumBytes : Nat) :
    Except Named.TaskError Inputs := do
  let read ← (readBundle frame files maximumBytes).mapError .read
  if (goalItems read.bundle read.items).isEmpty then
    pure ⟨read.input, inputsTask read.input ++ V2.distinctItems read.input read.bundle read.items⟩
  else .error .goalsPresent

def goal (frame : Frame) (files : List (Coverage.Key × List UInt8)) (maximumBytes index : Nat) :
    Except Named.TaskError Goal := do
  let read ← (readBundle frame files maximumBytes).mapError .read
  let some (before, selected, after) := (Signed.goalSplits read.input)[index]? | .error .noGoal
  let some (item, _) := (goalItems read.bundle read.items)[index]? | .error .noGoal
  let some task := goalTask before selected after | .error .cnfGoal
  pure ⟨⟨read.input, task ++ V2.distinctItems read.input read.bundle read.items⟩, item⟩

theorem inputs_factor (frame : Frame) (files : List (Coverage.Key × List UInt8)) (maximumBytes : Nat)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) :
    Named.prepareInputs frame files maximumBytes limits threshold maximumPredicates maximumLiterals =
      (do
        let front ← inputs frame files maximumBytes
        (Signed.replayNamedTask front.input front.task limits threshold maximumPredicates maximumLiterals).mapError Named.TaskError.replay) := by
  simp only [Named.prepareInputs, inputs, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  repeat' first | rfl | split

theorem goal_factor (frame : Frame) (files : List (Coverage.Key × List UInt8)) (maximumBytes index : Nat)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) :
    Named.prepareGoal frame files maximumBytes index limits threshold maximumPredicates maximumLiterals =
      (do
        let front ← goal frame files maximumBytes index
        let replay ← (Signed.replayNamedTask front.input front.task limits threshold maximumPredicates maximumLiterals).mapError Named.TaskError.replay
        pure (⟨front.item, replay⟩ : BundleGoalPrepared)) := by
  simp only [Named.prepareGoal, goal, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  repeat' first | rfl | split
  all_goals simp_all
  all_goals subst_vars
  all_goals simp_all

def emptyInput : SignedInput := ⟨[], [], []⟩
def emptyInputs : Inputs := ⟨emptyInput, []⟩
def emptyGoal : Goal := ⟨emptyInputs, (0, 0)⟩

structure Observation where
  task : List SignedNumeric
  functions : List Nat
  predicates : List Nat
  item : Option Coverage.Item

def observeInputs (front : Inputs) : Observation :=
  ⟨front.task, front.input.functions.map Prod.snd, front.input.predicates.map Prod.snd, none⟩

def observeGoal (front : Goal) : Observation :=
  ⟨front.task, front.input.functions.map Prod.snd, front.input.predicates.map Prod.snd, some front.item⟩

theorem getD_success {ε α : Type} (result : Except ε α) (fallback : α)
    (success : result.isOk = true) : result = .ok (result.toOption.getD fallback) := by
  cases result <;> simp_all [Except.isOk, Except.toBool, Except.toOption]

theorem observed_getD {ε α β : Type} (result : Except ε α) (fallback : α)
    (project : α → β) (observed : β) (checked : result.map project = .ok observed) :
    result = .ok (result.toOption.getD fallback) ∧ project (result.toOption.getD fallback) = observed := by
  cases result with
  | error error => cases checked
  | ok value => exact ⟨rfl, Except.ok.inj checked⟩

#print axioms inputs_factor
#print axioms goal_factor
#print axioms getD_success
#print axioms observed_getD
end FangEprKernelFront
