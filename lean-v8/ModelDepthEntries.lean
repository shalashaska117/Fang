/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The V3 model entries of `ModelJoinEntries` with the formula height as a parameter, read by the decoders the signed
   checkers use at `Fang.NativeLimits.formulaDepthLimit`: `--single` decodes with `Integration.decodeBytesLimitedD`,
   and `--inputs` and `--goal N` take the role frame `Roles.Bundle.V3.Depth.frameBundleHashed`, whose list
   specification is `Depth.frameBundle`. The certificate reading, the checks and the budget are those of the V3 entries.
   The single entry proves the statement of `acceptsSingleV3_satisfiable` for every height; the role entries prove the
   meanings of `ModelMeanings` for the height's specification frame, as the V3 entries do for `limitedSpecification`.
   At height 64 every entry is the V3 entry. -/
import ModelJoinEntries
import ExpandedLimitDecoderDepth
import RoleFramerDepth

namespace Fang.TptpCandidate.FullFof.Model.Fast

open Fang.TptpCandidate.FullFof.Model

/-! Single file. -/

/-- `acceptsSingleV3` with the input decoded at height `maxDepth`. -/
def acceptsSingleD (limits : Limits) (work : Nat) (declarationLimit maxDepth : Nat) (bytes : List UInt8)
    (maximumBytes : Nat) (certificate : String) : Except ModelError Unit := do
  let values ← (Integration.decodeBytesLimitedD declarationLimit maxDepth bytes maximumBytes).mapError .input
  let model ← readModelJ limits certificate (source values)
  plan limits work model (oldBound model.base (source values)) (fun fuel => singleJoin fuel model (source values))
    (fun fuel => singleOld fuel model.base (source values))

theorem acceptsSingleD_holds {limits : Limits} {work : Nat} {declarationLimit maxDepth : Nat} {bytes : List UInt8}
    {maximumBytes : Nat} {certificate : String} {values : List Declaration} {model : CModel}
    (accepted : acceptsSingleD limits work declarationLimit maxDepth bytes maximumBytes certificate = .ok ())
    (decoded : Integration.decodeBytesLimitedD declarationLimit maxDepth bytes maximumBytes = .ok values)
    (read : readModelJ limits certificate (source values) = .ok model) :
    ∀ formula ∈ source values, ∀ valuation, formula.Holds model.lookup.interpretation valuation := by
  unfold acceptsSingleD at accepted
  obtain ⟨found, decodedRun, rest⟩ := bind_ok accepted
  have decodedOk := mapError_ok decodedRun
  rw [decoded] at decodedOk
  cases decodedOk
  obtain ⟨found, readRun, rest⟩ := bind_ok rest
  rw [read] at readRun
  cases readRun
  exact plan_sound (P := fun interpretation => ∀ formula ∈ source values, ∀ valuation,
      formula.Holds interpretation valuation)
    (fun _ fastOk => singleJoin_holds fastOk) (fun _ oldOk => singleOld_holds oldOk) rest

/-- Acceptance at any height proves that the original bytes have a model. -/
theorem acceptsSingleD_satisfiable {limits : Limits} {work : Nat} {declarationLimit maxDepth : Nat}
    {bytes : List UInt8} {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsSingleD limits work declarationLimit maxDepth bytes maximumBytes certificate = .ok ()) :
    CnfBoolean.BytesSatisfiable bytes maximumBytes := by
  have run := accepted
  unfold acceptsSingleD at run
  obtain ⟨values, decoded, rest⟩ := bind_ok run
  obtain ⟨model, read, _⟩ := bind_ok rest
  have parsed := mapError_ok decoded
  have holds := acceptsSingleD_holds accepted parsed read
  rw [Integration.decodeBytesLimitedD_eq] at parsed
  exact (Integration.decodeUpToD_bytes_satisfiable parsed).mpr
    ⟨model.lookup.Element, inferInstance, model.lookup.interpretation, holds⟩

theorem decodeBytesLimitedD_at_64 (limit : Nat) :
    Integration.decodeBytesLimitedD limit 64 = Integration.decodeBytesLimited limit := by
  funext input maximumBytes
  rw [Integration.decodeBytesLimitedD_eq, Integration.decodeBytesUpToD_accepted,
    Integration.decodeBytesLimited_eq]

/-- At height 64 the entry is `acceptsSingleV3`. -/
theorem acceptsSingleD_accepted (limits : Limits) (work declarationLimit : Nat) :
    acceptsSingleD limits work declarationLimit 64 = acceptsSingleV3 limits work declarationLimit := by
  funext bytes maximumBytes certificate
  unfold acceptsSingleD acceptsSingleV3
  rw [decodeBytesLimitedD_at_64]

/-! Role bundles: the V3 entries are generic in the frame; these are their meanings for the height frames. -/

/-- The role frame at height `maxDepth`. -/
def depthFrame (declarationLimit maxDepth : Nat) : Roles.Bundle.V3.Frame :=
  Roles.Bundle.V3.Depth.frameBundleHashed declarationLimit maxDepth

/-- Its list specification. -/
def depthSpecification (declarationLimit maxDepth : Nat) : Roles.Bundle.V3.Frame :=
  Roles.Bundle.V3.Depth.frameBundle declarationLimit maxDepth Roles.Bundle.V2.gated

theorem depthFrame_eq (declarationLimit maxDepth : Nat) :
    depthFrame declarationLimit maxDepth = depthSpecification declarationLimit maxDepth :=
  Roles.Bundle.V3.Depth.frameBundleHashed_eq declarationLimit maxDepth

theorem depthSpecification_sound (declarationLimit maxDepth : Nat) :
    Roles.Bundle.V3.Depth.FrameSound (depthSpecification declarationLimit maxDepth) :=
  Roles.Bundle.V3.Depth.frameBundle_sound declarationLimit maxDepth _

/-- At height 64 the frame is the V3 frame of the same declaration limit. -/
theorem depthFrame_accepted (declarationLimit : Nat) :
    depthFrame declarationLimit 64 = Roles.Bundle.V3.frameBundleHashed declarationLimit :=
  Roles.Bundle.V3.Depth.frameBundleHashed_accepted declarationLimit

theorem acceptsInputsD_satisfiable {limits : Limits} {work : Nat} {declarationLimit maxDepth : Nat}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsInputsV3 limits work (depthFrame declarationLimit maxDepth) files maximumBytes certificate =
      .ok ()) :
    Roles.Bundle.V3.ByteInputsSatisfiable (depthSpecification declarationLimit maxDepth) files maximumBytes
      Roles.Bundle.bundleFuel := by
  rw [← depthFrame_eq]
  have run := accepted
  unfold acceptsInputsV3 at run
  obtain ⟨read, readRun, rest⟩ := bind_ok run
  have expanded := readRoles_expanded readRun
  split at rest
  · rename_i empty
    obtain ⟨model, modelRun, _⟩ := bind_ok rest
    obtain ⟨holds, apart⟩ := acceptsInputsV3_holds accepted readRun modelRun
    refine ⟨read.1, read.2, expanded, List.isEmpty_iff.mp empty, model.lookup.Element, inferInstance,
      model.lookup.interpretation, apart, ?_⟩
    intro declaration member
    exact holds declaration.original (List.mem_map_of_mem member)
  · cases rest

theorem acceptsGoalD_countermodel {limits : Limits} {work : Nat} {declarationLimit maxDepth : Nat}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String}
    {item : Coverage.Item}
    (accepted : acceptsGoalV3 limits work (depthFrame declarationLimit maxDepth) files maximumBytes index
      certificate = .ok item) :
    Roles.Bundle.V3.GoalCountermodel (depthSpecification declarationLimit maxDepth) files maximumBytes
      Roles.Bundle.bundleFuel item := by
  rw [← depthFrame_eq]
  have run := accepted
  unfold acceptsGoalV3 at run
  obtain ⟨read, readRun, rest⟩ := bind_ok run
  have expanded := readRoles_expanded readRun
  split at rest
  · cases rest
  · rename_i pair selected
    obtain ⟨model, modelRun, _⟩ := bind_ok rest
    obtain ⟨same, holds, apart, refuted⟩ := acceptsGoalV3_holds accepted readRun selected modelRun
    subst same
    refine ⟨read.1, read.2, pair.2, expanded, List.mem_of_getElem? selected, model.lookup.Element, inferInstance,
      model.lookup.interpretation, apart, ?_, refuted⟩
    intro declaration member
    exact holds declaration.original (List.mem_map_of_mem member)

/-- The SZS CounterSatisfiable statement from one accepted countermodel at any height. -/
theorem acceptsGoalD_counterSatisfiable {limits : Limits} {work : Nat} {declarationLimit maxDepth : Nat}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String}
    {item : Coverage.Item}
    (accepted : acceptsGoalV3 limits work (depthFrame declarationLimit maxDepth) files maximumBytes index
      certificate = .ok item) :
    Roles.Bundle.V3.ByteCounterSatisfiable (depthSpecification declarationLimit maxDepth) files maximumBytes
      Roles.Bundle.bundleFuel :=
  ⟨item, acceptsGoalD_countermodel accepted⟩

end Fang.TptpCandidate.FullFof.Model.Fast
