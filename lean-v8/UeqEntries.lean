/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Completion-certificate acceptance on the four model paths, over the same decoders and framers as the
   infinite-model endpoints. Each endpoint concludes the existing positive meaning of its path for the original
   bytes, with the normal-form model of the certified rule list. Inputs with distinct objects are refused. -/
import UeqCheck
import ModelEntries

namespace Fang.Ueq

open Fang.TptpCandidate
open Fang.TptpCandidate.FullFof
open FullFof.Model (ModelError bind_ok mapError_ok readRoles readRoles_expanded)

inductive UeqError where
  | input : ModelError → UeqError
  | certificate : CertificateError → UeqError
  | failure : Failure → UeqError
  | objects

def acceptsSingle (declarationLimit : Nat) (bytes : List UInt8) (maximumBytes : Nat) (certificate : String) :
    Except UeqError Nat := do
  let values ← (Integration.decodeBytesLimited declarationLimit bytes maximumBytes).mapError
    fun e => .input (.input e)
  let cert ← (readCertificate .single certificate).mapError .certificate
  (check cert (source values) none).mapError .failure

theorem acceptsSingle_satisfiable {declarationLimit : Nat} {bytes : List UInt8} {maximumBytes : Nat}
    {certificate : String} {work : Nat}
    (accepted : acceptsSingle declarationLimit bytes maximumBytes certificate = .ok work) :
    CnfBoolean.BytesSatisfiable bytes maximumBytes := by
  obtain ⟨values, decoded, rest⟩ := bind_ok accepted
  obtain ⟨cert, _, checked⟩ := bind_ok rest
  have parsed := mapError_ok decoded
  rw [Integration.decodeBytesLimited_eq] at parsed
  obtain ⟨c, holds, _⟩ := check_sound (mapError_ok checked)
  exact (Integration.decodeUpTo_bytes_satisfiable parsed).mpr
    ⟨Domain cert.rules, domain_nonempty c, model c, holds⟩

theorem separated_nil {D : Type} (M : Source.Interpretation D) {names : List String} (empty : names.isEmpty = true) :
    Coverage.FramerV2.NamedSeparated M names := by
  rw [List.isEmpty_iff.mp empty]
  intro left member
  cases member

def acceptsBundle (frame : Coverage.FramerLimit.Frame) (files : List (Coverage.Key × List UInt8))
    (maximumBytes : Nat) (certificate : String) : Except UeqError Nat :=
  match frame files maximumBytes with
  | .error problem => .error (.input (.input problem))
  | .ok bundle =>
    match Coverage.expand bundle Coverage.BundleV8.bundleFuel with
    | .error problem => .error (.input (.expand problem))
    | .ok items =>
      if Coverage.FramerV2.wellShaped bundle Coverage.BundleV8.bundleFuel then
        if (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)).isEmpty then
          match readCertificate .bundle certificate with
          | .error e => .error (.certificate e)
          | .ok cert => (check cert (source (Coverage.declarationsOf bundle items)) none).mapError .failure
        else .error .objects
      else .error (.input .shape)

theorem acceptsBundle_satisfiable {frame : Coverage.FramerLimit.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    {work : Nat} (accepted : acceptsBundle frame files maximumBytes certificate = .ok work) :
    Coverage.FramerLimit.ByteBundleSatisfiable frame files maximumBytes Coverage.BundleV8.bundleFuel := by
  unfold acceptsBundle at accepted
  split at accepted
  · cases accepted
  · rename_i bundle framed
    split at accepted
    · cases accepted
    · rename_i items expanded
      split at accepted
      · rename_i shaped
        split at accepted
        · rename_i empty
          split at accepted
          · cases accepted
          · rename_i cert _
            obtain ⟨c, holds, _⟩ := check_sound (mapError_ok accepted)
            exact ⟨bundle, items, framed, shaped, expanded, Domain cert.rules, domain_nonempty c, model c,
              holds, separated_nil _ empty⟩
        · cases accepted
      · cases accepted

def acceptsInputs (frame : Roles.Bundle.V3.Frame) (files : List (Coverage.Key × List UInt8))
    (maximumBytes : Nat) (certificate : String) : Except UeqError Nat := do
  let read ← (readRoles frame files maximumBytes).mapError .input
  if (Roles.Bundle.goalItems read.1 read.2).isEmpty then
    if (Roles.Bundle.V2.objectsOf read.1 read.2).isEmpty then do
      let cert ← (readCertificate .inputs certificate).mapError .certificate
      (check cert ((Roles.positiveInputs (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
        Roles.Declaration.original) none).mapError .failure
    else .error .objects
  else .error (.input .goalsPresent)

theorem acceptsInputs_satisfiable {frame : Roles.Bundle.V3.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    {work : Nat} (accepted : acceptsInputs frame files maximumBytes certificate = .ok work) :
    Roles.Bundle.V3.ByteInputsSatisfiable frame files maximumBytes Roles.Bundle.bundleFuel := by
  obtain ⟨read, readRun, rest⟩ := bind_ok accepted
  have expanded := readRoles_expanded (mapError_ok readRun)
  split at rest
  · rename_i noGoals
    split at rest
    · rename_i empty
      obtain ⟨cert, _, checked⟩ := bind_ok rest
      obtain ⟨c, holds, _⟩ := check_sound (mapError_ok checked)
      refine ⟨read.1, read.2, expanded, List.isEmpty_iff.mp noGoals, Domain cert.rules, domain_nonempty c,
        model c, separated_nil _ empty, ?_⟩
      intro declaration member
      exact holds declaration.original (List.mem_map_of_mem member)
    · cases rest
  · cases rest

def acceptsGoal (frame : Roles.Bundle.V3.Frame) (files : List (Coverage.Key × List UInt8))
    (maximumBytes index : Nat) (certificate : String) : Except UeqError (Coverage.Item × Nat) := do
  let read ← (readRoles frame files maximumBytes).mapError .input
  match (Roles.Bundle.goalItems read.1 read.2)[index]? with
  | none => .error (.input .noGoal)
  | some pair =>
    if (Roles.Bundle.V2.objectsOf read.1 read.2).isEmpty then do
      let cert ← (readCertificate (.goal pair.1.1 pair.1.2) certificate).mapError .certificate
      let work ← (check cert ((Roles.premises (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
        Roles.Declaration.original) (some pair.2.original.body.formula)).mapError .failure
      pure (pair.1, work)
    else .error .objects

theorem acceptsGoal_countermodel {frame : Roles.Bundle.V3.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String}
    {item : Coverage.Item} {work : Nat}
    (accepted : acceptsGoal frame files maximumBytes index certificate = .ok (item, work)) :
    Roles.Bundle.V3.GoalCountermodel frame files maximumBytes Roles.Bundle.bundleFuel item := by
  obtain ⟨read, readRun, rest⟩ := bind_ok accepted
  have expanded := readRoles_expanded (mapError_ok readRun)
  split at rest
  · cases rest
  · rename_i pair selected
    split at rest
    · rename_i empty
      obtain ⟨cert, _, rest⟩ := bind_ok rest
      obtain ⟨_, checked, final⟩ := bind_ok rest
      cases final
      obtain ⟨c, holds, fails⟩ := check_sound (mapError_ok checked)
      refine ⟨read.1, read.2, pair.2, expanded, List.mem_of_getElem? selected, Domain cert.rules,
        domain_nonempty c, model c, separated_nil _ empty, ?_, fails _ rfl⟩
      intro declaration member
      exact holds declaration.original (List.mem_map_of_mem member)
    · cases rest

theorem acceptsBundleLimited_satisfiable {files : List (Coverage.Key × List UInt8)}
    {maximumBytes : Nat} {certificate : String}
    {work : Nat} (accepted : acceptsBundle Coverage.BundleLimit.limited files maximumBytes certificate = .ok work) :
    Coverage.FramerLimit.ByteBundleSatisfiable Coverage.BundleLimit.limitedSpecification files maximumBytes
      Coverage.BundleV8.bundleFuel := by
  rw [Coverage.BundleLimit.limited_eq] at accepted
  exact acceptsBundle_satisfiable accepted

theorem acceptsInputsLimited_satisfiable {files : List (Coverage.Key × List UInt8)}
    {maximumBytes : Nat} {certificate : String}
    {work : Nat} (accepted : acceptsInputs Roles.Bundle.V3.limited files maximumBytes certificate = .ok work) :
    Roles.Bundle.V3.ByteInputsSatisfiable Roles.Bundle.V3.limitedSpecification files maximumBytes
      Roles.Bundle.bundleFuel := by
  rw [Roles.Bundle.V3.limited_eq] at accepted
  exact acceptsInputs_satisfiable accepted

theorem acceptsGoalLimited_countermodel {files : List (Coverage.Key × List UInt8)}
    {maximumBytes index : Nat} {certificate : String} {item : Coverage.Item} {work : Nat}
    (accepted : acceptsGoal Roles.Bundle.V3.limited files maximumBytes index certificate = .ok (item, work)) :
    Roles.Bundle.V3.GoalCountermodel Roles.Bundle.V3.limitedSpecification files maximumBytes
      Roles.Bundle.bundleFuel item := by
  rw [Roles.Bundle.V3.limited_eq] at accepted
  exact acceptsGoal_countermodel accepted

end Fang.Ueq
