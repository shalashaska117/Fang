/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license. -/
import InfiniteCertificate
import ModelEntries

namespace Fang.TptpCandidate.FullFof.Infinite
open FullFof.Model (ModelError bind_ok mapError_ok readRoles readRoles_expanded roleStatements)

def readModel (task : Task) (certificate : String) (formulas : List Formula) : Except ModelError Model :=
  (readCertificate task certificate formulas).mapError .certificate

def checkAll (model : Model) (formulas : List Formula) : Except ModelError Unit :=
  if formulas.all (check model) then .ok () else .error (.rejected (.statement 0))

theorem checkAll_sound {model : Model} {formulas : List Formula}
    (accepted : checkAll model formulas = .ok ()) :
    ∀ formula ∈ formulas, ∀ valuation, formula.Holds model.interpretation valuation := by
  unfold checkAll at accepted
  split at accepted
  · rename_i checked
    intro formula member
    exact check_sound model formula (List.all_eq_true.mp checked formula member)
  · cases accepted

def separated (model : Model) (names : List String) : Bool :=
  names.all fun left => names.all fun right =>
    left == right || model.interpretation.function left [] != model.interpretation.function right []

theorem separated_iff (model : Model) (names : List String) :
    separated model names = true ↔ ∀ left ∈ names, ∀ right ∈ names, left ≠ right →
      model.interpretation.function left [] ≠ model.interpretation.function right [] := by
  simp only [separated, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · intro accepted left leftMember right rightMember different
    rcases accepted left leftMember right rightMember with same | apart
    · exact absurd same different
    · exact apart
  · intro apart left leftMember right rightMember
    by_cases same : left = right
    · exact Or.inl same
    · exact Or.inr (apart left leftMember right rightMember same)

def acceptsSingle (declarationLimit : Nat) (bytes : List UInt8) (maximumBytes : Nat)
    (certificate : String) : Except ModelError Unit := do
  let values ← (Integration.decodeBytesLimited declarationLimit bytes maximumBytes).mapError .input
  let model ← readModel .single certificate (source values)
  checkAll model (source values)

theorem acceptsSingle_satisfiable {declarationLimit : Nat} {bytes : List UInt8}
    {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsSingle declarationLimit bytes maximumBytes certificate = .ok ()) :
    CnfBoolean.BytesSatisfiable bytes maximumBytes := by
  obtain ⟨values, decoded, rest⟩ := bind_ok accepted
  obtain ⟨model, _, checked⟩ := bind_ok rest
  have parsed := mapError_ok decoded
  rw [Integration.decodeBytesLimited_eq] at parsed
  exact (Integration.decodeUpTo_bytes_satisfiable parsed).mpr ⟨Nat, inferInstance,
    model.interpretation, checkAll_sound checked⟩

def acceptsBundle (frame : Coverage.FramerLimit.Frame) (files : List (Coverage.Key × List UInt8))
    (maximumBytes : Nat) (certificate : String) : Except ModelError Unit :=
  match frame files maximumBytes with
  | .error problem => .error (.input problem)
  | .ok bundle =>
    match Coverage.expand bundle Coverage.BundleV8.bundleFuel with
    | .error problem => .error (.expand problem)
    | .ok items =>
      if Coverage.FramerV2.wellShaped bundle Coverage.BundleV8.bundleFuel then do
        let model ← readModel .bundle certificate (source (Coverage.declarationsOf bundle items))
        let _ ← checkAll model (source (Coverage.declarationsOf bundle items))
        if separated model (Coverage.FramerV2.objectNames (Coverage.declarationsOf bundle items)) then pure ()
        else .error .objects
      else .error .shape

theorem acceptsBundle_satisfiable {frame : Coverage.FramerLimit.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsBundle frame files maximumBytes certificate = .ok ()) :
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
        obtain ⟨model, _, rest⟩ := bind_ok accepted
        obtain ⟨_, checked, final⟩ := bind_ok rest
        split at final
        · rename_i apart
          exact ⟨bundle, items, framed, shaped, expanded, Nat, inferInstance, model.interpretation,
            checkAll_sound checked, (separated_iff model _).mp apart⟩
        · cases final
      · cases accepted

def acceptsInputs (frame : Roles.Bundle.V3.Frame) (files : List (Coverage.Key × List UInt8))
    (maximumBytes : Nat) (certificate : String) : Except ModelError Unit := do
  let read ← readRoles frame files maximumBytes
  if (Roles.Bundle.goalItems read.1 read.2).isEmpty then do
    let model ← readModel .inputs certificate (roleStatements read.1 read.2)
    let _ ← checkAll model ((Roles.positiveInputs (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
      Roles.Declaration.original)
    if separated model (Roles.Bundle.V2.objectsOf read.1 read.2) then pure () else .error .objects
  else .error .goalsPresent

theorem acceptsInputs_satisfiable {frame : Roles.Bundle.V3.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsInputs frame files maximumBytes certificate = .ok ()) :
    Roles.Bundle.V3.ByteInputsSatisfiable frame files maximumBytes Roles.Bundle.bundleFuel := by
  obtain ⟨read, readRun, rest⟩ := bind_ok accepted
  have expanded := readRoles_expanded readRun
  split at rest
  · rename_i empty
    obtain ⟨model, _, rest⟩ := bind_ok rest
    obtain ⟨_, checked, final⟩ := bind_ok rest
    split at final
    · rename_i apart
      refine ⟨read.1, read.2, expanded, List.isEmpty_iff.mp empty, Nat, inferInstance,
        model.interpretation, (separated_iff model _).mp apart, ?_⟩
      intro declaration member
      exact checkAll_sound checked declaration.original (List.mem_map_of_mem member)
    · cases final
  · cases rest

def acceptsGoal (frame : Roles.Bundle.V3.Frame) (files : List (Coverage.Key × List UInt8))
    (maximumBytes index : Nat) (certificate : String) : Except ModelError Coverage.Item := do
  let read ← readRoles frame files maximumBytes
  match (Roles.Bundle.goalItems read.1 read.2)[index]? with
  | none => .error .noGoal
  | some pair => do
    let model ← readModel (.goal pair.1.1 pair.1.2) certificate (roleStatements read.1 read.2)
    let _ ← checkAll model ((Roles.premises (Roles.Bytes.source (Roles.Bundle.entriesOf read.1 read.2))).map
      Roles.Declaration.original)
    if counterexample model pair.2.original.body.formula then
      if separated model (Roles.Bundle.V2.objectsOf read.1 read.2) then pure pair.1 else .error .objects
    else .error .goalHolds

theorem acceptsGoal_countermodel {frame : Roles.Bundle.V3.Frame}
    {files : List (Coverage.Key × List UInt8)} {maximumBytes index : Nat} {certificate : String}
    {item : Coverage.Item}
    (accepted : acceptsGoal frame files maximumBytes index certificate = .ok item) :
    Roles.Bundle.V3.GoalCountermodel frame files maximumBytes Roles.Bundle.bundleFuel item := by
  obtain ⟨read, readRun, rest⟩ := bind_ok accepted
  have expanded := readRoles_expanded readRun
  split at rest
  · cases rest
  · rename_i pair selected
    obtain ⟨model, _, rest⟩ := bind_ok rest
    obtain ⟨_, checked, final⟩ := bind_ok rest
    split at final
    · rename_i fails
      split at final
      · rename_i apart
        cases final
        refine ⟨read.1, read.2, pair.2, expanded, List.mem_of_getElem? selected, Nat, inferInstance,
          model.interpretation, (separated_iff model _).mp apart, ?_, ?_⟩
        · intro declaration member
          exact checkAll_sound checked declaration.original (List.mem_map_of_mem member)
        · intro holds
          exact counterexample_sound model _ fails (holds (fun _ => 0))
      · cases final
    · cases final

theorem acceptsBundleLimited_satisfiable {files : List (Coverage.Key × List UInt8)}
    {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsBundle Coverage.BundleLimit.limited files maximumBytes certificate = .ok ()) :
    Coverage.FramerLimit.ByteBundleSatisfiable Coverage.BundleLimit.limitedSpecification files maximumBytes
      Coverage.BundleV8.bundleFuel := by
  rw [Coverage.BundleLimit.limited_eq] at accepted
  exact acceptsBundle_satisfiable accepted

theorem acceptsInputsLimited_satisfiable {files : List (Coverage.Key × List UInt8)}
    {maximumBytes : Nat} {certificate : String}
    (accepted : acceptsInputs Roles.Bundle.V3.limited files maximumBytes certificate = .ok ()) :
    Roles.Bundle.V3.ByteInputsSatisfiable Roles.Bundle.V3.limitedSpecification files maximumBytes
      Roles.Bundle.bundleFuel := by
  rw [Roles.Bundle.V3.limited_eq] at accepted
  exact acceptsInputs_satisfiable accepted

theorem acceptsGoalLimited_countermodel {files : List (Coverage.Key × List UInt8)}
    {maximumBytes index : Nat} {certificate : String} {item : Coverage.Item}
    (accepted : acceptsGoal Roles.Bundle.V3.limited files maximumBytes index certificate = .ok item) :
    Roles.Bundle.V3.GoalCountermodel Roles.Bundle.V3.limitedSpecification files maximumBytes
      Roles.Bundle.bundleFuel item := by
  rw [Roles.Bundle.V3.limited_eq] at accepted
  exact acceptsGoal_countermodel accepted

end Fang.TptpCandidate.FullFof.Infinite
