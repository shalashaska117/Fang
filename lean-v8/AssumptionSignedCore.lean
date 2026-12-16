/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   The signed checker with the `assumption` frame. `checkWith` and `goalsWith` are
   `FangSignedBundleNativeV6.check` and `goals` with the frame as a parameter, equal to them by
   `rfl` at the version-6 frame. The new checker runs them at `frameBundleHashedA`. When the
   tokenized input contains no `assumption` token in a role position, `AssumptionCompatibility`
   proves that the complete result, including errors, equals the version-6 result. Every
   acceptance carries the version-6 meaning stated over the specification frame `frameBundleA`,
   in which that role is a premise. -/
import SignedBundleNativeV6Core
import AssumptionRoleFrame

open Aeneas Aeneas.Std

namespace FangSignedAssumption
open FangSignedBundleNativeV6 (Task splitPremises byteLimit limits maximumPredicates maximumLiterals errorMessage
  citedMessage readErrorMessage readFiles readText readMessage reject usage)
open Fang.TptpCandidate.Roles.Bundle
open Fang.TptpCandidate.Roles.Bundle.V3.Depth.Assumption
open FangQuantifiedEqualityReplay (bind_success mapError_success)

/-- `FangSignedBundleNativeV6.check` with the frame as a parameter. -/
def checkWith (frame : V3.Frame) (threshold : Nat) (task : Task)
    (files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)) (proof : String) :
    Except (UInt32 × String) String :=
  match task, splitPremises proof with
  | .goals, _ => pure ""
  | _, some (.error ()) => .error (3, "certificate.premises")
  | .goal index, none =>
    match V3.Depth.Named.acceptsGoal frame files byteLimit index proof limits { bv := BitVec.ofNat _ threshold } maximumPredicates maximumLiterals with
    | .ok item => pure s!"accepted-goal {index} item {item.1} {item.2} (native checker; compiler/runtime trusted)"
    | .error error => .error (errorMessage error)
  | .goal index, some (.ok (cited, rest)) =>
    match V3.Depth.Named.acceptsGoalCited frame files byteLimit index cited rest limits { bv := BitVec.ofNat _ threshold } maximumPredicates maximumLiterals with
    | .ok item => pure s!"accepted-goal {index} item {item.1} {item.2} (native checker; compiler/runtime trusted)"
    | .error error => .error (citedMessage error)
  | .inputs, none =>
    match V3.Depth.Named.acceptsInputs frame files byteLimit proof limits { bv := BitVec.ofNat _ threshold } maximumPredicates maximumLiterals with
    | .ok () => pure "accepted-inputs-unsatisfiable (native checker; compiler/runtime trusted)"
    | .error error => .error (errorMessage error)
  | .inputs, some (.ok (cited, rest)) =>
    match V3.Depth.Named.acceptsInputsCited frame files byteLimit cited rest limits { bv := BitVec.ofNat _ threshold } maximumPredicates maximumLiterals with
    | .ok () => pure "accepted-inputs-unsatisfiable (native checker; compiler/runtime trusted)"
    | .error error => .error (citedMessage error)

/-- `FangSignedBundleNativeV6.goals` with the frame as a parameter. -/
def goalsWith (frame : V3.Frame) (files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)) :
    Except V2.ReadError String := do
  let read ← V3.readBundle frame files byteLimit
  let items := goalItems read.bundle read.items
  pure (s!"goals {items.length}
" ++ String.join (items.zipIdx.map fun (pair, index) =>
    s!"goal {index} item {pair.1.1} {pair.1.2}
"))

/-- The version-6 frame. -/
def frameV6 (maxDepth : Nat) : V3.Frame := V3.Depth.frameBundleHashed Fang.NativeLimits.declarationLimit maxDepth

theorem check_eq (maxDepth threshold : Nat) (task : Task)
    (files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)) (proof : String) :
    FangSignedBundleNativeV6.check maxDepth threshold task files proof =
      checkWith (frameV6 maxDepth) threshold task files proof := rfl

theorem goals_eq (maxDepth : Nat) (files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)) :
    FangSignedBundleNativeV6.goals maxDepth files = goalsWith (frameV6 maxDepth) files := rfl

/-- The frame of the new checker. -/
def frame (maxDepth : Nat) : V3.Frame := frameBundleHashedA Fang.NativeLimits.declarationLimit maxDepth

/-- The specification frame its meanings are stated over. -/
def frameSpec (maxDepth : Nat) : V3.Frame := frameBundleA Fang.NativeLimits.declarationLimit maxDepth V2.gated

theorem frame_eq (maxDepth : Nat) : frame maxDepth = frameSpec maxDepth :=
  frameBundleHashedA_eq _ _

theorem frame_sound (maxDepth : Nat) : V3.Depth.FrameSound (frame maxDepth) :=
  frameBundleHashedA_sound _ _

theorem frameSpec_sound (maxDepth : Nat) : V3.Depth.FrameSound (frameSpec maxDepth) :=
  frameBundleA_sound _ _ _

/-- The checker the new native entry runs. -/
def check (maxDepth threshold : Nat) (task : Task)
    (files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)) (proof : String) :
    Except (UInt32 × String) String :=
  checkWith (frame maxDepth) threshold task files proof

/-- The goal listing the new native entry runs. -/
def goals (maxDepth : Nat) (files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)) :
    Except V2.ReadError String :=
  goalsWith (frame maxDepth) files

/-! Results depend on the frame only through its result on the checked files. -/

theorem readBundle_congr {first second : V3.Frame} {files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)}
    {maximum : Nat} (same : first files maximum = second files maximum) :
    V3.readBundle first files maximum = V3.readBundle second files maximum := by
  unfold V3.readBundle
  rw [same]

theorem acceptsGoal_congr {first second : V3.Frame} {files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)}
    {maximum : Nat} (same : first files maximum = second files maximum) (index : Nat) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) :
    V3.Depth.Named.acceptsGoal first files maximum index proof limits threshold maximumPredicates maximumLiterals =
      V3.Depth.Named.acceptsGoal second files maximum index proof limits threshold maximumPredicates maximumLiterals := by
  unfold V3.Depth.Named.acceptsGoal V3.Depth.Named.prepareGoal
  rw [readBundle_congr same]

theorem acceptsInputs_congr {first second : V3.Frame} {files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)}
    {maximum : Nat} (same : first files maximum = second files maximum) (proof : String)
    (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) :
    V3.Depth.Named.acceptsInputs first files maximum proof limits threshold maximumPredicates maximumLiterals =
      V3.Depth.Named.acceptsInputs second files maximum proof limits threshold maximumPredicates maximumLiterals := by
  unfold V3.Depth.Named.acceptsInputs V3.Depth.Named.prepareInputs
  rw [readBundle_congr same]

theorem acceptsGoalCited_congr {first second : V3.Frame}
    {files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)} {maximum : Nat}
    (same : first files maximum = second files maximum) (index : Nat) (cited : List Fang.TptpCandidate.FullFof.Coverage.Item)
    (proof : String) (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) :
    V3.Depth.Named.acceptsGoalCited first files maximum index cited proof limits threshold maximumPredicates
        maximumLiterals =
      V3.Depth.Named.acceptsGoalCited second files maximum index cited proof limits threshold maximumPredicates
        maximumLiterals := by
  unfold V3.Depth.Named.acceptsGoalCited V3.Depth.Named.prepareGoalCited
  rw [readBundle_congr same]

theorem acceptsInputsCited_congr {first second : V3.Frame}
    {files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)} {maximum : Nat}
    (same : first files maximum = second files maximum) (cited : List Fang.TptpCandidate.FullFof.Coverage.Item)
    (proof : String) (limits : FangOriginalReplay.Limits) (threshold maximumPredicates maximumLiterals : Usize) :
    V3.Depth.Named.acceptsInputsCited first files maximum cited proof limits threshold maximumPredicates
        maximumLiterals =
      V3.Depth.Named.acceptsInputsCited second files maximum cited proof limits threshold maximumPredicates
        maximumLiterals := by
  unfold V3.Depth.Named.acceptsInputsCited V3.Depth.Named.prepareInputsCited
  rw [readBundle_congr same]

theorem checkWith_congr {first second : V3.Frame} {files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)}
    (same : first files byteLimit = second files byteLimit) (threshold : Nat) (task : Task) (proof : String) :
    checkWith first threshold task files proof = checkWith second threshold task files proof := by
  unfold checkWith
  simp only [acceptsGoal_congr same, acceptsInputs_congr same, acceptsGoalCited_congr same,
    acceptsInputsCited_congr same]

theorem goalsWith_congr {first second : V3.Frame} {files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)}
    (same : first files byteLimit = second files byteLimit) :
    goalsWith first files = goalsWith second files := by
  unfold goalsWith
  rw [readBundle_congr same]

/-! Inputs without the new feature: the complete version-6 result. -/

/-- A changed result implies an old unsupported frame error. `AssumptionCompatibility` proves
    complete equality when no role-position token in the actual input is assumption. -/
theorem check_eq_or (maxDepth threshold : Nat) (task : Task)
    (files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)) (proof : String) :
    check maxDepth threshold task files proof = FangSignedBundleNativeV6.check maxDepth threshold task files proof ∨
      AssumptionRefusal (frameV6 maxDepth files byteLimit) := by
  rcases frameBundleHashedA_eq_or Fang.NativeLimits.declarationLimit maxDepth files byteLimit with same | refused
  · left
    rw [check_eq]
    exact checkWith_congr same threshold task proof
  · right
    exact refused

/-- The same for the goal listing. -/
theorem goals_eq_or (maxDepth : Nat) (files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)) :
    goals maxDepth files = FangSignedBundleNativeV6.goals maxDepth files ∨
      AssumptionRefusal (frameV6 maxDepth files byteLimit) := by
  rcases frameBundleHashedA_eq_or Fang.NativeLimits.declarationLimit maxDepth files byteLimit with same | refused
  · left
    rw [goals_eq]
    exact goalsWith_congr same
  · right
    exact refused

/-- In particular, whenever the version-6 frame reads the files, both checkers give the same result. -/
theorem check_eq_of_framed {maxDepth : Nat} {files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)}
    {bundle : RoleBundle} (framed : frameV6 maxDepth files byteLimit = .ok bundle) (threshold : Nat) (task : Task)
    (proof : String) :
    check maxDepth threshold task files proof = FangSignedBundleNativeV6.check maxDepth threshold task files proof := by
  rcases check_eq_or maxDepth threshold task files proof with same | ⟨token, _, refused⟩
  · exact same
  · rw [framed] at refused; cases refused

/-! Meanings on the original bytes. -/

/-- An accepted goal task proves that goal, identified by its bundle item, from the premises of
    the specification frame, whose premises include every `assumption` formula. -/
theorem check_goal {maxDepth threshold index : Nat}
    {files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)} {proof line : String}
    (success : check maxDepth threshold (.goal index) files proof = .ok line) :
    ∃ item : Fang.TptpCandidate.FullFof.Coverage.Item,
      V3.GoalEntailed (frameSpec maxDepth) files byteLimit bundleFuel item ∧
      line = s!"accepted-goal {index} item {item.1} {item.2} (native checker; compiler/runtime trusted)" := by
  rw [← frame_eq]
  unfold check checkWith at success
  cases premises : splitPremises proof with
  | none =>
    simp only [premises] at success
    split at success
    · rename_i item accepted
      exact ⟨item, V3.Depth.Named.acceptsGoal_entails (frame_sound maxDepth) accepted,
        (Except.ok.inj success).symm⟩
    · cases success
  | some parsed =>
    cases parsed with
    | error failure => simp [premises] at success
    | ok pair =>
      obtain ⟨cited, rest⟩ := pair
      simp only [premises] at success
      split at success
      · rename_i item accepted
        exact ⟨item, V3.Depth.Named.acceptsGoalCited_entails (frame_sound maxDepth) accepted,
          (Except.ok.inj success).symm⟩
      · cases success

/-- An accepted inputs task proves that the positive inputs, assumptions included, have no model. -/
theorem check_inputs {maxDepth threshold : Nat}
    {files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)} {proof line : String}
    (success : check maxDepth threshold .inputs files proof = .ok line) :
    V3.ByteUnsatisfiable (frameSpec maxDepth) files byteLimit bundleFuel ∧
      line = "accepted-inputs-unsatisfiable (native checker; compiler/runtime trusted)" := by
  rw [← frame_eq]
  unfold check checkWith at success
  cases premises : splitPremises proof with
  | none =>
    simp only [premises] at success
    split at success
    · rename_i accepted
      exact ⟨V3.Depth.Named.acceptsInputs_unsat (frame_sound maxDepth) accepted, (Except.ok.inj success).symm⟩
    · cases success
  | some parsed =>
    cases parsed with
    | error failure => simp [premises] at success
    | ok pair =>
      obtain ⟨cited, rest⟩ := pair
      simp only [premises] at success
      split at success
      · rename_i accepted
        exact ⟨V3.Depth.Named.acceptsInputsCited_unsat (frame_sound maxDepth) accepted,
          (Except.ok.inj success).symm⟩
      · cases success

/-- The listing is the goal items of the bundle the specification frame reads. -/
theorem goals_listing {maxDepth : Nat} {files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)}
    {text : String} (success : goals maxDepth files = .ok text) :
    ∃ read, V3.readBundle (frameSpec maxDepth) files byteLimit = .ok read ∧
      text = s!"goals {(goalItems read.bundle read.items).length}
" ++ String.join ((goalItems read.bundle read.items).zipIdx.map fun (pair, index) =>
        s!"goal {index} item {pair.1.1} {pair.1.2}
") := by
  rw [← frame_eq]
  unfold goals goalsWith at success
  obtain ⟨read, readRun, rest⟩ := bind_success success
  exact ⟨read, readRun, (Except.ok.inj rest).symm⟩

/-- Where the specification frame and the version-6 specification frame agree on the files, the
    meanings agree: on inputs without an `assumption` role nothing changes. -/
theorem goalEntailed_congr {first second : V3.Frame} {files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)}
    {maximum fuel : Nat} {item : Fang.TptpCandidate.FullFof.Coverage.Item}
    (same : first files maximum = second files maximum) :
    V3.GoalEntailed first files maximum fuel item ↔ V3.GoalEntailed second files maximum fuel item := by
  simp only [V3.GoalEntailed, V3.Expanded, same]

theorem byteUnsatisfiable_congr {first second : V3.Frame}
    {files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)} {maximum fuel : Nat}
    (same : first files maximum = second files maximum) :
    V3.ByteUnsatisfiable first files maximum fuel ↔ V3.ByteUnsatisfiable second files maximum fuel := by
  simp only [V3.ByteUnsatisfiable, V3.Expanded, same]

theorem byteTheorem_congr {first second : V3.Frame} {files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)}
    {maximum fuel : Nat} (same : first files maximum = second files maximum) :
    V3.ByteTheorem first files maximum fuel ↔ V3.ByteTheorem second files maximum fuel := by
  simp only [V3.ByteTheorem, V3.Expanded, same]

/-- The version-6 specification frame. -/
def frameSpecV6 (maxDepth : Nat) : V3.Frame :=
  V3.Depth.frameBundle Fang.NativeLimits.declarationLimit maxDepth V2.gated

/-- Whenever the version-6 specification frame reads the files, the new meaning is the version-6 meaning. -/
theorem frameSpec_of_framed {maxDepth : Nat} {files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)}
    {maximum : Nat} {bundle : RoleBundle} (framed : frameSpecV6 maxDepth files maximum = .ok bundle) :
    frameSpec maxDepth files maximum = frameSpecV6 maxDepth files maximum := by
  rw [framed]
  exact frameBundleA_of_ok framed

/-! The native entry: `FangSignedBundleNativeV6.run` and `mainWithLimits` with `check` and `goals` above. -/

def run (maxDepth threshold certificateBytes : Nat) (task : Task) (proofPath : String) (fileArguments : List String) :
    IO UInt32 := do
  if let .goals := task then
    match ← readFiles fileArguments 0 with
    | .error outcome => return ← reject outcome
    | .ok files =>
      match goals maxDepth files with
      | .error error => return ← reject (readErrorMessage error)
      | .ok text =>
        IO.print text
        return 0
  match ← readText certificateBytes proofPath with
  | .error error => reject (readMessage "certificate" error)
  | .ok proof =>
    match ← readFiles fileArguments 0 with
    | .error outcome => reject outcome
    | .ok files =>
      match check maxDepth threshold task files proof with
      | .error outcome => reject outcome
      | .ok line =>
        IO.println line
        return 0

def mainWithLimits (maxDepth threshold certificateBytes : Nat) (args : List String) : IO UInt32 := do
  let parsed : Option (Task × String × List String) := match args with
    | "--goal" :: index :: proofPath :: rest => index.toNat?.map fun value => (.goal value, proofPath, rest)
    | "--inputs" :: proofPath :: rest => some (.inputs, proofPath, rest)
    | "--goals" :: rest => some (.goals, "", rest)
    | _ => none
  let some (task, proofPath, fileArguments@(_ :: _)) := parsed |
    reject usage
  try
    run maxDepth threshold certificateBytes task proofPath fileArguments
  catch error =>
    reject (74, "io-error: " ++ error.toString)

end FangSignedAssumption
