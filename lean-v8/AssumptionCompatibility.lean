/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license. -/
import AssumptionSignedCore

namespace Fang.TptpCandidate.Roles.Bundle.V3.Depth.Assumption
open FullFof Numeric

/-- Scan the role positions of the actual statement pieces supplied to the framer. -/
def statementAssumptions : Nat → List Coverage.FramerV2.Piece → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | fuel + 1, first :: more =>
    let split := Coverage.FramerV2.splitStatement 0 [] (first :: more)
    hasAssumptionRole ((Coverage.FramerV2.cutRecord split.1).1.map Coverage.FramerV2.coreToken) ||
      statementAssumptions fuel split.2

/-- Tokenization errors contain no successfully read role. -/
def fileAssumptions (tokenize : V2.Tokenizer) (bytes : List UInt8) (maximum : Nat) : Bool :=
  match tokenize bytes maximum with
  | .error _ => false
  | .ok pieces => statementAssumptions (pieces.length + 1) pieces

/-- Every token examined here comes from the supplied bytes and tokenizer. -/
def bundleAssumptions (tokenize : V2.Tokenizer) : List (Coverage.Key × List UInt8) → Nat → Bool
  | [], _ => false
  | (_, bytes) :: rest, maximum =>
    fileAssumptions tokenize bytes maximum || bundleAssumptions tokenize rest maximum

theorem formulaRecordA_eq_of_absent (maxDepth : Nat) (seen : List Name) (endOffset : Nat)
    (pieces : List Coverage.FramerV2.Piece)
    (absent : hasAssumptionRole ((Coverage.FramerV2.cutRecord pieces).1.map Coverage.FramerV2.coreToken) = false) :
    formulaRecordA maxDepth seen endOffset pieces = formulaRecord maxDepth seen endOffset pieces := by
  simp only [formulaRecordA, formulaRecord, relabelRole_of_false absent]
  rfl

theorem statementsA_eq_of_absent (limit maxDepth : Nat) : ∀ fuel seen endOffset pieces,
    statementAssumptions fuel pieces = false →
      statementsA limit maxDepth fuel seen endOffset pieces = statements limit maxDepth fuel seen endOffset pieces
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, [], _ => rfl
  | fuel + 1, seen, endOffset, first :: more, absent => by
    have parts := Bool.or_eq_false_iff.mp absent
    have ih (nextSeen : List Name) :=
      statementsA_eq_of_absent limit maxDepth fuel nextSeen endOffset _ parts.2
    simp only [statementsA, statements,
      formulaRecordA_eq_of_absent maxDepth seen endOffset _ parts.1,
      ih]
    rfl

theorem frameBundleA_eq_of_absent (limit maxDepth : Nat) (tokenize : V2.Tokenizer) :
    ∀ files maximum, bundleAssumptions tokenize files maximum = false →
      frameBundleA limit maxDepth tokenize files maximum = frameBundle limit maxDepth tokenize files maximum
  | [], _, _ => rfl
  | (_, bytes) :: rest, maximum, absent => by
    have parts := Bool.or_eq_false_iff.mp absent
    simp only [frameBundleA, frameBundle, frameFileA, frameFile]
    cases tokens : tokenize bytes maximum with
    | error problem => simp [tokens]
    | ok pieces =>
      have noRoles : statementAssumptions (pieces.length + 1) pieces = false := by
        simpa [fileAssumptions, tokens] using parts.1
      simp only [tokens, statementsA_eq_of_absent limit maxDepth _ [] _ _ noRoles,
        frameBundleA_eq_of_absent limit maxDepth tokenize rest maximum parts.2]
      rfl

theorem frameBundleHashedA_eq_of_absent (limit maxDepth : Nat)
    (files : List (Coverage.Key × List UInt8)) (maximum : Nat)
    (absent : bundleAssumptions V2.gated files maximum = false) :
    frameBundleHashedA limit maxDepth files maximum = frameBundleHashed limit maxDepth files maximum := by
  rw [frameBundleHashedA_eq, frameBundleHashed_eq]
  exact frameBundleA_eq_of_absent limit maxDepth V2.gated files maximum absent

end Fang.TptpCandidate.Roles.Bundle.V3.Depth.Assumption

namespace FangSignedAssumption
open Fang.TptpCandidate.Roles.Bundle.V3.Depth.Assumption

/-- All outputs, including refusals, agree when no actual role-position token is assumption. -/
theorem check_eq_of_no_assumption_roles (maxDepth threshold : Nat) (task : FangSignedBundleNativeV6.Task)
    (files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8)) (proof : String)
    (absent : bundleAssumptions Fang.TptpCandidate.Roles.Bundle.V2.gated files
      FangSignedBundleNativeV6.byteLimit = false) :
    check maxDepth threshold task files proof = FangSignedBundleNativeV6.check maxDepth threshold task files proof := by
  rw [check_eq]
  exact checkWith_congr (frameBundleHashedA_eq_of_absent _ maxDepth files _ absent) threshold task proof

theorem goals_eq_of_no_assumption_roles (maxDepth : Nat)
    (files : List (Fang.TptpCandidate.FullFof.Coverage.Key × List UInt8))
    (absent : bundleAssumptions Fang.TptpCandidate.Roles.Bundle.V2.gated files
      FangSignedBundleNativeV6.byteLimit = false) :
    goals maxDepth files = FangSignedBundleNativeV6.goals maxDepth files := by
  rw [goals_eq]
  exact goalsWith_congr (frameBundleHashedA_eq_of_absent _ maxDepth files _ absent)

end FangSignedAssumption
