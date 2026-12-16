/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Compiled controls of the `assumption` frame against the version-6 frame. -/
import AssumptionSignedCore

namespace FangSignedAssumption.Controls
open Aeneas.Std Fang.TptpCandidate Fang.TptpCandidate.FullFof Fang.TptpCandidate.FullFof.Integration
open Fang.TptpCandidate.Roles.Bundle

private def top : Coverage.Key := ⟨.base, ["input"]⟩
private def files (text : String) := [(top, text.toUTF8.toList)]
private def lim := Fang.NativeLimits.replayLimits
private def preds := Fang.NativeLimits.maximumPredicates
private def lits := Fang.NativeLimits.maximumLiterals
private def bytes := Fang.NativeLimits.byteLimit
private def proof := "(fang-proof 8 (preprocessing " ++ v8Marker ++ ") (input 0 0) (final 0))"

/-- The roles and role spans of every framed formula. -/
private def roles (result : Except Fang.TptpCandidate.Error RoleBundle) : Option (List (Roles.Role × Nat × Nat)) :=
  match result with
  | .ok bundle => some (bundle.flatMap fun file => file.statements.filterMap fun
      | .formula value => some (value.role, value.roleStart, value.roleStop)
      | _ => none)
  | .error _ => none

private def refusal (result : Except Fang.TptpCandidate.Error RoleBundle) : Option (ErrorKind × Nat) :=
  match result with
  | .error problem => some (problem.kind, problem.offset)
  | .ok _ => none

private def same (text : String) : Bool :=
  roles (frame 64 (files text) bytes) == roles (frameV6 64 (files text) bytes) &&
    refusal (frame 64 (files text) bytes) == refusal (frameV6 64 (files text) bytes)

-- The version-6 frame refuses the role at its token; the new frame reads it as hypothesis, same span.
#guard refusal (frameV6 64 (files "fof(a,assumption,p).") bytes) == some (.unsupported, 6)
#guard roles (frame 64 (files "fof(a,assumption,p).") bytes) == some [(.hypothesis, 6, 16)]
#guard roles (frame 64 (files "cnf(a,assumption,p(X)).\nfof(b, assumption ,q).") bytes) ==
  some [(.hypothesis, 6, 16), (.hypothesis, 31, 41)]
#guard roles (frameSpec 64 (files "fof(a,assumption,p).") bytes) == some [(.hypothesis, 6, 16)]

-- Without an assumption role both frames give the same complete result, refusals included.
#guard same "fof(a,axiom,assumption).fof(b,hypothesis,~p(assumption))."
#guard same "fof(a,axiom,p(fof(b,assumption,c)))."
#guard same "fof(assumption,axiom,p)."
#guard same "fof(a,unknown,p)."
#guard same "fof(a,plain,p)."
#guard same "fof(a,assumptions,p)."
#guard same "fof(a,axiom,p).fof(a,axiom,q)."
#guard same "fof(g,conjecture,p).\nfof(h,negated_conjecture,~p)."
#guard same "fof(a,axiom,p)"
-- An earlier refusal stays the refusal.
#guard refusal (frame 64 (files "fof(a,plain,p).fof(b,assumption,q).") bytes) == some (.unsupported, 6)
#guard refusal (frame 64 (files "fof(a,unknown,p).fof(b,assumption,q).") bytes) == some (.invalid, 6)
-- A later refusal after an assumption is the next refusal.
#guard refusal (frame 64 (files "fof(a,assumption,p).fof(b,unknown,q).") bytes) == some (.invalid, 26)
#guard refusal (frame 64 (files "cnf(a,assumption,p).cnf(b,conjecture,q).") bytes) == some (.invalid, 20)

-- An assumption is a positive input of the inputs task and a premise of a goal task.
#guard match V3.Depth.Named.acceptsInputsCited (frame 64) (files "fof(a,assumption,$false).\n") bytes [⟨0, 0⟩] proof
    lim 8#usize preds lits with
  | .ok () => true
  | _ => false
#guard match V3.Depth.Named.acceptsInputsCited (frameV6 64) (files "fof(a,assumption,$false).\n") bytes [⟨0, 0⟩] proof
    lim 8#usize preds lits with
  | .ok () => false
  | _ => true
#guard match V3.Depth.Named.acceptsGoalCited (frame 64)
    (files "fof(a,assumption,$false).\nfof(g,conjecture,p).\n") bytes 0 [⟨0, 0⟩] proof lim 8#usize preds lits with
  | .ok item => item == ⟨0, 1⟩
  | _ => false
-- Without the citation the goal task has no false premise.
#guard match V3.Depth.Named.acceptsGoalCited (frame 64)
    (files "fof(a,assumption,$false).\nfof(g,conjecture,p).\n") bytes 0 [] proof lim 8#usize preds lits with
  | .ok _ => false
  | _ => true
-- The listing of the new checker is the version-6 listing where the version-6 frame reads the files.
#guard (goals 64 (files "fof(a,axiom,p).\nfof(g,conjecture,p).\n")).toOption ==
  (FangSignedBundleNativeV6.goals 64 (files "fof(a,axiom,p).\nfof(g,conjecture,p).\n")).toOption
#guard (goals 64 (files "fof(a,assumption,p).\nfof(g,conjecture,p).\n")).toOption == some "goals 1\ngoal 0 item 0 1\n"
#guard (FangSignedBundleNativeV6.goals 64 (files "fof(a,assumption,p).\nfof(g,conjecture,p).\n")).toOption == none

end FangSignedAssumption.Controls
