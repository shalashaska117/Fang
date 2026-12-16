import FangEprKernelFront
import EqualityBridgeKernel
import QuantifiedKernelPrimitives
import TransformPrimitives
import RemovalPrimitives
import EprNamingPrimitives
import EprNamedBlocks

-- Certificate byte limit for the later replay stages: 5081233.
namespace EprGeneratedFront
open Fang.TptpCandidate
open FullFof Roles Roles.Numeric Roles.Bundle Roles.Bundle.V3 Roles.Bundle.V3.Depth
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000

def frame := Roles.Bundle.V3.Depth.frameBundleHashed Fang.NativeLimits.declarationLimit Fang.NativeLimits.formulaDepthLimit

def files : List (Coverage.Key × List UInt8) := [
  ({ root := .base, path := ["source.p"] }, [99, 110, 102, 40, 97, 44, 97, 120, 105, 111, 109, 44, 97, 33, 61, 97, 41, 46, 10])]

def task : List SignedNumeric := [.cnf [⟨false, 0, [(.app 0 []), (.app 0 [])]⟩]]

def frontSource := FangEprKernelFront.inputs frame files Fang.NativeLimits.byteLimit
def front : FangEprKernelFront.Inputs := frontSource.toOption.getD FangEprKernelFront.emptyInputs

def observed : FangEprKernelFront.Observation := ⟨task, [0], [], none⟩

theorem observation_eq : frontSource.map FangEprKernelFront.observeInputs = .ok observed := by
  unfold frontSource frame
  rw [Roles.Bundle.V3.Depth.frameBundleHashed_eq]
  cbv

theorem front_checked : frontSource = .ok front ∧ FangEprKernelFront.observeInputs front = observed :=
  FangEprKernelFront.observed_getD frontSource FangEprKernelFront.emptyInputs FangEprKernelFront.observeInputs observed observation_eq

theorem front_eq : frontSource = .ok front := front_checked.1

theorem task_eq : front.task = task := congrArg FangEprKernelFront.Observation.task front_checked.2

theorem arities_eq : (front.input.functions.map Prod.snd, front.input.predicates.map Prod.snd) = (observed.functions, observed.predicates) :=
  congrArg (fun value : FangEprKernelFront.Observation => (value.functions, value.predicates)) front_checked.2

#print axioms observation_eq
#print axioms front_checked
#print axioms front_eq
#print axioms task_eq
#print axioms arities_eq
end EprGeneratedFront

namespace EprGeneratedFront
open Aeneas Aeneas.Std
open Fang.TptpCandidate FullFof Roles
open FangQuantifiedKernel (vector)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def tableDecoded := Integration.legacyInput (Signed.tables front.input)

def originalSignature : fang_skolem_core.fang_quantified_fof_core.Signature :=
  ⟨vector [0#usize] (by simp; scalar_tac), vector [] (by simp)⟩

def signature : fang_skolem_core.fang_quantified_fof_core.Signature :=
  ⟨vector [0#usize] (by simp; scalar_tac), vector [2#usize] (by simp; scalar_tac)⟩

def reservation : fang_fof_equality_bridge.Reservation := ⟨vector [] (by simp), 0#u32⟩

def declarations : Slice fang_skolem_core.Declaration := Slice.from [] (by simp)

def encoded : FangQuantifiedEqualityInput.Prepared := ⟨tableDecoded, declarations, signature, reservation⟩

theorem signature_eq : FangQuantifiedTransport.encodeSignature
    (tableDecoded.functions.map Prod.snd) (tableDecoded.originalPredicates.map Prod.snd) = .ok originalSignature := by
  change FangQuantifiedTransport.encodeSignature (front.input.functions.map Prod.snd) (front.input.predicates.map Prod.snd) = .ok originalSignature
  rw [(Prod.mk.inj arities_eq).1, (Prod.mk.inj arities_eq).2]
  have bound1 : 1 ≤ Usize.max := by scalar_tac
  simp [bound1, observed, originalSignature, FangQuantifiedTransport.encodeSignature,
    FangQuantifiedTransport.encodeArities, FangQuantifiedTransport.checkedUsize, FangQuantifiedTransport.checkedVec,
    vector, Bind.bind, Except.bind, Pure.pure, Except.pure]
  all_goals (repeat' constructor)

@[cbv_eval] theorem reservation_eq : fang_fof_equality_bridge.Reservation.new originalSignature.predicates
    Fang.NativeLimits.maximumPredicates = .ok (.Ok reservation) := by
  apply FangEqualityKernelGenerator.reservation_eq
  · simp [originalSignature, vector, alloc.vec.Vec.val, Fang.NativeLimits.maximumPredicates]
  · rfl

theorem extended_eq : fang_fof_equality_bridge.Reservation.extended_arities reservation = .ok signature.predicates := by
  apply FangEqualityKernelGenerator.extended_arities_eq
  · simp [reservation, vector, alloc.vec.Vec.val]; scalar_tac
  · rfl

theorem axioms_eq : FangOriginalInput.encodeAxioms
    (Fang.QuantifiedCertificate.formulas (FangQuantifiedEqualityInput.numericDeclarations tableDecoded.declarations)) = .ok [] := by rfl

@[cbv_eval] theorem transport_eq : Integration.transport (Signed.tables front.input)
    Fang.NativeLimits.maximumPredicates = .ok encoded := by
  change FangQuantifiedEqualityInput.transport tableDecoded _ = .ok encoded
  unfold FangQuantifiedEqualityInput.transport
  rw [signature_eq]
  simp only [FangQuantifiedEqualityInput.liftTransport, FangOriginalInput.liftWidth, Except.mapError,
    Bind.bind, Except.bind, FangQuantifiedEqualityInput.reserve, reservation_eq,
    FangQuantifiedEqualityInput.observe, Result.match.ok, extended_eq, axioms_eq,
    FangOriginalInput.checkedSlice, List.length_nil, Nat.zero_le, ↓reduceDIte, Pure.pure, Except.pure]
  rfl

theorem first_named_eq : Integration.Named.firstNamed reservation.equality = .ok 1#u32 := by cbv

#print axioms signature_eq
#print axioms reservation_eq
#print axioms extended_eq
#print axioms axioms_eq
#print axioms transport_eq
#print axioms first_named_eq
end EprGeneratedFront

namespace EprGeneratedFront
open Aeneas Aeneas.Std
open Fang.TptpCandidate
open FangQuantifiedKernel (vector)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def inputDeclarations : List fang_skolem_core.Declaration := []

def taskDeclarations : Slice fang_skolem_core.Declaration :=
  Slice.from inputDeclarations (by simp [inputDeclarations])

theorem declarations_eq : Roles.Numeric.encodeSigned (Roles.Numeric.signedFormulas task) = .ok inputDeclarations := by
  cbv

theorem checked_declarations_eq : FangOriginalInput.checkedSlice inputDeclarations = .ok taskDeclarations := by
  simp [FangOriginalInput.checkedSlice, inputDeclarations, taskDeclarations]

theorem original_declarations_eq : Roles.Numeric.encodeSigned (Roles.Numeric.signedFormulas front.task) = .ok inputDeclarations := by
  rw [task_eq]
  exact declarations_eq

#print axioms declarations_eq
#print axioms checked_declarations_eq
#print axioms original_declarations_eq
end EprGeneratedFront

namespace EprGeneratedFront
open Aeneas Aeneas.Std
open FangKernelGenerator
open FangQuantifiedKernel (vector)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def skolemized : fang_skolem_core.Skolemized := {
  formulas := (vector [] (by simp))
  signature := ⟨(vector [0#usize] (by simp; scalar_tac)), (vector [2#usize] (by simp; scalar_tac))⟩
  introduced := (vector [] (by simp))
  statistics := ⟨2#usize, 2#usize⟩ }

theorem skolem_eq : fang_skolem_core.skolemize_problem taskDeclarations signature Fang.NativeLimits.replayLimits.skolem = .ok (.Ok skolemized) := by
  simp only [taskDeclarations, inputDeclarations, signature, Fang.NativeLimits.replayLimits, skolemized, fang_skolem_core.skolemize_problem,
    fang_skolem_core.Statistics.Insts.CoreDefaultDefault.default, FangOriginalKernelProbe.default_value]
  generated_transform

#print axioms skolem_eq
end EprGeneratedFront

namespace EprGeneratedFront
open Aeneas Aeneas.Std
open FangKernelGenerator
open FangQuantifiedKernel (vector)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

end EprGeneratedFront

namespace EprGeneratedFront
open Aeneas Aeneas.Std
open FangQuantifiedKernel (vector)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

end EprGeneratedFront

namespace EprGeneratedFront
open Aeneas Aeneas.Std
open Fang.TptpCandidate.FullFof.Integration.Named
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def blocksTail0 : List Fang.Problem × U32 × List Usize := ([], 1#u32, [])

theorem blocks_tail0_eq : replayNamedBlocks Fang.NativeLimits.replayLimits 8#usize 1 1#u32 [] = .ok blocksTail0 := by rfl

#print axioms blocks_tail0_eq

theorem blocks_eq : replayNamedBlocks Fang.NativeLimits.replayLimits 8#usize 1 1#u32 skolemized.formulas.val = .ok blocksTail0 := by
  simpa only [skolemized, FangQuantifiedKernel.vector, alloc.vec.Vec.val, Slice.from_val] using blocks_tail0_eq

#print axioms blocks_eq
end EprGeneratedFront

namespace EprGeneratedFront
open Aeneas Aeneas.Std
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000

def ordinary : Fang.Problem := [[⟨false, 0, [(.app 0 []), (.app 0 [])]⟩]]

theorem assembly_eq : FangOriginalReplay.assemble
    (Fang.TptpCandidate.Roles.Signed.taskDeclarations task) blocksTail0.1 = .ok ordinary := by
  cbv

#print axioms assembly_eq
end EprGeneratedFront

namespace EprGeneratedFront
open Aeneas Aeneas.Std
open Fang.TptpCandidate FullFof Roles
open FangQuantifiedKernel (vector)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000

def finalPredicates : alloc.vec.Vec Usize := vector [] (by simp)

def finalReservation : fang_fof_equality_bridge.Reservation := ⟨finalPredicates, 0#u32⟩

theorem final_reservation_eq : fang_fof_equality_bridge.Reservation.new finalPredicates Fang.NativeLimits.maximumPredicates = .ok (.Ok finalReservation) := by
  apply FangEqualityKernelGenerator.reservation_eq
  · simp [finalPredicates, vector, alloc.vec.Vec.val, Fang.NativeLimits.maximumPredicates]
  · rfl

#print axioms final_reservation_eq

def numbered0 : Fang.Clause := [⟨false, 0, [(.app 0 []), (.app 0 [])]⟩]
def bridgeSource0 : alloc.vec.Vec FangEqualityBridge.OutputLiteral := vector [⟨false, 0#u32, (vector [(.Fun 0#u32 (vector [] (by simp))), (.Fun 0#u32 (vector [] (by simp)))] (by simp; scalar_tac))⟩] (by simp; scalar_tac)
def bridgeTarget0 : alloc.vec.Vec FangEqualityBridge.InputLiteral := vector [⟨false, (.Equal (.Fun 0#u32 (vector [] (by simp))) (.Fun 0#u32 (vector [] (by simp))))⟩] (by simp; scalar_tac)
def equality0 : Fang.Equality.Clause := [⟨false, (.equal (.app 0 []) (.app 0 []))⟩]

theorem encode_clause0_eq : FangQuantifiedEqualityReplay.Transport.encodeClause numbered0 = .ok bridgeSource0 := by
  have width1 : 1 ≤ Usize.max := by scalar_tac
  have width2 : 2 ≤ Usize.max := by scalar_tac
  simp only [numbered0, bridgeSource0, vector,
    FangQuantifiedEqualityReplay.Transport.encodeClause,
    FangQuantifiedEqualityReplay.Transport.encodeLiterals,
    FangQuantifiedEqualityReplay.Transport.encodeLiteral,
    FangQuantifiedEqualityReplay.Transport.encodeTerms,
    FangQuantifiedEqualityReplay.Transport.encodeTerm,
    FangQuantifiedTransport.checkedVec,
    FangQuantifiedTransport.checkedU32,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  all_goals simp_all
  all_goals rfl


theorem clause_relation0 : List.Forall₂ (FangEqualityBridge.EncodesLiteral finalReservation) bridgeTarget0.val bridgeSource0.val := by
  simp [bridgeTarget0, bridgeSource0, finalReservation, vector, alloc.vec.Vec.val, FangEqualityBridge.EncodesLiteral]

theorem decode_clause0_eq : fang_fof_equality_bridge.Reservation.decode_clause finalReservation bridgeSource0 Fang.NativeLimits.maximumLiterals = .ok (.Ok bridgeTarget0) := by
  apply FangEqualityKernelGenerator.decode_clause_eq
  · rfl
  · simp [bridgeSource0, vector, alloc.vec.Vec.val, Fang.NativeLimits.maximumLiterals]
  · exact clause_relation0

theorem conversion0_eq : FangQuantifiedEqualityReplay.Conversion.clause finalReservation Fang.NativeLimits.maximumLiterals numbered0 = .ok equality0 :=
  FangEqualityKernelGenerator.conversion_clause_eq finalReservation Fang.NativeLimits.maximumLiterals numbered0 bridgeSource0 bridgeTarget0 encode_clause0_eq decode_clause0_eq

#print axioms encode_clause0_eq
#print axioms clause_relation0
#print axioms decode_clause0_eq
#print axioms conversion0_eq

def equalityProblem : Fang.Equality.Problem := [equality0]

theorem numbered_eq : Integration.Named.renumberProblem reservation.equality.val (blocksTail0.2.1.val - (1#u32).val) ordinary = [numbered0] := by cbv

theorem finish_eq : Integration.Named.finishWith (Signed.taskDeclarations task) reservation 1#u32 blocksTail0 ordinary Fang.NativeLimits.maximumPredicates Fang.NativeLimits.maximumLiterals = .ok equalityProblem := by
  have checks : (Integration.Named.problemBelow (1#u32).val (Fang.QuantifiedCertificate.retained (Signed.taskDeclarations task)) && Integration.Named.problemBelow blocksTail0.2.1.val ordinary && (blocksTail0.2.2.length == blocksTail0.2.1.val - (1#u32).val)) = true := by cbv
  have values : reservation.original_predicates.val ++ blocksTail0.2.2 = finalPredicates.val := by cbv
  have table : Integration.Named.tableOf (reservation.original_predicates.val ++ blocksTail0.2.2) = .ok finalPredicates := by
    rw [values, Integration.Named.tableOf, dite_eq_left finalPredicates.property, alloc.vec.Vec.val_from]
  simp only [Integration.Named.finishWith, checks, ite_true]
  rw [table]
  simp only [Bind.bind, Except.bind]
  rw [final_reservation_eq]
  simp only [Integration.Named.observeReservation, Result.match.ok]
  rw [numbered_eq]
  simp only [equalityProblem, FangQuantifiedEqualityReplay.Conversion.problem,
    conversion0_eq,
    Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]

#print axioms numbered_eq
#print axioms finish_eq
end EprGeneratedFront

namespace EprGeneratedFront
open Aeneas Aeneas.Std
open Fang.TptpCandidate FullFof Roles
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def prepared : Signed.SignedPrepared :=
  ⟨front.input, task, equalityProblem, skolemized.signature.functions.val.map (fun value => value.val),
    front.input.predicates.map Prod.snd ++ blocksTail0.2.2.map (fun value => value.val)⟩

theorem task_replay_eq : Signed.replayNamedTask front.input task Fang.NativeLimits.replayLimits 8#usize
    Fang.NativeLimits.maximumPredicates Fang.NativeLimits.maximumLiterals = .ok prepared := by
  unfold Signed.replayNamedTask
  rw [transport_eq]
  dsimp only [Except.mapError, Bind.bind, Except.bind]
  rw [declarations_eq]
  dsimp only [Except.mapError, Bind.bind, Except.bind]
  rw [checked_declarations_eq]
  dsimp only [Except.mapError, Bind.bind, Except.bind]
  erw [skolem_eq]
  simp only [FangOriginalReplay.observe, Result.match.ok]
  erw [first_named_eq]
  dsimp only [Except.mapError, Bind.bind, Except.bind]
  erw [blocks_eq]
  dsimp only [Except.mapError, Bind.bind, Except.bind]
  rw [assembly_eq]
  dsimp only [Except.mapError, Bind.bind, Except.bind]
  erw [finish_eq]
  rfl

theorem replay_eq : Signed.replayNamedTask front.input front.task Fang.NativeLimits.replayLimits 8#usize
    Fang.NativeLimits.maximumPredicates Fang.NativeLimits.maximumLiterals = .ok prepared := by
  rw [task_eq]
  exact task_replay_eq

theorem prepared_eq : Roles.Bundle.V3.Depth.Named.prepareInputs frame files Fang.NativeLimits.byteLimit
    Fang.NativeLimits.replayLimits 8#usize Fang.NativeLimits.maximumPredicates Fang.NativeLimits.maximumLiterals =
      .ok prepared := by
  rw [FangEprKernelFront.inputs_factor,
    show FangEprKernelFront.inputs frame files Fang.NativeLimits.byteLimit = .ok front from front_eq]
  simp only [Bind.bind, Except.bind, replay_eq, Except.mapError]

#print axioms task_replay_eq
#print axioms replay_eq
#print axioms prepared_eq
end EprGeneratedFront

namespace EprGeneratedFront
open Fang.TptpCandidate
open FullFof Roles.Bundle Roles.Bundle.V3 Roles.Bundle.V3.Depth
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000

def certificate : String := "(fang-epr-proof 1\u000a  (theory (equality (chain (f 0))))\u000a  (input 0 0)\u000a  (input 1 1)\u000a  (resolve 2 1 0 0 0 (subst) (clause))\u000a  (final 2))\u000a"

theorem certificate_checked : Fang.Equality.Epr.Certificate.checkProblem prepared.problem prepared.functionArities
    prepared.predicateArities certificate = .ok () := by cbv

theorem accepted : Epr.acceptsInputs frame files Fang.NativeLimits.byteLimit certificate
    Fang.NativeLimits.replayLimits 8#usize Fang.NativeLimits.maximumPredicates Fang.NativeLimits.maximumLiterals =
      .ok () := by
  simp only [Epr.acceptsInputs, prepared_eq, Except.mapError, Bind.bind, Except.bind, certificate_checked]

theorem original_unsat : ByteUnsatisfiable frame files Fang.NativeLimits.byteLimit bundleFuel :=
  Epr.acceptsInputs_unsat (Roles.Bundle.V3.Depth.frameBundleHashed_sound Fang.NativeLimits.declarationLimit Fang.NativeLimits.formulaDepthLimit) accepted

#print axioms certificate_checked
#print axioms accepted
#print axioms original_unsat
end EprGeneratedFront
