import EqualityOrderedCertificateInput
namespace Fang.EqualityOrderedCertificateInput
open Frontend
open Equality.Ordered
def legacyNodes : Nat → Nat → Parser (List Equality.Ordered.Step × Nat)
  | 0, _ => fail "resource-exhaustion: ordered equality certificate node fuel"
  | fuel + 1, nextId => do
    expect "("
    let kind ← consume
    if kind == "final" then
      let finalId ← natural
      if finalId ≥ nextId then fail "invalid-certificate: final node is out of range"
      expect ")"
      pure ([], finalId)
    else
      let id ← natural
      if id != nextId then fail "invalid-certificate: node IDs must be sequential"
      let step ← if kind == "input" then do
          pure (Equality.Ordered.Step.input (← natural))
        else if kind == "eq-resolve" then do
          let parent ← CertificateInput.parent id
          let before ← EqualityCertificateInput.clause fuel
          let after ← EqualityCertificateInput.clause fuel
          let left ← CertificateInput.term fuel
          let right ← CertificateInput.term fuel
          let substitution ← CertificateInput.substitution fuel
          let claimed ← EqualityCertificateInput.clause fuel
          pure (.equalityResolution parent before after left right substitution claimed)
        else if kind == "factor" then do
          let parent ← CertificateInput.parent id
          let first ← natural
          let second ← natural
          let substitution ← CertificateInput.substitution fuel
          let claimed ← EqualityCertificateInput.clause fuel
          pure (.factor parent first second substitution claimed)
        else if kind == "resolve" then do
          let left ← CertificateInput.parent id
          let leftPosition ← natural
          let right ← CertificateInput.parent id
          let rightPosition ← natural
          let substitution ← CertificateInput.substitution fuel
          let claimed ← EqualityCertificateInput.clause fuel
          pure (.resolution left leftPosition right rightPosition substitution claimed)
        else if kind == "paramodulate" then do
          let source ← CertificateInput.parent id
          let target ← CertificateInput.parent id
          let selected ← witness fuel
          let claimed ← EqualityCertificateInput.clause fuel
          pure (.paramodulation source target selected claimed)
        else fail "unsupported: ordered equality certificate rule"
      expect ")"
      let (rest, finalId) ← legacyNodes fuel (nextId + 1)
      pure (step :: rest, finalId)

theorem disabled_nodes_eq_legacy (fuel nextId : Nat) :
    nodes fuel nextId = legacyNodes fuel nextId := by
  induction fuel generalizing nextId with
  | zero => rfl
  | succ fuel ih =>
    simp only [nodes, nodesWithEqualityFactoring, legacyNodes, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    simp only [nodes] at ih
    simp only [ih]

#print axioms disabled_nodes_eq_legacy
end Fang.EqualityOrderedCertificateInput