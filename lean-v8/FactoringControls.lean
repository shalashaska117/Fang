import ExpandedEnvelope
import LegacyCompatibility

open Fang Fang.Equality Fang.TptpCandidate.FullFof.Integration

private def a : Term := .app 1 []
private def b : Term := .app 2 []
private def c : Term := .app 3 []
private def f (term : Term) : Term := .app 0 [term]
private def positive (left right : Term) : Equality.Literal := ⟨true, .equal left right⟩
private def negative (left right : Term) : Equality.Literal := ⟨false, .equal left right⟩

def problem : Equality.Problem :=
  [[positive (f (.var 9)) a, positive (f (.var 7)) b], [positive a b], [negative (f c) b]]

def proof : String := "(fang-proof 8
 (preprocessing expanded-fof-equality-skolem-distributive-v1)
 (input 0 0)
 (input 1 1)
 (input 2 2)
 (eq-factor 3 0 (clause) (clause (pos (eq (f 0 (v 7)) (f 2))))
   (f 0 (v 9)) (f 1) (f 0 (v 7)) (f 2)
   (subst (7 (f 3)) (9 (f 3)))
   (clause (neg (eq (f 1) (f 2))) (pos (eq (f 0 (f 3)) (f 2)))))
 (paramodulate 4 1 3 0 0 (equality-left) (path) forward (subst)
   (clause (neg (eq (f 2) (f 2))) (pos (eq (f 0 (f 3)) (f 2)))))
 (eq-resolve 5 4 (clause) (clause (pos (eq (f 0 (f 3)) (f 2))))
   (f 2) (f 2) (subst) (clause (pos (eq (f 0 (f 3)) (f 2)))))
 (resolve 6 5 0 2 0 (subst) (clause))
 (final 6))"

private def accepted (text : String) : Bool :=
  (checkProblem problem [1,0,0,0] [] text).toOption.isSome

private def expect (label : String) (condition : Bool) : IO Unit := do
  unless condition do throw (IO.userError s!"FAIL {label}")
  IO.println s!"PASS {label}"

def main : IO Unit := do
  expect "complete refutation with equality factoring, paramodulation and equality resolution" (accepted proof)
  expect "wrong claimed disequality" (!accepted (proof.replace "(neg (eq (f 1) (f 2)))" "(neg (eq (f 1) (f 1)))"))
  expect "future parent" (!accepted (proof.replace "(eq-factor 3 0" "(eq-factor 3 3"))
  expect "nonsequential node" (!accepted (proof.replace "(eq-factor 3 0" "(eq-factor 4 0"))
  expect "trailing tokens" (!accepted (proof ++ " junk"))
  expect "signature rejects missing constant" ((checkProblem problem [1,0,0] [] proof).toOption.isNone)
  let legacy := proof.replace "fang-proof 8" "fang-proof 5" |>.replace
    "expanded-fof-equality-skolem-distributive-v1" "identity-cnf-equality-v1"
  expect "legacy dialect rejects new inference" ((EqualityOrderedCertificateInput.decode legacy).toOption.isNone)

  let parent := [positive a b, positive a c]
  let claimed := [negative b c, positive a c]
  let good : Ordered.Step := .equalityFactoring 0 [] [positive a c] a b a c [] claimed
  expect "direct rule accepted" ((Ordered.checkStep [] [parent] good).toOption == some claimed)
  let absent : Ordered.Step := .equalityFactoring 0 [] [positive a c] a b a b [] claimed
  expect "removed occurrence cannot serve as retained equation" ((Ordered.checkStep [] [parent] absent).toOption.isNone)
  let wrongPolarity : Ordered.Step := .equalityFactoring 0 [] [positive a c] a b a c [] claimed
  expect "negative first equation rejected" ((Ordered.checkStep [] [[negative a b, positive a c]] wrongPolarity).toOption.isNone)
  expect "array and list direct results agree" ((Ordered.arrayStep #[] #[parent] good).toOption == (Ordered.checkStep [] [parent] good).toOption)
