import EqualityLocal
import ExpandedEnvelope

open Fang Fang.Equality Fang.QuantifiedEqualityTstp

private def names : Body.Names :=
  ⟨[⟨"f", some 1⟩, ⟨"a", some 0⟩, ⟨"b", some 0⟩, ⟨"c", some 0⟩], [⟨"q", some 0⟩]⟩

private def a : Term := .app 1 []
private def b : Term := .app 2 []
private def c : Term := .app 3 []
private def f (t : Term) : Term := .app 0 [t]
private def eq (positive : Bool) (l r : Term) : Equality.Literal := ⟨positive, .equal l r⟩
private def q : Equality.Literal := ⟨true, .predicate ⟨0, []⟩⟩
private def parent : Equality.Clause := [q, eq true (f (.var 9)) a, eq true (f (.var 7)) b]
private def claimed : Equality.Clause := [eq false a b, q, eq true (f c) b]
private def step : Ordered.Step :=
  .equalityFactoring 0 [q] [eq true (f (.var 7)) b]
    (f (.var 9)) a (f (.var 7)) b [(9,c),(7,c)] claimed

private def expect (label : String) (condition : Bool) : IO Unit := do
  unless condition do throw (IO.userError s!"FAIL {label}")
  IO.println s!"PASS {label}"

def main : IO Unit := do
  expect "factoring preserves the residual predicate and equation"
    ((Ordered.checkStep [] [parent] step).toOption == some claimed)
  expect "metadata names the removed position, all four terms and exact substitution"
    ((Rows.stepInfo names step).toOption == some ("fang_equality_factoring",
      ["status(thm)", "literal(1)",
       "fang_equality_terms([fun(f,[var(9)]),fun(a,[]),fun(f,[var(7)]),fun(b,[])])",
       "fang_substitution([binding(9,fun(c,[])),binding(7,fun(c,[]))])"]))
  let rendered := Rows.inferenceRow names ["source"] "derived" step claimed
  expect "factoring row names its actual earlier parent"
    (rendered.toOption.isSome && (rendered.toOption.getD "").endsWith ",['source'])).\n")
  expect "missing parent label refuses export"
    ((Rows.inferenceRow names [] "derived" step claimed).toOption.isNone)
  let wrongArity : Body.Names := ⟨[⟨"f", some 2⟩, ⟨"a", some 0⟩, ⟨"b", some 0⟩, ⟨"c", some 0⟩], names.predicates⟩
  expect "wrong arity in a witness term refuses export" ((Rows.stepInfo wrongArity step).toOption.isNone)
  let missingSymbol : Body.Names := ⟨names.functions.take 2, names.predicates⟩
  expect "unknown witness symbol refuses export" ((Rows.stepInfo missingSymbol step).toOption.isNone)
  let quoted : Body.Names := ⟨[⟨"F'", some 1⟩, ⟨"a", some 0⟩, ⟨"b", some 0⟩, ⟨"c", some 0⟩], names.predicates⟩
  expect "quoted function names survive witness rendering"
    ((Rows.stepInfo quoted step).toOption.map (fun info => info.2[2]?) ==
      some (some "fang_equality_terms([fun('F\\'',[var(9)]),fun(a,[]),fun('F\\'',[var(7)]),fun(b,[])])"))

#print axioms Fang.QuantifiedEqualityTstp.Rows.equalityTerms_call
#print axioms Fang.QuantifiedEqualityTstp.Rows.stepInfo_correspondence
#print axioms Fang.QuantifiedEqualityTstp.Local.step_local
