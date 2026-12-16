/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Trusted verifier of the kernel-mode EPR route, fifth design, run with `lean --run`. Nothing it
   decides is read from generated text or from a Lean log:
   - the generated module's compiled constants are read from its .olean and replayed through the
     kernel on top of the pinned imports; the imports are loaded without environment extensions
     (`loadExts := false`), so no instance, macro, notation, attribute or precomputed axiom table of
     any module is loaded;
   - the claim is built here as an `Expr` from fully qualified constant names, the input bytes the
     wrapper writes to standard input and, for a goal, the index asked for and the item the module
     names; the generated theorem's type, with the generated definitions it names unfolded and the
     `have` bindings of long list literals substituted, must be exactly the claim's meaning;
   - for a goal, the claim also states that the pinned front end selects that item for that index
     (`FangEprKernelFront.goal`, which takes the index-th entry of `goalItems`), proved by the
     module's `front_eq` and `item_eq`;
   - the kernel must accept `EprKernelVerify.claim : <claim> := <proof>`;
   - `Lean.collectAxioms` on that claim, which walks every body it reaches, pinned and generated,
     must stay within propext, Classical.choice and Quot.sound;
   - every project constant of the claim must come from its owner module, and its declaration is
     printed in full, so the wrapper can compare it with the rendering recorded when the build was
     pinned.
   It prints every loaded module with the file it was read from, the claim's project constants,
   then one acceptance line with the claim and the SZS status it gives the whole file (`Theorem`
   only for the whole-file theorem of `--theorem`). With `--inventory` it prints the modules the
   allowed imports load and
   the rendering of every owner constant, for the pinned inventory. -/
import Lean

open Lean

namespace EprKernelVerify

/-- Modules the generated module may import. -/
def allowedImports : List Name :=
  [`Init, `FangEprKernelFront, `EqualityBridgeKernel, `QuantifiedKernelPrimitives,
   `TransformPrimitives, `RemovalPrimitives, `EprNamingPrimitives, `EprNamedBlocks, `ModelEntries]

/-- The project constants a claim may name, each with the only module it may come from. -/
def owners : List (Name × Name) :=
  [(`Fang.TptpCandidate.Roles.Bundle.V3.ByteUnsatisfiable, `RoleMeaningLimit),
   (`Fang.TptpCandidate.Roles.Bundle.V3.GoalEntailed, `RoleMeaningLimit),
   (`Fang.TptpCandidate.Roles.Bundle.V3.ByteTheorem, `RoleMeaningLimit),
   (`Fang.TptpCandidate.Roles.Bundle.V3.ByteInputsSatisfiable, `ModelMeanings),
   (`Fang.TptpCandidate.Roles.Bundle.V3.GoalCountermodel, `ModelMeanings),
   (`Fang.TptpCandidate.Roles.Bundle.V3.Depth.frameBundleHashed, `RoleFramerDepth),
   (`Fang.NativeLimits.byteLimit, `NativeLimits),
   (`Fang.NativeLimits.declarationLimit, `NativeLimits),
   (`Fang.NativeLimits.formulaDepthLimit, `NativeLimits),
   (`Fang.TptpCandidate.Roles.Bundle.bundleFuel, `BundleRead),
   (`Fang.TptpCandidate.FullFof.Coverage.Key, `CoverageBundle),
   (`Fang.TptpCandidate.FullFof.Coverage.Key.mk, `CoverageBundle),
   (`Fang.TptpCandidate.FullFof.Coverage.Root.base, `CoverageBundle),
   (`Fang.TptpCandidate.FullFof.Coverage.Root.tptp, `CoverageBundle),
   (`FangEprKernelFront.goal, `FangEprKernelFront),
   (`FangEprKernelFront.Goal, `FangEprKernelFront),
   (`FangEprKernelFront.Goal.item, `FangEprKernelFront),
   (`Fang.TptpCandidate.Roles.Bundle.V3.Depth.Named.TaskError, `NamedRoleDepth)]

/-- The modules that define the claim's project constants. -/
def claimModules : List Name := (owners.map Prod.snd).eraseDups

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def claimName : Name := `EprKernelVerify.claim

/-- One sealed input file as the wrapper read it. -/
structure File where
  root : Name
  path : List String
  bytes : List UInt8

def hexDigit (c : Char) : Except String Nat :=
  if '0' ≤ c ∧ c ≤ '9' then .ok (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then .ok (c.toNat - 'a'.toNat + 10)
  else .error s!"invalid hex digit {c}"

def hexBytes : List Char → Except String (List UInt8)
  | [] => .ok []
  | high :: low :: rest => do
    let value := (← hexDigit high) * 16 + (← hexDigit low)
    return value.toUInt8 :: (← hexBytes rest)
  | [_] => .error "odd hex length"

/-- `root TAB path TAB hex` per line, as the wrapper writes it. -/
def parseFiles (text : String) : Except String (List File) := do
  let lines := (text.splitOn "\n").filter (· ≠ "")
  if lines.isEmpty then throw "no input files"
  lines.mapM fun line => do
    let [root, path, hex] := line.splitOn "\t" | throw "malformed input line"
    let root ← match root with
      | "base" => pure `Fang.TptpCandidate.FullFof.Coverage.Root.base
      | "tptp" => pure `Fang.TptpCandidate.FullFof.Coverage.Root.tptp
      | _ => throw "invalid root"
    return { root, path := path.splitOn "/", bytes := ← hexBytes hex.toList }

def listExpr (type : Expr) (items : List Expr) : Expr :=
  items.foldr (fun item tail => mkApp3 (mkConst ``List.cons [Level.zero]) type item tail)
    (mkApp (mkConst ``List.nil [Level.zero]) type)

def keyType : Expr := mkConst `Fang.TptpCandidate.FullFof.Coverage.Key
def bytesType : Expr := mkApp (mkConst ``List [Level.zero]) (mkConst ``UInt8)
def entryType : Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) keyType bytesType

/-- The files literal, built from the bytes and keys the wrapper read. -/
def filesExpr (files : List File) : Expr :=
  listExpr entryType <| files.map fun file =>
    let key := mkApp2 (mkConst `Fang.TptpCandidate.FullFof.Coverage.Key.mk) (mkConst file.root)
      (listExpr (mkConst ``String) (file.path.map mkStrLit))
    mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) keyType bytesType key
      (listExpr (mkConst ``UInt8) (file.bytes.map toExpr))

def frameExpr : Expr :=
  mkApp2 (mkConst `Fang.TptpCandidate.Roles.Bundle.V3.Depth.frameBundleHashed)
    (mkConst `Fang.NativeLimits.declarationLimit) (mkConst `Fang.NativeLimits.formulaDepthLimit)

/-- A meaning applied to the frame, the files literal, the byte limit and the fuel. -/
def place (name : Name) (files : Expr) : Expr :=
  mkApp4 (mkConst name) frameExpr files (mkConst `Fang.NativeLimits.byteLimit)
    (mkConst `Fang.TptpCandidate.Roles.Bundle.bundleFuel)

/-- A bundle item `(file, statement)` as Lean elaborates the literal pair. -/
def itemExpr (item : Nat × Nat) : Expr :=
  mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Nat)
    (mkNatLit item.1) (mkNatLit item.2)

def natLiteral? : Expr → Option Nat
  | .lit (.natVal value) => some value
  | .app (.app (.app (.const ``OfNat.ofNat [.zero]) (.const ``Nat [])) (.lit (.natVal value)))
      (.app (.const ``instOfNatNat []) (.lit (.natVal again))) =>
    if value == again then some value else none
  | _ => none

/-- The literal pair a generated item is equal to. -/
def itemLiteral? : Expr → Option (Nat × Nat)
  | .app (.app (.app (.app (.const ``Prod.mk [.zero, .zero]) (.const ``Nat [])) (.const ``Nat []))
      first) second => do
    return (← natLiteral? first, ← natLiteral? second)
  | _ => none

/-- Only the kinds the generator's declarations compile to are replayed: safe definitions, theorems
and axioms (an axiom is replayed so that the axiom check names it). -/
def generatedKind : ConstantInfo → Bool
  | .defnInfo value => value.safety == .safe
  | .thmInfo _ => true
  | .axiomInfo value => !value.isUnsafe
  | _ => false

/-- What the kernel objected to, without the environment it carries. -/
def describe : Kernel.Exception → String
  | .unknownConstant _ name => s!"unknown constant {name}"
  | .alreadyDeclared _ name => s!"{name} is already declared"
  | .declTypeMismatch .. => "declared type mismatch"
  | .declHasMVars _ name _ => s!"{name} has metavariables"
  | .declHasFVars _ name _ => s!"{name} has free variables"
  | .funExpected .. => "function expected"
  | .typeExpected .. => "type expected"
  | .letTypeMismatch .. => "let type mismatch"
  | .exprTypeMismatch .. => "type mismatch"
  | .appTypeMismatch .. => "application type mismatch"
  | .invalidProj .. => "invalid projection"
  | .thmTypeIsNotProp _ name _ => s!"the type of {name} is not a proposition"
  | .other message => message
  | .deterministicTimeout => "deterministic timeout"
  | .excessiveMemory => "excessive memory"
  | .deepRecursion => "deep recursion"
  | .interrupted => "interrupted"

/-- Replaces the module's own definitions in `e` by their values, a few rounds deep. -/
def unfoldModule (module : Std.HashMap Name ConstantInfo) (e : Expr) : Expr := Id.run do
  let mut current := e
  for _ in [0:8] do
    let next := current.replace fun sub =>
      match sub with
      | .const name [] =>
        match module[name]? with
        | some (.defnInfo value) => if value.levelParams.isEmpty then some value.value else none
        | _ => none
      | _ => none
    if next == current then return current
    current := next
  return current

/-- Substitutes let and `have` bindings and drops metadata in applications. Long list literals
elaborate to chunks bound by `have`; both steps keep the term definitionally equal. Results are
cached by term, so a chunk that occurs many times is processed once. -/
partial def zetaCached (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
  if let some done := (← get)[e]? then return done
  let result ← match e with
    | .letE _ _ value body _ => zetaCached (body.instantiate1 value)
    | .app function argument => return .app (← zetaCached function) (← zetaCached argument)
    | .mdata _ inner => zetaCached inner
    | other => pure other
  modify (·.insert e result)
  return result

def zeta (e : Expr) : Expr := (zetaCached e).run' {}

def moduleOf (env : Environment) (name : Name) : Option Name := do
  let index ← env.getModuleIdxFor? name
  env.header.moduleNames[index.toNat]?

/-! A declaration rendered in full on one line, for the pinned inventory. Metadata nodes are
rendered as their contents, since the kernel ignores them. -/

def renderLevel : Level → String
  | .zero => "z"
  | .succ level => s!"(s {renderLevel level})"
  | .max left right => s!"(max {renderLevel left} {renderLevel right})"
  | .imax left right => s!"(imax {renderLevel left} {renderLevel right})"
  | .param name => s!"(p {name})"
  | .mvar _ => "(mvar)"

def renderBinder : BinderInfo → String
  | .default => "d"
  | .implicit => "i"
  | .strictImplicit => "s"
  | .instImplicit => "c"

def renderLevels (levels : List Level) : String :=
  "[" ++ " ".intercalate (levels.map renderLevel) ++ "]"

partial def renderExpr : Expr → String
  | .bvar index => s!"(b {index})"
  | .fvar id => s!"(f {id.name})"
  | .mvar id => s!"(m {id.name})"
  | .sort level => s!"(S {renderLevel level})"
  | .const name levels => s!"(c {name} {renderLevels levels})"
  | .app function argument => s!"(a {renderExpr function} {renderExpr argument})"
  | .lam name type body binder =>
    s!"(L {name} {renderBinder binder} {renderExpr type} {renderExpr body})"
  | .forallE name type body binder =>
    s!"(P {name} {renderBinder binder} {renderExpr type} {renderExpr body})"
  | .letE name type value body nonDep =>
    s!"(E {name} {nonDep} {renderExpr type} {renderExpr value} {renderExpr body})"
  | .lit (.natVal value) => s!"(n {value})"
  | .lit (.strVal value) => s!"(t {value.quote})"
  | .mdata _ inner => renderExpr inner
  | .proj typeName index inner => s!"(J {typeName} {index} {renderExpr inner})"

def renderHints : ReducibilityHints → String
  | .opaque => "opaque"
  | .abbrev => "abbrev"
  | .regular height => s!"regular {height}"

def renderSafety : DefinitionSafety → String
  | .unsafe => "unsafe"
  | .safe => "safe"
  | .partial => "partial"

def renderInfo : ConstantInfo → String
  | .axiomInfo value => s!"axiom {value.levelParams} {renderExpr value.type} {value.isUnsafe}"
  | .defnInfo value =>
    s!"def {value.levelParams} {renderExpr value.type} {renderExpr value.value} {renderHints value.hints} {renderSafety value.safety} {value.all}"
  | .thmInfo value =>
    s!"theorem {value.levelParams} {renderExpr value.type} {renderExpr value.value} {value.all}"
  | .opaqueInfo value =>
    s!"opaque {value.levelParams} {renderExpr value.type} {renderExpr value.value} {value.isUnsafe} {value.all}"
  | .quotInfo value => s!"quot {value.levelParams} {renderExpr value.type}"
  | .inductInfo value =>
    s!"inductive {value.levelParams} {renderExpr value.type} {value.numParams} {value.numIndices} {value.all} {value.ctors} {value.numNested} {value.isRec} {value.isUnsafe} {value.isReflexive}"
  | .ctorInfo value =>
    s!"constructor {value.levelParams} {renderExpr value.type} {value.induct} {value.cidx} {value.numParams} {value.numFields} {value.isUnsafe}"
  | .recInfo value =>
    let rules := value.rules.map fun rule => s!"({rule.ctor} {rule.nfields} {renderExpr rule.rhs})"
    s!"recursor {value.levelParams} {renderExpr value.type} {value.all} {value.numParams} {value.numIndices} {value.numMotives} {value.numMinors} {rules} {value.k} {value.isUnsafe}"

structure Arguments where
  search : List System.FilePath
  olean : System.FilePath
  goal : Option Nat
  wholeFile : Bool
  model : Bool

def arguments : List String → Except String Arguments
  | ["--search", search, "--olean", olean, "--kind", kind, task] =>
    arguments' search olean kind [task]
  | ["--search", search, "--olean", olean, "--kind", kind, task, index] =>
    arguments' search olean kind [task, index]
  | _ => .error "usage: lean --run EprKernelVerify.lean --search DIR:... --olean FILE --kind (proof|model) (--inputs | --theorem | --goal N)"
where
  arguments' (search olean kind : String) (task : List String) : Except String Arguments := do
    let model ← match kind with
      | "proof" => pure false
      | "model" => pure true
      | _ => throw "invalid kind"
    let goal ← match task with
      | ["--inputs"] | ["--theorem"] => pure none
      | ["--goal", index] =>
        match index.toNat? with
        | some index => pure (some index)
        | none => throw "invalid goal index"
      | _ => throw "expected --inputs, --theorem or --goal N"
    let dirs := (search.splitOn ":").filter (· ≠ "")
    if dirs.isEmpty then throw "empty search path"
    return { search := dirs.map System.FilePath.mk, olean := olean, goal, model,
             wholeFile := task == ["--theorem"] }

/-- The toolchain of the running `lean`, whose `lib/lean` holds Init and Std; no PATH lookup. -/
def sysroot : IO System.FilePath := do
  let some root := (← IO.appDir).parent | throw <| IO.userError "cannot locate the toolchain"
  return root

partial def readAll (stream : IO.FS.Stream) (read : String := "") : IO String := do
  let line ← stream.getLine
  if line.isEmpty then return read else readAll stream (read ++ line)

/-- What is checked: the claim, the proof the kernel gets for it, and the printed label. -/
structure Claim where
  claim : Expr
  proof : Expr
  label : String
  /-- The SZS status the claim gives the whole file, `none` for a single conjecture's entailment. -/
  szs : String

def theoremOf (module : Std.HashMap Name ConstantInfo) (name : Name) : Except String TheoremVal := do
  let some (.thmInfo value) := module[name]? | throw s!"the generated module has no theorem {name}"
  unless value.levelParams.isEmpty do throw s!"{name} has universe parameters"
  return value

def goalType : Expr := mkConst `FangEprKernelFront.Goal
def taskError : Expr := mkConst `Fang.TptpCandidate.Roles.Bundle.V3.Depth.Named.TaskError
def itemType : Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Nat)

/-- The pinned front end's selection of goal `index` from the input bytes. -/
def selection (files : Expr) (index : Nat) : Expr :=
  mkApp4 (mkConst `FangEprKernelFront.goal) frameExpr files (mkConst `Fang.NativeLimits.byteLimit)
    (mkNatLit index)

/-- `selection = .ok g ∧ g.item = item`, for a term `g` (the loose bound variable 0 inside the
existential). -/
def selectedParts (files : Expr) (index : Nat) (item : Nat × Nat) (g : Expr) : Expr × Expr :=
  (mkApp3 (mkConst ``Eq [Level.one]) (mkApp2 (mkConst ``Except [Level.zero, Level.zero]) taskError goalType)
      (selection files index) (mkApp3 (mkConst ``Except.ok [Level.zero, Level.zero]) taskError goalType g),
    mkApp3 (mkConst ``Eq [Level.one]) itemType (mkApp (mkConst `FangEprKernelFront.Goal.item) g)
      (itemExpr item))

def selectedBody (files : Expr) (index : Nat) (item : Nat × Nat) (g : Expr) : Expr :=
  let (first, second) := selectedParts files index item g
  mkAnd first second

/-- `∃ g, FangEprKernelFront.goal frame files byteLimit index = .ok g ∧ g.item = item`: the item is
the one the pinned front end selects for the index, `(goalItems ...)[index]?` of the bundle. -/
def selected (files : Expr) (index : Nat) (item : Nat × Nat) : Expr :=
  mkApp2 (mkConst ``Exists [Level.one]) goalType
    (.lam `g goalType (selectedBody files index item (.bvar 0)) .default)

/-- The module's `front_eq` and `item_eq` prove `selected`, with its `front` as the witness, once
the index the module selected is checked to be the one asked for. -/
def selectedProof (module : Std.HashMap Name ConstantInfo) (normal : Expr → Expr) (files : Expr)
    (index : Nat) (item : Nat × Nat) : Except String Expr := do
  let frontEq ← theoremOf module `EprGeneratedFront.front_eq
  let some (_, _, right) := frontEq.type.eq? | throw "front_eq is not an equation"
  let some (_, left, _) := (normal frontEq.type).eq? | throw "front_eq is not an equation"
  unless left == selection files index do
    let asked := match left.getAppArgs.back? >>= natLiteral? with
      | some other => s!"goal {other}"
      | none => "another goal"
    throw s!"the module selects {asked} of the input bytes, not goal {index}"
  let .app _ witness := right | throw "front_eq does not name the selected goal"
  let itemEq ← theoremOf module `EprGeneratedFront.item_eq
  let (first, second) := selectedParts files index item witness
  return mkApp4 (mkConst ``Exists.intro [Level.one]) goalType
    (.lam `g goalType (selectedBody files index item (.bvar 0)) .default) witness
    (mkApp4 (mkConst ``And.intro) first second (mkConst frontEq.name) (mkConst itemEq.name))

/-- The literal item `item_eq` equates the module's goal with. -/
def itemOf (module : Std.HashMap Name ConstantInfo) (normal : Expr → Expr) :
    Except String (Nat × Nat) := do
  let itemEq ← theoremOf module `EprGeneratedFront.item_eq
  let some (_, _, right) := itemEq.type.eq? | throw "item_eq is not an equation"
  let some literal := itemLiteral? (normal right) | throw "item_eq does not name a literal item"
  return literal

/-- The claim for the task, from the input bytes and, for a goal, the index asked for and the item
the module names. The generated theorem's statement must be the claim up to unfolding generated
definitions. -/
def claimFor (goal : Option Nat) (wholeFile model : Bool) (module : Std.HashMap Name ConstantInfo)
    (files : Expr) : Except String Claim := do
  let normal := fun e => zeta (unfoldModule module e)
  let stated (name : Name) (claim : Expr) (label szs : String) : Except String Claim := do
    let value ← theoremOf module name
    unless normal value.type == claim do
      throw s!"the type of {name} is not the claim built from the input bytes"
    return { claim, proof := mkConst name, label, szs }
  if wholeFile then
    -- The whole-file theorem: every conjecture of the bundle is entailed. Only this claim gives
    -- SZS Theorem; the number of conjectures is part of its meaning, not taken from a listing.
    if model then throw "a countermodel gives no theorem"
    return ← stated `EprGeneratedFront.original_byte_theorem
      (place `Fang.TptpCandidate.Roles.Bundle.V3.ByteTheorem files) "ByteTheorem" "Theorem"
  match goal, model with
  | none, false =>
    stated `EprGeneratedFront.original_unsat
      (place `Fang.TptpCandidate.Roles.Bundle.V3.ByteUnsatisfiable files) "ByteUnsatisfiable"
      "Unsatisfiable"
  | none, true =>
    stated `EprGeneratedFront.original_satisfiable
      (place `Fang.TptpCandidate.Roles.Bundle.V3.ByteInputsSatisfiable files)
      "ByteInputsSatisfiable" "Satisfiable"
  | some index, true =>
    -- A countermodel of one conjecture refutes the conjunction of all of them.
    let item ← itemOf module normal
    let meaning := mkApp (place `Fang.TptpCandidate.Roles.Bundle.V3.GoalCountermodel files)
      (itemExpr item)
    let found ← stated `EprGeneratedFront.original_countermodel meaning "" ""
    let pick ← selectedProof module normal files index item
    let choice := selected files index item
    return { claim := mkAnd choice meaning
             proof := mkApp4 (mkConst ``And.intro) choice meaning pick found.proof
             label := s!"GoalCountermodel goal {index} item {item.1} {item.2}"
             szs := "CounterSatisfiable" }
  | some index, false =>
    -- `original_goal_entailed` is about `front.item`; `item_eq` equates it with a literal pair.
    let entailed ← theoremOf module `EprGeneratedFront.original_goal_entailed
    let itemEq ← theoremOf module `EprGeneratedFront.item_eq
    let some (type, left, right) := itemEq.type.eq? | throw "item_eq is not an equation"
    let item ← itemOf module normal
    let entailedPlace := place `Fang.TptpCandidate.Roles.Bundle.V3.GoalEntailed files
    unless normal entailed.type == mkApp entailedPlace (normal left) do
      throw "the type of EprGeneratedFront.original_goal_entailed is not the claim built from the input bytes"
    let meaning := mkApp entailedPlace (itemExpr item)
    let rewrite := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) type (mkSort Level.zero)
      left right entailedPlace (mkConst itemEq.name)
    let entails := mkApp4 (mkConst ``Eq.mp [Level.zero]) (mkApp entailedPlace left) meaning rewrite
      (mkConst entailed.name)
    let pick ← selectedProof module normal files index item
    let choice := selected files index item
    return { claim := mkAnd choice meaning
             proof := mkApp4 (mkConst ``And.intro) choice meaning pick entails
             label := s!"GoalEntailed goal {index} item {item.1} {item.2}"
             szs := "none" }

/-- The owner of each project constant of the claim; Init constants have none. -/
def claimConstants (imported : Environment) (claim : Expr) : Except String (List Name) := do
  let mut project : List Name := []
  for name in claim.getUsedConstants do
    let some owner := moduleOf imported name
      | throw s!"claim constant not from an imported module: {name}"
    match List.lookup name owners with
    | some expected =>
      unless owner == expected do throw s!"claim constant {name} comes from {owner}, not {expected}"
      project := name :: project
    | none =>
      unless owner.getRoot == `Init do throw s!"claim constant {name} comes from {owner}, not Init"
  return project.reverse

def check (args : List String) : IO String := do
  let options ← IO.ofExcept (arguments args)
  let files ← IO.ofExcept (parseFiles (← readAll (← IO.getStdin)))
  initSearchPath (← sysroot) options.search
  let (data, _) ← readModuleData options.olean
  for entry in data.imports do
    unless allowedImports.contains entry.module do
      throw <| IO.userError s!"import outside the pinned set: {entry.module}"
  let imports := (data.imports.map (·.module)).toList ++ claimModules
  let imported ← importModules (imports.eraseDups.map fun module => { module }).toArray {}
  let module : Std.HashMap Name ConstantInfo :=
    data.constants.foldl (fun map info => map.insert info.name info) {}
  if let some other := data.constants.find? (!generatedKind ·) then
    throw <| IO.userError s!"declaration kind outside the generated forms: {other.name}"
  -- Replay every constant of the generated module through the kernel, with Lean's own replay.
  let kernel ← imported.toKernelEnv.replay module
  let claim ← IO.ofExcept
    (claimFor options.goal options.wholeFile options.model module (filesExpr files))
  let project ← IO.ofExcept (claimConstants imported claim.claim)
  -- The kernel checks the claim with the proof built from the generated theorem.
  let declaration := Declaration.thmDecl
    { name := claimName, levelParams := [], type := claim.claim, value := claim.proof }
  let kernel ← match kernel.addDeclCore 0 0 declaration none with
    | .ok kernel => pure kernel
    | .error error => throw <| IO.userError s!"the kernel rejected the claim: {describe error}"
  let env := Environment.ofKernelEnv kernel
  let (axioms, _) ← (collectAxioms claimName : CoreM (Array Name)).toIO
    { fileName := "<epr-kernel-verify>", fileMap := default } { env }
  let axioms := axioms.toList
  if let some other := axioms.find? (!allowedAxioms.contains ·) then
    throw <| IO.userError s!"axiom outside the allow-list: {other}"
  for name in imported.header.moduleNames do
    IO.println s!"module\t{name}\t{← findOLean name}"
  for name in project do
    let some info := imported.find? name | throw <| IO.userError s!"claim constant missing: {name}"
    IO.println s!"constant\t{name}\t{renderInfo info}"
  return s!"accepted\t{claim.label}\t{claim.szs}\t{",".intercalate (axioms.map toString)}"

/-- `--inventory --search DIR:...`: every module the allowed imports and the claim modules load,
with the file each is read from, and the rendering of every owner constant. -/
def inventory (args : List String) : IO String := do
  let ["--search", search] := args
    | throw <| IO.userError "usage: lean --run EprKernelVerify.lean --inventory --search DIR:..."
  initSearchPath (← sysroot) ((search.splitOn ":").filter (· ≠ "") |>.map System.FilePath.mk)
  let modules := allowedImports.filter (· != `Init) ++ claimModules
  let env ← importModules (modules.eraseDups.map fun module => { module }).toArray {}
  for name in env.header.moduleNames do
    IO.println s!"module\t{name}\t{← findOLean name}"
  for (name, owner) in owners do
    unless moduleOf env name == some owner do
      throw <| IO.userError s!"owner constant {name} is not from {owner}"
    let some info := env.find? name | throw <| IO.userError s!"owner constant missing: {name}"
    IO.println s!"constant\t{name}\t{renderInfo info}"
  return s!"inventory\t{env.header.moduleNames.size}"

end EprKernelVerify

def main (args : List String) : IO UInt32 := do
  try
    let line ← match args with
      | "--inventory" :: rest => EprKernelVerify.inventory rest
      | _ => EprKernelVerify.check args
    IO.println line
    return 0
  catch error =>
    IO.eprintln s!"refused: {error}"
    return 1
