/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Role framing in which the role `assumption` is a premise. Before the role decoder reads a
   declaration, `relabelRole` replaces the kind of its role token, the fifth token of the record,
   when that kind is the word `assumption`, by the kind of `hypothesis`; span and raw text are
   kept. Every other declaration reaches the unchanged decoder unchanged. The frames below are
   the depth frames of `RoleFramerDepth` with that one step added: they are sound, the hashed
   frame equals the list frame. `AssumptionCompatibility` proves that, when the tokenized input
   contains no `assumption` token in a role position, the complete result equals the old frame's
   result, including errors. -/
import RoleFramerDepth

namespace Fang.TptpCandidate.Roles.Bundle.V3.Depth.Assumption
open FullFof Numeric

/-- The role word read as a premise. -/
def assumptionKind : FullFof.Kind := .legacy (.lower "assumption")

/-- The premise role it is read as. -/
def hypothesisKind : FullFof.Kind := .legacy (.lower "hypothesis")

/-- The fifth token is the role position of `Bytes.header?`. -/
def hasAssumptionRole : List FullFof.Token → Bool
  | _ :: _ :: _ :: _ :: role :: _ => decide (role.kind = assumptionKind)
  | _ => false

/-- Give an `assumption` role token the kind of `hypothesis`. Nothing else changes. -/
def relabelRole : List FullFof.Token → List FullFof.Token
  | first :: opening :: label :: comma :: role :: rest =>
    first :: opening :: label :: comma ::
      (if role.kind = assumptionKind then { role with kind := hypothesisKind } else role) :: rest
  | tokens => tokens

theorem relabelRole_of_false {tokens : List FullFof.Token} (absent : hasAssumptionRole tokens = false) :
    relabelRole tokens = tokens := by
  match tokens, absent with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | [_, _, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: role :: rest, absent =>
    have different : ¬ role.kind = assumptionKind := by
      simpa [hasAssumptionRole] using absent
    simp [relabelRole, different]

theorem relabelRole_length (tokens : List FullFof.Token) : (relabelRole tokens).length = tokens.length := by
  match tokens with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | [_, _, _, _] => rfl
  | _ :: _ :: _ :: _ :: role :: rest =>
    by_cases same : role.kind = assumptionKind <;> simp [relabelRole, same]

/-- The unchanged decoder refuses a declaration whose role token is `assumption`, as unsupported, at that token. -/
theorem declarationD_assumption {maxDepth : Nat} {seen : List Name} {endOffset : Nat} {tokens : List FullFof.Token}
    (present : hasAssumptionRole tokens = true) :
    ∃ token : FullFof.Token, token.kind = assumptionKind ∧
      Bytes.declarationD maxDepth seen endOffset tokens = .error ⟨.unsupported, token.start⟩ := by
  match tokens, present with
  | first :: opening :: label :: comma :: role :: rest, present =>
    have kind : role.kind = assumptionKind := by simpa [hasAssumptionRole] using present
    refine ⟨role, kind, ?_⟩
    have read : Bytes.readRole endOffset role = .error ⟨.unsupported, role.start⟩ := by
      unfold Bytes.readRole
      rw [kind]
      simp [assumptionKind, Bytes.roleOfName, Roles.classify, FullFof.failure, FullFof.offset]
    simp [Bytes.declarationD, Bytes.header?, read, bind, Except.bind]

/-- What the relabelled role token gives: a `hypothesis` entry, which the role policy classifies as a
    premise, whose original declaration is the one the unchanged body decoder reads from the
    axiom-patched header, with the role span of the original `assumption` token. -/
theorem declarationD_relabelled {maxDepth : Nat} {seen : List Name} {endOffset : Nat}
    {tokens : List FullFof.Token} {header : Bytes.Header} {value : Bytes.Entry} {rest : List FullFof.Token}
    (shape : Bytes.header? tokens = some header) (role : header.role.kind = assumptionKind)
    (success : Bytes.declarationD maxDepth seen endOffset (relabelRole tokens) = .ok (value, rest)) :
    value.role = .hypothesis ∧ Roles.classify value.role = .ok .premise ∧
      CnfBoolean.declarationD maxDepth seen endOffset header.patched = .ok (value.original, rest) ∧
      value.roleStart = header.role.start ∧ value.roleStop = header.role.stop := by
  have exact := Bytes.header_exact shape
  obtain ⟨first, opening, label, comma, roleToken, more⟩ := header
  simp only [Bytes.Header.tokens] at exact
  subst exact
  simp only at role
  obtain ⟨found, shapeFound, roleRun, _, originalRun, start, stop⟩ := Bytes.declarationD_witness success
  have relabelled : relabelRole (first :: opening :: label :: comma :: roleToken :: more) =
      first :: opening :: label :: comma :: { roleToken with kind := hypothesisKind } :: more := by
    simp [relabelRole, role]
  rw [relabelled] at shapeFound
  obtain ⟨k, o, n, c, r, m⟩ := found
  simp only [Bytes.Header.tokens, List.cons.injEq] at shapeFound
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := shapeFound
  have hypothesis : value.role = .hypothesis := by
    unfold Bytes.readRole at roleRun
    simp [hypothesisKind, Bytes.roleOfName, Roles.classify, pure, Except.pure] at roleRun
    exact roleRun.symm
  refine ⟨hypothesis, by simp [hypothesis, Roles.classify], ?_, start, stop⟩
  simpa [Bytes.Header.patched] using originalRun

/-! The list frame. -/

/-- `Depth.formulaRecord` with the role token relabelled before the role decoder. -/
def formulaRecordA (maxDepth : Nat) (seen : List Name) (endOffset : Nat) (pieces : List Coverage.FramerV2.Piece) :
    Except Error Bytes.Entry :=
  match Coverage.FramerV2.nameGuard pieces with
  | .error problem => .error problem
  | .ok () =>
    match Bytes.declarationD maxDepth seen endOffset
        (relabelRole ((Coverage.FramerV2.cutRecord pieces).1.map Coverage.FramerV2.coreToken)) with
    | .error problem => .error problem
    | .ok (value, rest) =>
      if !rest.isEmpty then .error ⟨.invalid, (rest.head?.map FullFof.Token.start).getD endOffset⟩
      else if !Coverage.FramerV2.objectsWellUsed value.original then .error ⟨.invalid, value.original.start⟩
      else match (Coverage.FramerV2.cutRecord pieces).2 with
        | none => .ok value
        | some annotationPieces => match Coverage.FramerV2.annotation annotationPieces with
          | .error problem => .error problem
          | .ok () => .ok value

theorem formulaRecordA_sound {maxDepth : Nat} {seen : List Name} {endOffset : Nat}
    {pieces : List Coverage.FramerV2.Piece} {value : Bytes.Entry}
    (success : formulaRecordA maxDepth seen endOffset pieces = .ok value) : RoleDecoded value := by
  cases guard : Coverage.FramerV2.nameGuard pieces with
  | error problem => simp [formulaRecordA, guard] at success
  | ok done =>
    cases decoded : Bytes.declarationD maxDepth seen endOffset
        (relabelRole ((Coverage.FramerV2.cutRecord pieces).1.map Coverage.FramerV2.coreToken)) with
    | error problem => simp [formulaRecordA, guard, decoded] at success
    | ok pair =>
      obtain ⟨found, rest⟩ := pair
      by_cases empty : rest.isEmpty = true
      · by_cases used : Coverage.FramerV2.objectsWellUsed found.original = true
        · have same : found = value := by
            cases annotationAt : (Coverage.FramerV2.cutRecord pieces).2 with
            | none =>
              simp [formulaRecordA, guard, decoded, empty, used, annotationAt] at success
              exact success
            | some annotationPieces =>
              cases annotated : Coverage.FramerV2.annotation annotationPieces with
              | error problem =>
                simp [formulaRecordA, guard, decoded, empty, used, annotationAt, annotated] at success
              | ok finished =>
                simp [formulaRecordA, guard, decoded, empty, used, annotationAt, annotated] at success
                exact success
          subst same
          have restNil : rest = [] := List.isEmpty_iff.mp empty
          subst restNil
          exact ⟨maxDepth, seen, endOffset, _, decoded, used⟩
        · simp [formulaRecordA, guard, decoded, empty, used] at success
      · simp [formulaRecordA, guard, decoded, empty] at success

/-- One record: the old result, or the old record refused an `assumption` role token as unsupported. -/
theorem formulaRecordA_eq_or (maxDepth : Nat) (seen : List Name) (endOffset : Nat)
    (pieces : List Coverage.FramerV2.Piece) :
    formulaRecordA maxDepth seen endOffset pieces = formulaRecord maxDepth seen endOffset pieces ∨
      ∃ token : FullFof.Token, token.kind = assumptionKind ∧
        formulaRecord maxDepth seen endOffset pieces = .error ⟨.unsupported, token.start⟩ := by
  cases guard : Coverage.FramerV2.nameGuard pieces with
  | error problem => left; simp [formulaRecordA, formulaRecord, guard]
  | ok done =>
    cases present : hasAssumptionRole ((Coverage.FramerV2.cutRecord pieces).1.map Coverage.FramerV2.coreToken) with
    | false =>
      left
      simp only [formulaRecordA, formulaRecord, guard, relabelRole_of_false present]
      rfl
    | true =>
      right
      obtain ⟨token, kind, refused⟩ := declarationD_assumption (maxDepth := maxDepth) (seen := seen)
        (endOffset := endOffset) present
      exact ⟨token, kind, by simp [formulaRecord, guard, refused]⟩

/-- `Depth.statements` with `formulaRecordA`. -/
def statementsA (limit maxDepth : Nat) : Nat → List Name → Nat → List Coverage.FramerV2.Piece →
    Except Error (List RoleStatement)
  | 0, _, endOffset, _ => .error ⟨.resource, endOffset⟩
  | _ + 1, _, _, [] => .ok []
  | fuel + 1, seen, endOffset, first :: more =>
    if seen.length ≥ limit then .error ⟨.resource, first.start⟩
    else
      let split := Coverage.FramerV2.splitStatement 0 [] (first :: more)
      match Coverage.FramerV2.keyword split.1 with
      | some "include" =>
        match Coverage.FramerV2.directive split.1 with
        | .error problem => .error problem
        | .ok (parts, selection) =>
          match statementsA limit maxDepth fuel seen endOffset split.2 with
          | .error problem => .error problem
          | .ok tail => .ok (.directive parts selection :: tail)
      | some "tpi" => .error ⟨.unsupported, first.start⟩
      | _ =>
        match formulaRecordA maxDepth seen endOffset split.1 with
        | .error problem => .error problem
        | .ok value =>
          match statementsA limit maxDepth fuel (value.original.name :: seen) endOffset split.2 with
          | .error problem => .error problem
          | .ok tail => .ok (.formula value :: tail)

def frameFileA (limit maxDepth : Nat) (tokenize : V2.Tokenizer) (bytes : List UInt8) (maximum : Nat) :
    Except Error (List RoleStatement) :=
  match tokenize bytes maximum with
  | .error problem => .error problem
  | .ok pieces => statementsA limit maxDepth (pieces.length + 1) [] bytes.length pieces

/-- The specification frame: the list framer of `RoleFramerDepth` with `formulaRecordA`. -/
def frameBundleA (limit maxDepth : Nat) (tokenize : V2.Tokenizer) :
    List (Coverage.Key × List UInt8) → Nat → Except Error RoleBundle
  | [], _ => .ok []
  | (key, bytes) :: rest, maximum =>
    match frameFileA limit maxDepth tokenize bytes maximum with
    | .error problem => .error problem
    | .ok framed => match frameBundleA limit maxDepth tokenize rest maximum with
      | .error problem => .error problem
      | .ok others => .ok (⟨key, framed⟩ :: others)

theorem statementsA_sound (limit maxDepth : Nat) : ∀ fuel seen endOffset pieces result,
    statementsA limit maxDepth fuel seen endOffset pieces = .ok result →
      ∀ value, RoleStatement.formula value ∈ result → RoleDecoded value := by
  intro fuel
  induction fuel with
  | zero => intro seen endOffset pieces result success; simp [statementsA] at success
  | succ fuel ih =>
    intro seen endOffset pieces result success value member
    cases pieces with
    | nil =>
      simp only [statementsA, Except.ok.injEq] at success
      subst success
      simp at member
    | cons first more =>
      simp only [statementsA] at success
      split at success
      · cases success
      · split at success
        · split at success
          · cases success
          · split at success
            · cases success
            · rename_i tail later
              simp only [Except.ok.injEq] at success
              subst success
              rcases List.mem_cons.mp member with same | inTail
              · cases same
              · exact ih _ _ _ _ later value inTail
        · cases success
        · split at success
          · cases success
          · rename_i found recorded
            split at success
            · cases success
            · rename_i tail later
              simp only [Except.ok.injEq] at success
              subst success
              rcases List.mem_cons.mp member with same | inTail
              · cases same
                exact formulaRecordA_sound recorded
              · exact ih _ _ _ _ later value inTail

theorem frameBundleA_sound (limit maxDepth : Nat) (tokenize : V2.Tokenizer) :
    FrameSound (frameBundleA limit maxDepth tokenize) := by
  intro files maximum bundle success
  induction files generalizing bundle with
  | nil => simp only [frameBundleA, Except.ok.injEq] at success; subst success; simp [SoundBundle]
  | cons first rest ih =>
    obtain ⟨key, bytes⟩ := first
    simp only [frameBundleA] at success
    split at success
    · cases success
    · rename_i framed framedAt
      split at success
      · cases success
      · rename_i others tail
        simp only [Except.ok.injEq] at success
        subst success
        intro file member value present
        rcases List.mem_cons.mp member with same | later
        · subst same
          unfold frameFileA at framedAt
          split at framedAt
          · cases framedAt
          · exact statementsA_sound limit maxDepth _ _ _ _ _ framedAt value present
        · exact ih tail file later value present

/-- A weak unsupported-error witness used by the compatibility proof below. The token is not
    tied to the input. `AssumptionCompatibility` supplies the source-linked guarantee. -/
def AssumptionRefusal {α : Type} (result : Except Error α) : Prop :=
  ∃ token : FullFof.Token, token.kind = assumptionKind ∧ result = .error ⟨.unsupported, token.start⟩

theorem statementsA_eq_or (limit maxDepth : Nat) : ∀ fuel seen endOffset pieces,
    statementsA limit maxDepth fuel seen endOffset pieces = statements limit maxDepth fuel seen endOffset pieces ∨
      AssumptionRefusal (statements limit maxDepth fuel seen endOffset pieces)
  | 0, _, _, _ => by left; rfl
  | _ + 1, _, _, [] => by left; rfl
  | fuel + 1, seen, endOffset, first :: more => by
    simp only [statementsA, statements]
    split
    · left; rfl
    · generalize Coverage.FramerV2.keyword (Coverage.FramerV2.splitStatement 0 [] (first :: more)).1 = word
      by_cases isInclude : word = some "include"
      · subst isInclude
        cases Coverage.FramerV2.directive (Coverage.FramerV2.splitStatement 0 [] (first :: more)).1 with
        | error problem => left; rfl
        | ok pair =>
          rcases statementsA_eq_or limit maxDepth fuel seen endOffset
              (Coverage.FramerV2.splitStatement 0 [] (first :: more)).2 with same | ⟨token, kind, refused⟩
          · left
            rw [same]; rfl
          · right
            refine ⟨token, kind, ?_⟩
            rw [refused]; rfl
      · by_cases isTpi : word = some "tpi"
        · subst isTpi; left; rfl
        · -- Reduce the old (right) match first: flip the equation so that its match comes first.
          refine Or.imp_left Eq.symm ?_
          split
          · contradiction
          · contradiction
          · refine Or.imp_left Eq.symm ?_
            split
            · contradiction
            · contradiction
            · rcases formulaRecordA_eq_or maxDepth seen endOffset
                (Coverage.FramerV2.splitStatement 0 [] (first :: more)).1 with same | ⟨token, kind, refused⟩
              · rw [same]
                cases formulaRecord maxDepth seen endOffset (Coverage.FramerV2.splitStatement 0 [] (first :: more)).1 with
                | error problem => left; rfl
                | ok value =>
                  simp only
                  rcases statementsA_eq_or limit maxDepth fuel (value.original.name :: seen) endOffset
                      (Coverage.FramerV2.splitStatement 0 [] (first :: more)).2 with tail | ⟨token, kind, refused⟩
                  · left; rw [tail]; rfl
                  · right; exact ⟨token, kind, by rw [refused]⟩
              · right
                exact ⟨token, kind, by rw [refused]⟩

theorem frameBundleA_eq_or (limit maxDepth : Nat) (tokenize : V2.Tokenizer) :
    ∀ (files : List (Coverage.Key × List UInt8)) (maximum : Nat),
      frameBundleA limit maxDepth tokenize files maximum = frameBundle limit maxDepth tokenize files maximum ∨
        AssumptionRefusal (frameBundle limit maxDepth tokenize files maximum)
  | [], _ => by left; rfl
  | (key, bytes) :: rest, maximum => by
    simp only [frameBundleA, frameBundle, frameFileA, frameFile]
    cases tokenize bytes maximum with
    | error problem => left; rfl
    | ok pieces =>
      simp only
      rcases statementsA_eq_or limit maxDepth (pieces.length + 1) [] bytes.length pieces with same | ⟨token, kind, refused⟩
      · rw [same]
        cases statements limit maxDepth (pieces.length + 1) [] bytes.length pieces with
        | error problem => left; rfl
        | ok framed =>
          simp only
          rcases frameBundleA_eq_or limit maxDepth tokenize rest maximum with tail | ⟨token, kind, refused⟩
          · left; rw [tail]; rfl
          · right; exact ⟨token, kind, by rw [refused]⟩
      · right; exact ⟨token, kind, by rw [refused]⟩

/-! The hashed frame the native checker runs. -/

def formulaRecordHashedA (maxDepth : Nat) (isSeen : Name → Bool) (endOffset : Nat)
    (pieces : List Coverage.FramerV2.Piece) : Except Error Bytes.Entry :=
  match Coverage.FramerV2.nameGuard pieces with
  | .error problem => .error problem
  | .ok () =>
    let tokens := relabelRole ((Coverage.FramerV2.cutRecord pieces).1.map Coverage.FramerV2.coreToken)
    match Bytes.declarationSeenCD maxDepth isSeen endOffset tokens tokens.length with
    | .error problem => .error problem
    | .ok (value, rest, _) =>
      if !rest.isEmpty then .error ⟨.invalid, (rest.head?.map FullFof.Token.start).getD endOffset⟩
      else if !Coverage.FramerV2.objectsWellUsed value.original then .error ⟨.invalid, value.original.start⟩
      else match (Coverage.FramerV2.cutRecord pieces).2 with
        | none => .ok value
        | some annotationPieces => match Coverage.FramerV2.annotation annotationPieces with
          | .error problem => .error problem
          | .ok () => .ok value

theorem formulaRecordHashedA_eq {maxDepth : Nat} {isSeen : Name → Bool} {seen : List Name}
    (same : ∀ label, isSeen label = seen.contains label) (endOffset : Nat) (pieces : List Coverage.FramerV2.Piece) :
    formulaRecordHashedA maxDepth isSeen endOffset pieces = formulaRecordA maxDepth seen endOffset pieces := by
  unfold formulaRecordHashedA formulaRecordA
  cases Coverage.FramerV2.nameGuard pieces with
  | error problem => rfl
  | ok done =>
    simp only
    rw [Bytes.declarationSeenCD_eq same, Bytes.declarationCD_eq rfl]
    cases Bytes.declarationD maxDepth seen endOffset
        (relabelRole ((Coverage.FramerV2.cutRecord pieces).1.map Coverage.FramerV2.coreToken)) with
    | error problem => rfl
    | ok pair => rfl

def statementsHashedA (limit maxDepth : Nat) : Nat → Std.HashSet Name → Nat → Nat → List Coverage.FramerV2.Piece →
    Except Error (List RoleStatement)
  | 0, _, _, endOffset, _ => .error ⟨.resource, endOffset⟩
  | _ + 1, _, _, _, [] => .ok []
  | fuel + 1, seen, seenCount, endOffset, first :: more =>
    if seenCount ≥ limit then .error ⟨.resource, first.start⟩
    else
      let split := Coverage.FramerV2.splitStatementFast 0 [] (first :: more)
      match Coverage.FramerV2.keyword split.1 with
      | some "include" =>
        match Coverage.FramerV2.directive split.1 with
        | .error problem => .error problem
        | .ok (parts, selection) =>
          match statementsHashedA limit maxDepth fuel seen seenCount endOffset split.2 with
          | .error problem => .error problem
          | .ok tail => .ok (.directive parts selection :: tail)
      | some "tpi" => .error ⟨.unsupported, first.start⟩
      | _ =>
        match formulaRecordHashedA maxDepth (fun label => seen.contains label) endOffset split.1 with
        | .error problem => .error problem
        | .ok value =>
          match statementsHashedA limit maxDepth fuel (seen.insert value.original.name) (seenCount + 1) endOffset
              split.2 with
          | .error problem => .error problem
          | .ok tail => .ok (.formula value :: tail)

theorem statementsHashedA_eq (limit maxDepth : Nat) : ∀ fuel (set : Std.HashSet Name) seen seenCount endOffset pieces,
    (∀ label, set.contains label = seen.contains label) → seenCount = seen.length →
    statementsHashedA limit maxDepth fuel set seenCount endOffset pieces =
      statementsA limit maxDepth fuel seen endOffset pieces
  | 0, _, _, _, _, _, _, _ => by
    unfold statementsHashedA statementsA
    rfl
  | _ + 1, _, _, _, _, [], _, _ => by
    unfold statementsHashedA statementsA
    rfl
  | fuel + 1, set, seen, seenCount, endOffset, first :: more, members, counted => by
    subst counted
    unfold statementsHashedA statementsA
    simp only [Coverage.FramerV2.splitStatementFast_eq, List.reverse_nil, formulaRecordHashedA_eq members,
      statementsHashedA_eq limit maxDepth fuel set seen seen.length endOffset _ members rfl]
    split
    · rfl
    · split
      · rfl
      · rfl
      · cases formulaRecordA maxDepth seen endOffset (Coverage.FramerV2.splitStatement 0 [] (first :: more)).1 with
        | error problem => rfl
        | ok value =>
          simp only
          rw [statementsHashedA_eq limit maxDepth fuel (set.insert value.original.name) (value.original.name :: seen)
            (seen.length + 1) endOffset _ (contains_insert_cons members value.original.name) (by simp)]

def frameFileHashedA (limit maxDepth : Nat) (bytes : List UInt8) (maximum : Nat) : Except Error (List RoleStatement) :=
  match V2.fast bytes maximum with
  | .error problem => .error problem
  | .ok pieces => statementsHashedA limit maxDepth (pieces.length + 1) {} 0 bytes.length pieces

/-- The frame of the native checker. -/
def frameBundleHashedA (limit maxDepth : Nat) : List (Coverage.Key × List UInt8) → Nat → Except Error RoleBundle
  | [], _ => .ok []
  | (key, bytes) :: rest, maximum =>
    match frameFileHashedA limit maxDepth bytes maximum with
    | .error problem => .error problem
    | .ok framed => match frameBundleHashedA limit maxDepth rest maximum with
      | .error problem => .error problem
      | .ok others => .ok (⟨key, framed⟩ :: others)

theorem frameFileHashedA_eq (limit maxDepth : Nat) (bytes : List UInt8) (maximum : Nat) :
    frameFileHashedA limit maxDepth bytes maximum = frameFileA limit maxDepth V2.gated bytes maximum := by
  unfold frameFileHashedA frameFileA
  rw [V2.fast_eq_gated]
  cases V2.gated bytes maximum with
  | error problem => rfl
  | ok pieces => exact statementsHashedA_eq limit maxDepth _ {} [] 0 _ _ (by intro label; simp) rfl

/-- The hashed frame is the list specification frame with the gated tokenizer. -/
theorem frameBundleHashedA_eq (limit maxDepth : Nat) :
    frameBundleHashedA limit maxDepth = frameBundleA limit maxDepth V2.gated := by
  funext files maximum
  induction files with
  | nil => rfl
  | cons first rest ih =>
    obtain ⟨key, bytes⟩ := first
    simp only [frameBundleHashedA, frameBundleA, frameFileHashedA_eq, ih]

theorem frameBundleHashedA_sound (limit maxDepth : Nat) : FrameSound (frameBundleHashedA limit maxDepth) := by
  rw [frameBundleHashedA_eq]
  exact frameBundleA_sound limit maxDepth V2.gated

/-- A changed result implies an old unsupported error. See `AssumptionCompatibility` for the
    stronger equality guarantee on inputs without an actual assumption role token. -/
theorem frameBundleHashedA_eq_or (limit maxDepth : Nat) (files : List (Coverage.Key × List UInt8)) (maximum : Nat) :
    frameBundleHashedA limit maxDepth files maximum = frameBundleHashed limit maxDepth files maximum ∨
      AssumptionRefusal (frameBundleHashed limit maxDepth files maximum) := by
  rw [frameBundleHashedA_eq, frameBundleHashed_eq]
  exact frameBundleA_eq_or limit maxDepth V2.gated files maximum

/-- A successful old frame gives the same bundle. -/
theorem frameBundleHashedA_of_ok {limit maxDepth : Nat} {files : List (Coverage.Key × List UInt8)} {maximum : Nat}
    {bundle : RoleBundle} (old : frameBundleHashed limit maxDepth files maximum = .ok bundle) :
    frameBundleHashedA limit maxDepth files maximum = .ok bundle := by
  rcases frameBundleHashedA_eq_or limit maxDepth files maximum with same | ⟨token, _, refused⟩
  · rw [same, old]
  · rw [old] at refused; cases refused

/-- The specification frames agree on the same terms. -/
theorem frameBundleA_of_ok {limit maxDepth : Nat} {tokenize : V2.Tokenizer} {files : List (Coverage.Key × List UInt8)}
    {maximum : Nat} {bundle : RoleBundle} (old : frameBundle limit maxDepth tokenize files maximum = .ok bundle) :
    frameBundleA limit maxDepth tokenize files maximum = .ok bundle := by
  rcases frameBundleA_eq_or limit maxDepth tokenize files maximum with same | ⟨token, _, refused⟩
  · rw [same, old]
  · rw [old] at refused; cases refused

end Fang.TptpCandidate.Roles.Bundle.V3.Depth.Assumption
