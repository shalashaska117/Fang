/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   A predicate table given by its entries, for relations whose cell count passes the cell bound of `ModelCertificate`
   while the tuples they hold on are few:
     predicate NAME ARITY entries COUNT (A_1 ... A_ARITY) ...
   lists COUNT distinct tuples, each argument below the domain size; the predicate holds on them and nowhere else. It is
   read as a folded table whose every bound is the domain size, with an inner sparse table of default 0, so `Folded.read`
   and every theorem about folded tables give its meaning, and the join of `ModelJoin` decodes its entries. Instead of
   the cell bound, the layout has its own bounds: `maximumEntries` tuples and arity between 1 and `maximumEntryArity`,
   both checked before any tuple is read. No consumer expands it: the old check of `ModelEntries` never runs on a model
   with folded tables, and the parsers of `ModelCertificate`, `ModelCompact` and the exporter do not read the layout.
   `readCertificateJ` reads every certificate `readCertificateC` reads the same (`readCertificateJ_of_C`), and one
   without folded or entries tables exactly as `ModelCertificate` (`readCertificateJ_old`).
   This module imports no extracted code. -/
import ModelCompact

namespace Fang.TptpCandidate.FullFof.Model.Fast

open Fang.TptpCandidate.FullFof.Model

/-- Tuples an entries table may list. Under the 1 MiB certificate limit an arity-12 table holds about 25,000 tuples;
    65,536 fit only up to about arity 8. -/
def maximumEntries : Nat := 65536

/-- The largest arity of an entries table: checks that use the full step budget of the new check on a 12-ary table end
    within 37 s and on a 16-ary table take 68 s (evidence/bounds-v1), against the 60 s case limit behind `fastWork`. -/
def maximumEntryArity : Nat := 12

/-- The tuples of an entries table over `base` elements, after its arity and before its count. Both bounds refuse
    with the cell error, a resource refusal, before any tuple is read. -/
def parseEntries (base line arity : Nat) (tokens : List String) : Except CertificateError Folded :=
  if arity = 0 then .error (.syntax line "an entries table of positive arity")
  else if maximumEntryArity < arity then .error (.cells line)
  else
    match tokens with
    | countToken :: groups =>
      match parseNumber countToken with
      | some count =>
        if count ≤ maximumEntries then
          match sparseMixed line base (List.replicate arity base) false 0 count groups {} with
          | .ok exceptions => .ok ⟨List.replicate arity base, .sparse 0 exceptions⟩
          | .error problem => .error problem
        else .error (.cells line)
      | none => .error (.syntax line "count")
    | [] => .error (.syntax line "count")

theorem parseEntries_arity (base line arity : Nat) (tokens : List String) (large : maximumEntryArity < arity) :
    parseEntries base line arity tokens = .error (.cells line) := by
  have positive : arity ≠ 0 := by omega
  simp [parseEntries, positive, large]

theorem parseEntries_count (base line arity : Nat) (countToken : String) (groups : List String) (count : Nat)
    (positive : arity ≠ 0) (small : arity ≤ maximumEntryArity) (parsed : parseNumber countToken = some count)
    (large : maximumEntries < count) :
    parseEntries base line arity (countToken :: groups) = .error (.cells line) := by
  have notLarge : ¬ maximumEntryArity < arity := by omega
  have notSmall : ¬ count ≤ maximumEntries := by omega
  simp [parseEntries, positive, notLarge, parsed, notSmall]

/-- An accepted entries table is within both bounds and is a folded table with every bound the domain size and an
    inner sparse table of default 0. -/
theorem parseEntries_shape {base line arity : Nat} {tokens : List String} {folded : Folded}
    (parsed : parseEntries base line arity tokens = .ok folded) :
    1 ≤ arity ∧ arity ≤ maximumEntryArity ∧ folded.bounds = List.replicate arity base ∧
      ∃ exceptions : Std.HashMap Nat Nat, folded.inner = .sparse 0 exceptions := by
  unfold parseEntries at parsed
  split at parsed
  · cases parsed
  · split at parsed
    · cases parsed
    · split at parsed
      · split at parsed
        · split at parsed
          · split at parsed
            · rename_i exceptions _
              cases parsed
              exact ⟨by omega, by omega, rfl, exceptions, rfl⟩
            · cases parsed
          · cases parsed
        · cases parsed
      · cases parsed

/-- `parseTableC` of `ModelCompact` with the entries layout for predicates. -/
def parseTableJ (limits : Limits) (base line : Nat) (tokens : List String) : Except CertificateError CTableLine :=
  match tokens with
  | "predicate" :: nameToken :: arityToken :: "entries" :: rest =>
    match parseName nameToken, parseNumber arityToken with
    | none, _ => .error (.syntax line "hexadecimal name")
    | _, none => .error (.syntax line "arity")
    | some name, some arity =>
      match parseEntries base line arity rest with
      | .ok folded => .ok ⟨true, (name, arity), .folded folded⟩
      | .error problem => .error problem
  | _ => parseTableC limits base line tokens

/-- `addTablesC` with `parseTableJ`. -/
def addTablesJ (limits : Limits) (base : Nat) : Nat → List String → CParsed → Except CertificateError CParsed
  | _, [], _ => .error (.syntax 0 "end")
  | line, [text], parsed =>
    if text == "end" then .ok parsed else .error (.syntax line "end")
  | line, text :: rest, parsed =>
    match parseTableJ limits base line (words text) with
    | .error problem => .error problem
    | .ok entry =>
      let present := if entry.predicate then parsed.model.hasPredicate entry.key else parsed.model.hasFunction entry.key
      if present then .error (.duplicate line)
      else addTablesJ limits base (line + 1) rest
        ⟨parsed.model.add entry, parsed.tables ++ [(entry.predicate, entry.key, line)]⟩

/-- `parseModelC` with `addTablesJ`. -/
def parseModelJ (limits : Limits) (text : String) : Except CertificateError CParsed :=
  match text.splitOn "\n" with
  | header :: domainLine :: rest =>
    if header != "fang-model 1" then .error (.syntax 1 "fang-model 1")
    else match rest.getLast?, words domainLine with
      | some "", ["domain", sizeToken] =>
        match parseNumber sizeToken with
        | some size =>
          if size = 0 then .error (.syntax 2 "a domain of at least one element")
          else if size > limits.maximumDomain then .error (.domain size)
          else addTablesJ limits size 3 rest.dropLast ⟨⟨⟨size - 1, {}, {}⟩, {}, {}⟩, []⟩
        | none => .error (.syntax 2 "domain size")
      | some "", _ => .error (.syntax 2 "domain N")
      | _, _ => .error (.syntax 0 "a final newline")
  | _ => .error (.syntax 1 "fang-model 1")

/-- No table line uses the folded or the entries layout. -/
def oldFormatJ (text : String) : Bool :=
  (text.splitOn "\n").all fun line => (words line)[3]? != some "folded" && (words line)[3]? != some "entries"

/-- Some line uses the entries layout. -/
def hasEntries (text : String) : Bool :=
  (text.splitOn "\n").any fun line => (words line)[3]? == some "entries"

/-- `readCertificateC` first; only a certificate it refuses and that has an entries line is read again with the
    entries layout. Every certificate `readCertificateC` reads is read the same (`readCertificateJ_of_C`), so the
    exporter, which reads with `readCertificateC`, reads the model this check accepted. -/
def readCertificateJ (limits : Limits) (text : String) (statements : List Formula) :
    Except CertificateError CModel :=
  match readCertificateC limits text statements with
  | .ok model => .ok model
  | .error problem =>
    if hasEntries text then
      match parseModelJ limits text with
      | .error problem => .error problem
      | .ok parsed =>
        match coverageC statements parsed with
        | .error problem => .error problem
        | .ok () => .ok parsed.model
    else .error problem

theorem readCertificateJ_of_C {limits : Limits} {text : String} {statements : List Formula} {model : CModel}
    (read : readCertificateC limits text statements = .ok model) :
    readCertificateJ limits text statements = .ok model := by
  unfold readCertificateJ
  rw [read]

/-- Without an entries line the reader is `readCertificateC`, errors included. -/
theorem readCertificateJ_noEntries {limits : Limits} {text : String} {statements : List Formula}
    (none : hasEntries text = false) :
    readCertificateJ limits text statements = readCertificateC limits text statements := by
  unfold readCertificateJ
  cases readCertificateC limits text statements <;> simp [none]

/-- A certificate without folded or entries tables has no folded tables. -/
theorem oldFormatJ_old {text : String} (old : oldFormatJ text = true) : oldFormat text = true := by
  simp only [oldFormatJ, List.all_eq_true, Bool.and_eq_true] at old
  simp only [oldFormat, List.all_eq_true]
  intro line member
  exact (old line member).1

theorem oldFormatJ_noEntries {text : String} (old : oldFormatJ text = true) : hasEntries text = false := by
  simp only [oldFormatJ, List.all_eq_true, Bool.and_eq_true] at old
  simp only [hasEntries, List.any_eq_false]
  intro line member same
  have := (old line member).2
  simp_all

theorem readCertificateJ_old {limits : Limits} {text : String} {statements : List Formula}
    (old : oldFormatJ text = true) :
    readCertificateJ limits text statements = (readCertificate limits text statements).map embed := by
  rw [readCertificateJ_noEntries (oldFormatJ_noEntries old), readCertificateC_old (oldFormatJ_old old)]

end Fang.TptpCandidate.FullFof.Model.Fast
