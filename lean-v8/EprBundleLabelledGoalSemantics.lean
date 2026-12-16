import EprBundleLabelledGoalDocument

namespace Fang.TptpCandidate.EprBundleLabelledDocument
open FullFof Roles.Bundle Roles.Bundle.V3 Roles.Bundle.V3.Depth
open EprBundleDocument (Output build)

theorem selected_goal_closed {frame : Frame} (frameSound : Roles.Bundle.V3.Depth.FrameSound frame)
    {files maximumBytes index proof limits threshold maximumPredicates maximumLiterals output read source formula}
    (built : build frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output)
    (decoded : readBundle frame files maximumBytes = .ok read)
    (sourceAt : goalSource read.bundle read.items output.prepared.item = some source)
    (formulaRun : goalFormula source.original = .ok formula) :
    source.original ∈ entriesOf read.bundle read.items ∧ formula.Within [] :=
  EprBundleDocument.selected_goal_closed frameSound built decoded (goalSource_spec sourceAt).2.2 formulaRun

theorem selected_goal_negated {frame : Frame} (frameSound : Roles.Bundle.V3.Depth.FrameSound frame)
    {files maximumBytes index proof limits threshold maximumPredicates maximumLiterals output read source formula}
    (built : build frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output)
    (decoded : readBundle frame files maximumBytes = .ok read)
    (sourceAt : goalSource read.bundle read.items output.prepared.item = some source)
    (formulaRun : goalFormula source.original = .ok formula)
    (D : Type) (inhabited : Nonempty D) (model : Fang.Source.Interpretation D) :
    (¬ Roles.Bytes.sentence model (entryDeclaration source.original).original) ↔
      Roles.Bytes.sentence model (.neg formula) :=
  EprBundleDocument.selected_goal_negated frameSound built decoded (goalSource_spec sourceAt).2.2 formulaRun D inhabited model

theorem goalDocument_negated {frame : Frame} (frameSound : Roles.Bundle.V3.Depth.FrameSound frame)
    {maxDepth files maximumBytes index proof limits threshold maximumPredicates maximumLiterals
      proposed negatedLabel groupLabel labels text}
    (success : goalDocument frame maxDepth files maximumBytes index proof limits threshold maximumPredicates maximumLiterals
      proposed negatedLabel groupLabel labels = .ok text) :
    ∃ (output : Output) (read : BundleRead), ∃ source formula, ∃ (sources : List (String × String)), ∃ negated group rows,
      build frame files maximumBytes index proof limits threshold maximumPredicates maximumLiterals = .ok output ∧
      readBundle frame files maximumBytes = .ok read ∧
      goalSource read.bundle read.items output.prepared.item = some source ∧
      source ∈ EprBundleLabels.sources read.bundle read.items ∧
      source.original ∈ entriesOf read.bundle read.items ∧
      source.original.role = .conjecture ∧ formula.Within [] ∧
      negated = CitedDocument.SourceRows.negatedText negatedLabel source.label formula ∧
      CitedDocument.SourceRows.Reads maxDepth negated (CitedDocument.SourceRows.negatedEntry negatedLabel formula) ∧
      text = String.join (sources.map (fun row => row.2 ++ "\n")) ++ negated ++ "\n" ++ group ++ String.join rows ∧
      (∀ (D : Type) (_ : Nonempty D) (model : Fang.Source.Interpretation D),
        (¬ Roles.Bytes.sentence model (entryDeclaration source.original).original) ↔
          Roles.Bytes.sentence model (.neg formula)) := by
  obtain ⟨output, read, source, formula, _, sources, negated, _, group, rows,
    built, readRun, sourceAt, formulaRun, _, _, _, negatedRun, _, _, _, textEq, _⟩ := goalDocument_spec success
  have closed := selected_goal_closed frameSound built readRun sourceAt formulaRun
  have negative := CitedDocument.SourceRows.negatedRow_spec negatedRun
  exact ⟨output, read, source, formula, sources, negated, group, rows,
    built, readRun, sourceAt, (goalSource_spec sourceAt).1, closed.1, (goalFormula_spec formulaRun).1, closed.2,
    negative.1, negative.2, textEq, selected_goal_negated frameSound built readRun sourceAt formulaRun⟩

#print axioms selected_goal_closed
#print axioms selected_goal_negated
#print axioms goalDocument_negated
end Fang.TptpCandidate.EprBundleLabelledDocument
