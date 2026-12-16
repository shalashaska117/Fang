/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   SAP of the group row of a split axiom bundle document against its printed source rows, as version-8
   `Expanded.BundleLimit.bundleDocument_rows_sap` states it: if the declarations the framer reads back from the
   printed source rows have a model that separates their distinct objects, the group row's formula holds in some
   source model. The rows read back have the bodies of the expanded declarations, so such a model is a model of the
   bundle under a sound frame. -/
import SplitDocumentSpec

namespace Fang.QuantifiedEqualityTstp.SplitRouteDocument
open Aeneas.Std
open Fang.TptpCandidate Fang.TptpCandidate.FullFof Fang.TptpCandidate.FullFof.Integration TstpText
open FangQuantifiedEqualityReplay (bind_success mapError_success)
open Fang.TptpCandidate.FullFof.Coverage (Key Item Bundle expand declarationsOf)
open Fang.TptpCandidate.FullFof.Coverage.FramerLimit (Frame FrameSound)
open Fang.QuantifiedEqualityTstp.Expanded.Bundle (RowsFrame sourceItem Paired rowBytes maximumRowBytes
  rows_read_bodies sourceItems_declarations source_of_bodies bundleSourceRows_spec renameObjects)

/-- SAP against the printed source rows of a split bundle document, with its build, names and text. -/
theorem bundleDocument_rows_sap {frame : Frame} (frameSound : FrameSound frame)
    {files maximumBytes proof limits maximumPredicates maximumLiterals stem proposed groupLabel definitionLabels
      labels text}
    (success : bundleDocument frame files maximumBytes proof limits maximumPredicates maximumLiterals stem proposed
      groupLabel definitionLabels labels = .ok text) :
    ∃ (built : Built), ∃ bundle items names sources parents group definitionRows steps formula,
      buildBundle frame files maximumBytes proof limits maximumPredicates maximumLiterals = .ok built ∧
      frame files maximumBytes = .ok bundle ∧ expand bundle Coverage.BundleV8.bundleFuel = .ok items ∧
      attachNames (renameObjects stem built.prepared.original.functions) built.prepared
        built.checked.certificate.definitions.length proposed = .ok names ∧
      RowsFrame (items.filterMap (sourceItem bundle)) sources ∧
      ((declarationsOf bundle items).map Declaration.name).mapM Expanded.parentText = .ok parents ∧
      Expanded.sapRow names built.prepared.problem groupLabel parents = .ok group ∧
      text = String.join (sources.map fun row => row.2 ++ "\n") ++ group ++ String.join definitionRows ++
        String.join steps ∧
      Group.groupFormula names built.prepared.problem = .ok formula ∧
      ∀ read : List Declaration,
        Paired (fun row value => Coverage.FramerV2.frameFile (rowBytes row.2) maximumRowBytes = .ok [.formula value])
          sources read →
        (∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D),
          FullFof.Models (FullFof.source read) model ∧
          Coverage.FramerV2.NamedSeparated model (Coverage.FramerV2.objectNames read)) →
        ∃ (D : Type) (_ : Nonempty D) (model : Source.Interpretation D), ∀ valuation, formula.Holds model valuation := by
  obtain ⟨built, bundle, items, names, sources, parents, group, definitionRows, steps, builtRun, framed, expanded, _,
    named, sourcesRun, parentsRun, groupRun, _, textSame, _⟩ := bundleDocument_spec success
  obtain ⟨_, framedRows⟩ := bundleSourceRows_spec sourcesRun
  have printed := groupRun
  unfold Expanded.sapRow at printed
  obtain ⟨_, _, printed⟩ := bind_success printed
  obtain ⟨body, bodyRun, _⟩ := bind_success printed
  obtain ⟨formula, formulaRun, _⟩ := Group.groupText_spec bodyRun
  refine ⟨built, bundle, items, names, sources, parents, group, definitionRows, steps, formula, builtRun, framed,
    expanded, named, framedRows, parentsRun, groupRun, textSame, formulaRun, ?_⟩
  intro read reading model
  have bodies := rows_read_bodies framedRows reading
  have declarations : (items.filterMap (sourceItem bundle)).map (Declaration.body ∘ Prod.snd) =
      (declarationsOf bundle items).map Declaration.body := by
    rw [← sourceItems_declarations bundle items, List.map_map]
  have sameSource : FullFof.source read = FullFof.source (declarationsOf bundle items) :=
    source_of_bodies (bodies.trans declarations)
  obtain ⟨D, nonempty, interpretation, models, separated⟩ := model
  unfold buildBundle at builtRun
  obtain ⟨prepared, preparedRun, builtRun⟩ := bind_success builtRun
  obtain ⟨checked, checkedRun, builtRun⟩ := bind_success builtRun
  cases builtRun
  have preparedOk := mapError_success preparedRun
  obtain ⟨numeric, numericRun, _⟩ := bind_success preparedOk
  obtain ⟨otherBundle, otherItems, _, otherFramed, shaped, otherExpanded, _, _⟩ :=
    Coverage.BundleLimit.bundleNumeric_witness (mapError_success numericRun)
  have sameBundle : otherBundle = bundle := Except.ok.inj (otherFramed.symm.trans framed)
  subst otherBundle
  have sameItems : otherItems = items := Except.ok.inj (otherExpanded.symm.trans expanded)
  subst otherItems
  have satisfiable : Coverage.FramerLimit.ByteBundleSatisfiable frame files maximumBytes
      Coverage.BundleV8.bundleFuel := by
    refine ⟨bundle, items, framed, shaped, expanded, D, nonempty, interpretation, ?_, ?_⟩
    · rw [← sameSource]
      exact models
    · simpa [Coverage.FramerV2.objectNames, sameSource] using separated
  obtain ⟨_, _, wellFormed, _⟩ := SplitCitedDocument.buildSplit_spec checkedRun
  obtain ⟨modelDomain, modelNonempty, numericModel, holds⟩ :=
    Expanded.BundleLimit.prepareBundle_models frameSound preparedOk satisfiable
  exact ⟨modelDomain, modelNonempty, Expanded.namedModel names numericModel,
    NamedExport.group_models (attachNames_spec named).1
      (SplitSingleDocument.extendedWellFormed checked.certificate.definitions.length wellFormed) formulaRun
      numericModel holds⟩

end Fang.QuantifiedEqualityTstp.SplitRouteDocument
