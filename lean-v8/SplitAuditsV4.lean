/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Axiom audits of the fourth overlay: the extension of source models by the definition rows, the printed text,
   the group and negated goal rows and the soundness of every split document, and the split width coupling. -/
import SplitWidth
import SplitDocumentExtend

#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.dense_bounds
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.dense_unique
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.Fits.inside
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.spelling_at
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.spelling_injective
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.extended_other
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.extended_defined
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.extended_below
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.extended_clause
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.extended_models
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.extended_definition
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.term_extended
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.formula_extended
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.definitions_extend
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.steps_valid
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.derivation_valid
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.group_refuted
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.step_row_printed
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.extends_of
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.fits_of_checked
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.defined_fresh
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.covered_avoids
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.table_covers
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.replayNamedTask_tables
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.replayNamedFrom_tables
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.replayFrom_tables
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.buildSplit_bodies
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.declarations_avoid
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.entries_avoid
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.goal_sources_avoid
#print axioms Fang.QuantifiedEqualityTstp.SplitExtension.sources_avoid
#print axioms Fang.TptpCandidate.SplitCitedDocument.inputsDocument_group
#print axioms Fang.TptpCandidate.SplitCitedDocument.goalDocument_spec
#print axioms Fang.TptpCandidate.SplitCitedDocument.selected_goal_closed
#print axioms Fang.TptpCandidate.SplitCitedDocument.goalDocument_negated
#print axioms Fang.TptpCandidate.SplitCitedDocument.inputsDocument_spec
#print axioms Fang.TptpCandidate.SplitCitedDocument.goalDocument_extends
#print axioms Fang.TptpCandidate.SplitCitedDocument.inputsDocument_extends
#print axioms Fang.TptpCandidate.SplitSingleDocument.extendedWellFormed
#print axioms Fang.TptpCandidate.SplitSingleDocument.goal_entry
#print axioms Fang.TptpCandidate.SplitSingleDocument.goalDocument_group
#print axioms Fang.TptpCandidate.SplitSingleDocument.inputsDocument_group
#print axioms Fang.TptpCandidate.SplitSingleDocument.goalDocument_spec
#print axioms Fang.TptpCandidate.SplitSingleDocument.goalDocument_negated
#print axioms Fang.TptpCandidate.SplitSingleDocument.inputsDocument_spec
#print axioms Fang.TptpCandidate.SplitSingleDocument.goalDocument_extends
#print axioms Fang.TptpCandidate.SplitSingleDocument.inputsDocument_extends
#print axioms Fang.QuantifiedEqualityTstp.SplitRouteDocument.singleDocument_group
#print axioms Fang.QuantifiedEqualityTstp.SplitRouteDocument.bundleDocument_group
#print axioms Fang.QuantifiedEqualityTstp.SplitRouteDocument.singleDocument_spec
#print axioms Fang.QuantifiedEqualityTstp.SplitRouteDocument.bundleDocument_spec
#print axioms Fang.QuantifiedEqualityTstp.SplitRouteDocument.singleDocument_extends
#print axioms Fang.QuantifiedEqualityTstp.SplitRouteDocument.bundleDocument_extends
#print axioms Fang.SplitCertificateInput.maximumSplitPositions_literals
