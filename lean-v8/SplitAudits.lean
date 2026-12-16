/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Axiom audits of the split certificate modules. -/
import SplitSignedNativeMain

#print axioms Fang.Equality.Split.some_part_valid
#print axioms Fang.Equality.Split.component_valid
#print axioms Fang.Equality.Split.split_valid
#print axioms Fang.Equality.Split.check_unsat
#print axioms Fang.Equality.Split.check_ofOrdered
#print axioms Fang.SplitCertificateInput.decode_legacy
#print axioms Fang.SplitCertificateInput.decode_not_nine
#print axioms Fang.SplitCertificateInput.checkProblem_legacy
#print axioms Fang.SplitCertificateInput.checkProblem_not_nine
#print axioms Fang.SplitCertificateInput.checkProblem_unsat
#print axioms Fang.TptpCandidate.FullFof.Integration.Named.named_unsat_of_refuted
#print axioms Fang.TptpCandidate.Roles.Signed.replayNamedTask_unsat_below_of_refuted
#print axioms Fang.TptpCandidate.Roles.Bundle.V3.Depth.Named.prepareGoal_entails_of_refuted
#print axioms Fang.TptpCandidate.Roles.Bundle.V3.Depth.Named.prepareInputs_unsat_of_refuted
#print axioms Fang.TptpCandidate.Roles.Bundle.V3.Depth.Named.acceptsGoalSplit_entails
#print axioms Fang.TptpCandidate.Roles.Bundle.V3.Depth.Named.acceptsInputsSplit_unsat
#print axioms Fang.TptpCandidate.Roles.Bundle.V3.Depth.Named.acceptsGoalsSplit_theorem
#print axioms Fang.TptpCandidate.Roles.Bundle.V3.Depth.Named.acceptsGoalSplit_not_nine
#print axioms Fang.TptpCandidate.Roles.Bundle.V3.Depth.Named.acceptsInputsSplit_not_nine
