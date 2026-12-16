/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   A split step must allow exactly as many positions as the native entries
   allow literals. Check the two bounds and the decoder at their boundary. -/
import SplitCertificateInput
import NativeLimits

namespace Fang.SplitCertificateInput

theorem maximumSplitPositions_literals : maximumSplitPositions = Fang.NativeLimits.maximumLiterals.val := by
  simp [maximumSplitPositions, Fang.NativeLimits.maximumLiterals]

set_option maxRecDepth 4096 in
theorem splitBounded_edges :
    splitBounded (List.replicate 512 ⟨0, true, [0]⟩) = true ∧
    splitBounded (List.replicate 513 ⟨0, true, []⟩) = false ∧
    splitBounded [⟨0, true, List.range 512⟩] = true ∧
    splitBounded [⟨0, true, List.range 513⟩] = false := by
  decide

end Fang.SplitCertificateInput
