import Hilbert16.Blueprint.PacketBounds
/-!
# Paying the actual directional cutoff defect at a selected join

The two logarithmic derivative bounds control the cutoff's complex
first-order defect. An adjacent-value error absorbs that loss while
retaining half of the original positive join precision.
Source: 03-separation.tex:270–294,379–411,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Hilbert16.Blueprint

/-- The logarithmic positive norm controls the actual norm. -/
theorem leaf_norm_le_exp_logPlusNorm (z : ℂ) : ‖z‖ ≤ Real.exp (logPlusNorm z) := by
  unfold logPlusNorm
  rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact le_max_right _ _

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
