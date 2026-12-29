import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Hilbert16.PackageProofs.PathEstimates.Construction.RealClasses
import Hilbert16.PackageProofs.PathEstimates.Construction.CxAffine
/-!
# Auxiliary facts for complex caps

The reciprocal rotating exponential, and the non-cancellation of
`1/X + 1/Y` when `|X|, |Y|` are separated or both `X, Y` lie in the sector
`Re ≥ |·|/2`.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimates

open Set Filter
open scoped Topology

theorem half_le_cos {θ : ℝ} (hθ : |θ| ≤ 1) : 1 / 2 ≤ Real.cos θ := by
  have := Real.one_sub_sq_div_two_le_cos (x := θ)
  have : θ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg θ]
  linarith

end Hilbert16.PackageProofs.PathEstimates
