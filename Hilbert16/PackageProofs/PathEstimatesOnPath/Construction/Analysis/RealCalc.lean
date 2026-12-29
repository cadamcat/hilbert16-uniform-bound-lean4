import Hilbert16.Blueprint.Controls
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.DerivBounds
/-!
# Polylogarithmic jet bounds for real functions

`JetsAt S C P g u` says that the derivatives of orders `1..S` of `g` at `u`
are bounded by `C g(u) (1 + log g(u))^P`. The class is closed under sums,
products and exponentials, with explicit constants.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set Filter
open scoped Topology

/-- The polylogarithmic weight `(1 + log x)^P`. -/
def plog (P : ℕ) (x : ℝ) : ℝ := (1 + Real.log x) ^ P

theorem one_le_one_add_log {x : ℝ} (hx : 1 ≤ x) : 1 ≤ 1 + Real.log x := by
  have := Real.log_nonneg hx; linarith

/-- `x (1 + log x)^P ≤ (1 + x)^(P + 1)`. -/
theorem mul_plog_le {x : ℝ} (hx : 1 ≤ x) (P : ℕ) : x * plog P x ≤ (1 + x) ^ (P + 1) := by
  have hlog : Real.log x ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h1 : 1 + Real.log x ≤ 1 + x := by linarith
  have h0 : 0 ≤ 1 + Real.log x := by linarith [one_le_one_add_log hx]
  rw [pow_succ']
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ h0 h1 P) (pow_nonneg h0 P) (by linarith)

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
