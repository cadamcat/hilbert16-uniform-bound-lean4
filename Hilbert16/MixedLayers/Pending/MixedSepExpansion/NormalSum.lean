import Hilbert16.MixedLayers.Weighted.Pending.FastTsumAnalytic
/-! # Normal convergence with a continuous common factor -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set

theorem analytic_tsum_of_continuous_majorant {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Countable ι]
    {U : Set E} (hU : IsOpen U) {f : ι → E → ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) {u : ι → ℝ} (hu : Summable u)
    (hupos : ∀ i, 0 ≤ u i) {g : E → ℝ} (hg : Continuous g)
    (hb : ∀ i x, x ∈ U → ‖f i x‖ ≤ u i * g x) :
    AnalyticOnNhd ℂ (fun x => ∑' i, f i x) U := by
  intro x hx
  let V := U ∩ {y | g y < g x + 1}
  have hV : IsOpen V := hU.inter (isOpen_lt hg continuous_const)
  have hsum : AnalyticOnNhd ℂ (fun y => ∑' i, f i y) V := by
    apply analyticOnNhd_tsum_of_summable_bound hV
      (fun i => (hf i).mono inter_subset_left) (hu.mul_right (g x + 1))
    intro i y hy
    exact (hb i y hy.1).trans (mul_le_mul_of_nonneg_left hy.2.le (hupos i))
  exact hsum x ⟨hx, by simp⟩

end Hilbert16.MixedLayers.MixedSepExpansion
