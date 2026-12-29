import Hilbert16.CleanRoom.CenterExpansion
/-! # The unbounded ratio and the lower multiplicity alternative -/

noncomputable section

namespace Hilbert16.CleanRoom.VisibleCenter

open Set Filter Polynomial
open scoped Topology

/-- When the visible center scale is negligible compared with
the promoted width, every lower term disappears in the new
normalization. Source: `05-elimination.tex:750–759,818–834`. -/
theorem smaller_scale {d : ℕ} (hd : 0 < d)
    {c s ρ : ℕ → ℝ} {K : ℝ} (pos : ∀ a, 0 < ρ a)
    (bound : ∀ᶠ a in atTop, |c a| ≤ K * s a ^ d)
    (ratio : Tendsto (fun a => s a / ρ a) atTop (𝓝 0)) :
    Tendsto (fun a => c a / ρ a ^ d) atTop (𝓝 0) := by
  have shrinks := (ratio.pow d).const_mul K
  rw [zero_pow hd.ne',mul_zero] at shrinks
  refine squeeze_zero_norm' ?_ shrinks
  filter_upwards [bound] with a ha
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos (pos a) _),div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ha (pow_pos (pos a) _).le

end Hilbert16.CleanRoom.VisibleCenter
