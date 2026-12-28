import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteVisibleCenterScales
import Hilbert16.CleanRoom.Recursion
/-! # The numerical floor of a normalized center width -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Metric Hilbert16.Blueprint.Elimination
open scoped Topology

/-- A positive scale whose fixed power carries the visible sample by a
bounded quotient is itself visible in the selected numerical floor.
Source: `05-elimination.tex:593–605,750–759,818–825`. -/
theorem prepared_visible_of_bounded_power_quotient (δ : NumericalWidth)
    (v s : ℕ → ℝ) (q : ℕ) (hq : 0 < q) (nonzero : ∀ a, 0 < s a) (visible : Visible δ v)
    {c : ℝ} (limit : Tendsto (fun a => v a / s a ^ q) atTop (𝓝 c)) : Visible δ s := by
  obtain ⟨K, hK, paid⟩ := visible
  let M := |c| + 1
  have hM : 0 < M := (abs_nonneg c).trans_lt (lt_add_one _)
  have width : ∀ᶠ a in atTop, |v a| ≤ M * s a ^ q := by
    filter_upwards [limit.abs.eventually (gt_mem_nhds (lt_add_one (|c|)))] with a ha
    rw [abs_div, abs_of_pos (pow_pos (nonzero a) _), div_lt_iff₀ (pow_pos (nonzero a) _)] at ha
    exact ha.le
  have cost : Tendsto (fun a => M * δ.value a) atTop (𝓝 0) := by
    simpa only [mul_zero] using δ.tends_zero.const_mul M
  refine ⟨K + 1, Nat.succ_pos _, ?_⟩
  filter_upwards [paid, width, cost.eventually (gt_mem_nhds one_pos)] with a ha hb hc
  rw [abs_of_pos (nonzero a)]
  by_cases small : s a ≤ 1
  · have pow_le : s a ^ q ≤ s a := by
      simpa only [pow_one] using pow_le_pow_of_le_one (nonzero a).le small hq
    calc
      δ.value a ^ (K + 1) = δ.value a * δ.value a ^ K := by rw [pow_succ, mul_comm]
      _ ≤ δ.value a * |v a| := mul_le_mul_of_nonneg_left ha (δ.positive a).le
      _ ≤ δ.value a * (M * s a ^ q) := mul_le_mul_of_nonneg_left hb (δ.positive a).le
      _ = (M * δ.value a) * s a ^ q := by ring
      _ ≤ s a ^ q := mul_le_of_le_one_left (pow_nonneg (nonzero a).le _) hc.le
      _ ≤ s a := pow_le
  · exact (pow_le_one₀ (δ.positive a).le (δ.small a)).trans (le_of_not_ge small)

/-- If the visible center width is measured in the inherited floor,
a transverse value negligible in that floor has signed ratio zero.
Source: `05-elimination.tex:741–748,750–759,818–825`. -/
theorem prepared_negligible_ratio_of_center_limit (δ : NumericalWidth) (v s w : ℕ → ℝ)
    (q : ℕ) (hq : 0 < q) (positive : ∀ a, 0 < s a) (visible : Visible δ v)
    {c : ℝ} (limit : Tendsto (fun a => v a / s a ^ q) atTop (𝓝 c))
    (negligible : PreparedNumericallyNegligible δ w) :
    Tendsto (fun a => w a / s a) atTop (𝓝 0) :=
  prepared_negligible_ratio_of_visible_width negligible positive
    (prepared_visible_of_bounded_power_quotient δ v s q hq positive visible limit)

#print axioms prepared_visible_of_bounded_power_quotient
#print axioms prepared_negligible_ratio_of_center_limit

end Hilbert16.CleanRoom.Route
