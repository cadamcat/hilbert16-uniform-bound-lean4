import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.TaylorScaling
import Hilbert16.CleanRoom.TaylorSlope
/-! # The rescaled Taylor limit at a visible center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.VisibleCenter

open Filter Polynomial
open scoped Topology

/-- After division by the m-th power there is still a full
vanishing displacement in the Taylor remainder.
Source: `05-elimination.tex:766–790`. -/
theorem error_limit (m : ℕ) (e h s : ℕ → ℝ) {v K : ℝ}
    (bound : ∀ᶠ a in atTop, |e a| ≤ K * |h a| ^ (m+1))
    (small : Tendsto h atTop (𝓝 0)) (step : Tendsto (fun a => h a / s a) atTop (𝓝 v)) :
    Tendsto (fun a => e a / s a ^ m) atTop (𝓝 0) := by
  have limit := ((step.abs.pow m).const_mul K).mul small.abs
  rw [abs_zero,mul_zero] at limit
  refine squeeze_zero_norm' ?_ limit
  filter_upwards [bound] with a ha
  rw [Real.norm_eq_abs,abs_div,abs_pow,abs_div,div_pow]
  apply (div_le_div_of_nonneg_right ha (pow_nonneg (abs_nonneg _) m)).trans
  rw [pow_succ]
  exact le_of_eq (by ring)

/-- The absent penultimate coefficient is exactly the equation
of the derivative center. The real polynomial limit uses the same
rescaled displacement in every term, with all lower coefficients
evaluated on the same sequence of centers.
Source: `05-elimination.tex:750–790,818–834,847–868`. -/
theorem value_limit {m : ℕ} (hm : 1 < m) (c : ℕ → ℕ → ℝ) (G w h s : ℕ → ℝ)
    {g u K B : ℝ} {γ : ℕ → ℝ}
    (gap : ∀ a, c a (m-1) = 0)
    (remainder : ∀ᶠ a in atTop,
      |G a - ∑ i ∈ Finset.range (m+1), c a i * h a ^ i / (i.factorial : ℝ)| ≤
        K * |h a| ^ (m+1))
    (linear : ∀ᶠ a in atTop, |w a - c a m * h a| ≤ B * |h a| ^ 2)
    (small : Tendsto h atTop (𝓝 0)) (input : Tendsto (fun a => w a / s a) atTop (𝓝 u))
    (nonzero : g ≠ 0) (top : Tendsto (fun a => c a m) atTop (𝓝 g))
    (lower : ∀ i < m-1, Tendsto (fun a => c a i / s a ^ (m-i)) atTop (𝓝 (γ i))) :
    Tendsto (fun a => G a / s a ^ m) atTop (𝓝 ((polynomial m g g⁻¹ γ).eval u)) := by
  let sum := fun a => ∑ i ∈ Finset.range (m+1), c a i * h a ^ i / (i.factorial : ℝ)
  have step := displacement_limit w (fun a => c a m) h s nonzero linear small top input
  have finite := scaled_sum_limit hm c h s gap lower top step
  have error := error_limit m (fun a => G a - sum a) h s remainder small step
  simpa only [sum,sub_div,sub_add_cancel,zero_add] using error.add finite

#print axioms error_limit
#print axioms value_limit

end Hilbert16.CleanRoom.VisibleCenter
