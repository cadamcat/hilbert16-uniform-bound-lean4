import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecificLimits.Basic
/-! # The rescaled displacement in the regular derivative coordinate -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.VisibleCenter

open Filter
open scoped Topology

/-- At a zero displacement use the derivative at the center as
the divided difference. The Taylor bound still gives the exact
product and the same first-order error bound.
Source: `05-elimination.tex:719–724,766–780`. -/
theorem divided_difference (w d h K : ℝ)
    (bound : |w - d * h| ≤ K * |h| ^ 2) :
    let b := if h = 0 then d else w / h
    w = b * h ∧ |b - d| ≤ K * |h| := by
  by_cases zero : h = 0
  · subst h
    simp at bound
    simp [bound]
  · simp only [ite_eq_right zero,div_mul_cancel₀ _ zero,true_and]
    rw [div_sub' zero,mul_comm h d,abs_div,div_le_iff₀ (abs_pos.mpr zero),mul_assoc,← sq]
    exact bound

/-- The factor left after dividing by the transverse scale tends
to the reciprocal derivative times the limiting input. No lower
bound on the transverse displacement is used.
Source: `05-elimination.tex:766–790,818–834,847–868`. -/
theorem displacement_limit (w d h s : ℕ → ℝ) {g u K : ℝ}
    (nonzero : g ≠ 0)
    (bound : ∀ᶠ a in atTop, |w a - d a * h a| ≤ K * |h a| ^ 2)
    (small : Tendsto h atTop (𝓝 0)) (derivative : Tendsto d atTop (𝓝 g))
    (input : Tendsto (fun a => w a / s a) atTop (𝓝 u)) :
    Tendsto (fun a => h a / s a) atTop (𝓝 (g⁻¹ * u)) := by
  let b := fun a => if h a = 0 then d a else w a / h a
  have estimates : ∀ᶠ a in atTop, w a = b a * h a ∧ |b a - d a| ≤ K * |h a| :=
    bound.mono fun a h₀ => divided_difference _ _ _ _ h₀
  have error : Tendsto (fun a => b a - d a) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun a => K * |h a|) atTop (𝓝 0) by
      simpa only [abs_zero,mul_zero] using small.abs.const_mul K)
    exact estimates.mono fun a h₀ => by rw [Real.norm_eq_abs]; exact h₀.2
  have slope : Tendsto b atTop (𝓝 g) := by
    simpa only [sub_add_cancel,zero_add] using error.add derivative
  apply ((slope.inv₀ nonzero).mul input).congr'
  filter_upwards [estimates,slope.eventually_ne nonzero] with a est ne
  rw [est.1,mul_div_assoc,inv_mul_cancel_left₀ ne]

#print axioms divided_difference
#print axioms displacement_limit

end Hilbert16.CleanRoom.VisibleCenter
