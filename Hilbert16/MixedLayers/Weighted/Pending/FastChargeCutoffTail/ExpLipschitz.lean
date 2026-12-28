import Mathlib.Analysis.Complex.Exponential
/-!
# A Lipschitz bound for the complex exponential on a disk

Source: `08-mixed.tex:1007–1022` (the balanced exponential `e^{m β̃(D) (L D)}` of the charge terms).
-/

noncomputable section

namespace Hilbert16.MixedLayers

/-- Proof sketch. `exp a - exp b = exp b * (exp (a - b) - 1)` (`Complex.exp_sub`, `field_simp` or
`Complex.exp_add` with `a = b + (a - b)`), and `‖exp b‖ ≤ Real.exp ‖b‖ ≤ Real.exp R`
(`Complex.norm_exp_le_exp_norm`, `Real.exp_le_exp`). If `‖a - b‖ ≤ 1`, then
`‖exp (a - b) - 1‖ ≤ 2 ‖a - b‖` (`Complex.norm_exp_sub_one_le`). Otherwise
`‖exp a - exp b‖ ≤ ‖exp a‖ + ‖exp b‖ ≤ 2 Real.exp R ≤ 2 Real.exp R ‖a - b‖` (`norm_sub_le`). -/
theorem fastCutoffTail_norm_exp_sub_le {a b : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖Complex.exp a - Complex.exp b‖ ≤ 2 * Real.exp R * ‖a - b‖ := by
  have hexpb : ‖Complex.exp b‖ ≤ Real.exp R :=
    (Complex.norm_exp_le_exp_norm b).trans (Real.exp_le_exp.mpr hb)
  have hexpR : 0 ≤ Real.exp R := (Real.exp_pos R).le
  by_cases h : ‖a - b‖ ≤ 1
  · have h1 : b + (a - b) = a := by ring
    have hsplit : Complex.exp a - Complex.exp b = Complex.exp b * (Complex.exp (a - b) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add, h1]
    have h2 : ‖Complex.exp (a - b) - 1‖ ≤ 2 * ‖a - b‖ := Complex.norm_exp_sub_one_le h
    rw [hsplit, Complex.norm_mul]
    calc ‖Complex.exp b‖ * ‖Complex.exp (a - b) - 1‖
        ≤ Real.exp R * (2 * ‖a - b‖) := mul_le_mul hexpb h2 (norm_nonneg _) hexpR
      _ = 2 * Real.exp R * ‖a - b‖ := by ring
  · have h1 : 1 < ‖a - b‖ := not_le.mp h
    have hexpa : ‖Complex.exp a‖ ≤ Real.exp R :=
      (Complex.norm_exp_le_exp_norm a).trans (Real.exp_le_exp.mpr ha)
    calc ‖Complex.exp a - Complex.exp b‖ ≤ ‖Complex.exp a‖ + ‖Complex.exp b‖ := norm_sub_le _ _
      _ ≤ Real.exp R + Real.exp R := add_le_add hexpa hexpb
      _ = 2 * Real.exp R * 1 := by ring
      _ ≤ 2 * Real.exp R * ‖a - b‖ := mul_le_mul_of_nonneg_left h1.le (by positivity)

end Hilbert16.MixedLayers
