import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Numerics
/-! # Paying a real-logarithm displacement by a reference gap -/

noncomputable section

namespace Hilbert16.OneRateLayers.PrefixLeadModulus

/-- Small real and phase errors consume at most half a positive reference
gap when the leading rate is bounded by that gap plus a constant. -/
theorem half_gap_loss {g D η e a b c : ℝ} (hg : 1 ≤ g) (hD : 0 < D)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10) (hηD : 144 * D * η ≤ 1)
    (he0 : 0 ≤ e) (he : e ≤ η) (ha0 : 0 ≤ a) (ha : a ≤ D * (1 + g))
    (hb0 : 0 ≤ b) (hb : b ≤ η) (hc : c ≤ 1 / 4) :
    6 * a * (Real.exp e * e + (1 + e) ^ 2 * b / 2) + c ≤ g / 2 := by
  have hehalf : e ≤ 1 / 2 := by linarith
  have hexp : Real.exp e ≤ 2 := by
    have h1 := Real.add_one_le_exp (-e)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos e).le
    have hid : Real.exp e * Real.exp (-e) = 1 := by rw [← Real.exp_add]; simp
    rw [hid] at h2
    nlinarith [Real.exp_pos e]
  have hpow : (1 + e) ^ 2 ≤ 2 := by nlinarith
  have hterm1 := mul_le_mul_of_nonneg_right hexp he0
  have hterm2 := mul_le_mul_of_nonneg_right hpow hb0
  have hbracket : Real.exp e * e + (1 + e) ^ 2 * b / 2 ≤ 3 * η := by
    linarith
  have h1 := mul_le_mul_of_nonneg_left hbracket (by positivity : 0 ≤ 6 * a)
  have h2 := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 18 * η)
  have h3 : 18 * D * η ≤ 1 / 8 := by linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ 1 + g)
  nlinarith

/-- A logarithmic margin gives the required fixed-multiple scale bound. -/
theorem scale_small_of_log_margin (current lead : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hmargin : current.re ≤ lead.re + Real.log δ) :
    (Complex.exp current).re ≤ δ * ‖Complex.exp lead‖ := by
  calc (Complex.exp current).re ≤ ‖Complex.exp current‖ := Complex.re_le_norm _
    _ = Real.exp current.re := Complex.norm_exp _
    _ ≤ Real.exp (lead.re + Real.log δ) := Real.exp_le_exp.mpr hmargin
    _ = δ * ‖Complex.exp lead‖ := by
      rw [Real.exp_add, Real.exp_log hδ, Complex.norm_exp]
      ring

end Hilbert16.OneRateLayers.PrefixLeadModulus
