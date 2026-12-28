import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.VerticalGain
/-! # Clock-sector and power bounds from a polynomial real buffer -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.OneRateLayers

/-- An exponential modulus bound and a fifth-degree real buffer eventually imply both
the inner logarithmic sector and the quadratic power bound. -/
theorem exists_sector_power_threshold (a C K slope : ℝ) (ha : 0 < a) (hC : 0 < C)
    (hK : 1 ≤ K) (hslope : 0 ≤ slope) :
    ∃ f₀ : ℝ, 1 ≤ f₀ ∧ ∀ f, f₀ ≤ f → ∀ L : ℂ,
      a * Real.exp f / (C * (1 + f) ^ 5) ≤ L.re →
      ‖L‖ ≤ K * Real.exp (f + 1) →
      slope * Real.log ‖L‖ < L.re ∧ ‖L‖ ≤ L.re ^ 2 := by
  let B := slope * (|Real.log K| + 2) + 1
  have hKp : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨f₁, hf₁, hgain₁⟩ := exists_polynomial_gain_threshold a C ha hC 6 B
  obtain ⟨f₂, hf₂, hgain₂⟩ := exists_polynomial_gain_threshold (a ^ 2)
    (K * Real.exp 1 * C ^ 2) (sq_pos_of_pos ha) (by positivity) 10 1
  refine ⟨max f₁ f₂, hf₁.trans (le_max_left _ _), ?_⟩
  intro f hf L hreal hnorm
  have hf1 : f₁ ≤ f := (le_max_left _ _).trans hf
  have hf2 : f₂ ≤ f := (le_max_right _ _).trans hf
  have hfpos : 0 < 1 + f := by linarith [hf₁.trans hf1]
  have hden : 0 < C * (1 + f) ^ 5 := mul_pos hC (pow_pos hfpos _)
  have hLpos : 0 < L.re := (div_pos (mul_pos ha (Real.exp_pos _)) hden).trans_le hreal
  have hLn : 0 < ‖L‖ := hLpos.trans_le (Complex.re_le_norm _)
  have hlog : Real.log ‖L‖ ≤ Real.log K + f + 1 := by
    have h := Real.log_le_log hLn hnorm
    rwa [Real.log_mul hKp.ne' (Real.exp_pos _).ne', Real.log_exp, ← add_assoc] at h
  have hB : B * (1 + f) ≤ a * Real.exp f / (C * (1 + f) ^ 5) := by
    apply (le_div_iff₀ hden).mpr
    have h := (le_div_iff₀ (mul_pos hC (pow_pos hfpos 6))).mp (hgain₁ f hf1)
    convert h using 1 <;> ring
  refine ⟨?_, ?_⟩
  · have hpay : slope * (Real.log K + f + 1) < B * (1 + f) := by
      have hlogK : Real.log K ≤ |Real.log K| := le_abs_self _
      have habs : 0 ≤ |Real.log K| := abs_nonneg _
      have hextra := mul_nonneg hslope (mul_nonneg habs (show 0 ≤ f by linarith [hf₁.trans hf1]))
      dsimp only [B]
      nlinarith
    exact (mul_le_mul_of_nonneg_left hlog hslope).trans_lt (hpay.trans_le (hB.trans hreal))
  · have hp : K * Real.exp 1 * C ^ 2 * (1 + f) ^ 10 ≤ a ^ 2 * Real.exp f := by
      have h := (le_div_iff₀ (show 0 < K * Real.exp 1 * C ^ 2 * (1 + f) ^ 10 by positivity)).mp
        (hgain₂ f hf2)
      simpa only [one_mul] using h
    have hpower : K * Real.exp (f + 1) ≤
        (a * Real.exp f / (C * (1 + f) ^ 5)) ^ 2 := by
      rw [div_pow]
      apply (le_div_iff₀ (sq_pos_of_pos hden)).mpr
      rw [Real.exp_add]
      have h := mul_le_mul_of_nonneg_right hp (Real.exp_pos f).le
      convert h using 1 <;> ring
    exact hnorm.trans (hpower.trans (pow_le_pow_left₀ (by positivity) hreal 2))

end Hilbert16.MixedLayers.ChargeLeadTransition
