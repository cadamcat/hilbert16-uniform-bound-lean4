import Hilbert16.TerminalAnnuli.L2BigRoom
/-!
# Trim lengths decaying prescribed data below a cap

Untrimmed amplitudes below `B₀` decay at rate `m/2` over a trim of length
`Δ`; for `Δ ≥ (2/m)·log(B₀/C₁)` they fall below `C₁`. Such a positive `Δ`
always exists. The decay itself is supplied per passage by the one-sided
profile decay lemmas.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

/-- Trim lengths decaying `B₀` below `C₁` exist. -/
theorem trim_length_exists (m B₀ C₁ : ℝ) (hm : 0 < m)
    (hB₀ : 0 ≤ B₀) (hC₁ : 0 < C₁) :
    ∃ Δ : ℝ, 0 < Δ ∧ B₀ * Real.exp (-(m / 2) * Δ) ≤ C₁ := by
  by_cases hle : B₀ ≤ C₁
  · refine ⟨1, one_pos, ?_⟩
    have hexp : Real.exp (-(m / 2) * 1) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (0 : ℝ) ≤ m / 2 := by linarith
      linarith
    calc B₀ * Real.exp (-(m / 2) * 1) ≤ B₀ * 1 :=
          mul_le_mul_of_nonneg_left hexp hB₀
      _ = B₀ := mul_one _
      _ ≤ C₁ := hle
  · push_neg at hle
    have hrat : 1 < B₀ / C₁ := by
      rw [lt_div_iff₀ hC₁]
      linarith
    have hlog : 0 < Real.log (B₀ / C₁) := Real.log_pos hrat
    refine ⟨(2 / m) * Real.log (B₀ / C₁) + 1, by positivity, ?_⟩
    have hm2 : (0 : ℝ) < m / 2 := by linarith
    have hexp : Real.exp (-(m / 2) * ((2 / m) * Real.log (B₀ / C₁) + 1)) ≤
        Real.exp (-Real.log (B₀ / C₁)) := by
      apply Real.exp_le_exp.mpr
      have e : (m / 2) * ((2 / m) * Real.log (B₀ / C₁) + 1) =
          Real.log (B₀ / C₁) + m / 2 := by field_simp
      linarith
    have hval : Real.exp (-Real.log (B₀ / C₁)) = C₁ / B₀ := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      rw [inv_div]
    have hB₀pos : 0 < B₀ := lt_of_le_of_lt hC₁.le hle
    calc B₀ * Real.exp (-(m / 2) * ((2 / m) * Real.log (B₀ / C₁) + 1))
        ≤ B₀ * Real.exp (-Real.log (B₀ / C₁)) :=
          mul_le_mul_of_nonneg_left hexp hB₀pos.le
      _ = B₀ * (C₁ / B₀) := by rw [hval]
      _ = C₁ := by field_simp

#print axioms trim_length_exists

end Hilbert16.TerminalAnnuli
