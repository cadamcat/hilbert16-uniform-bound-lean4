import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Endpoint
/-! # Exponential domination when the leading real logarithm is large -/

noncomputable section

namespace Hilbert16.OneRateLayers.PrefixLeadModulus

/-- A buffered exponential dominates a fixed multiple of its square root
and any fixed additive constant. -/
theorem buffered_exp_dominates_sqrt (p : ℕ) (a B D C : ℝ)
    (ha : 0 < a) (hD : 0 ≤ D) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ y : ℝ, Y ≤ y →
      D * Real.exp (y / 2) + C ≤ a * Real.exp y / (1 + y) ^ p - B := by
  let C₀ := max (C + B) 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  obtain ⟨U, hU1, hU⟩ := exp_div_one_add_pow_large p (2 * D * 2 ^ p / a)
  obtain ⟨V, hV1, hV⟩ := exp_div_one_add_pow_large p (2 * C₀ / a)
  refine ⟨max (2 * U) V, hV1.trans (le_max_right _ _), ?_⟩
  intro y hy
  have hy1 : 1 ≤ y := hV1.trans ((le_max_right _ _).trans hy)
  have hhalf : U ≤ y / 2 := by have := (le_max_left _ _).trans hy; linarith
  have hd : 0 < (1 + y) ^ p := by positivity
  have hdhalf : 0 < (1 + y / 2) ^ p := by positivity
  have hpow : (1 + y) ^ p ≤ 2 ^ p * (1 + y / 2) ^ p := by
    calc (1 + y) ^ p ≤ (2 * (1 + y / 2)) ^ p :=
          pow_le_pow_left₀ (by linarith) (by linarith) p
      _ = _ := mul_pow _ _ _
  have hu := hU (y / 2) hhalf
  have hu' : 2 * D * 2 ^ p * (1 + y / 2) ^ p ≤ a * Real.exp (y / 2) := by
    have h1 := (le_div_iff₀ hdhalf).mp hu
    have h2 := mul_le_mul_of_nonneg_left h1 ha.le
    calc 2 * D * 2 ^ p * (1 + y / 2) ^ p =
          a * ((2 * D * 2 ^ p / a) * (1 + y / 2) ^ p) := by field_simp
      _ ≤ a * Real.exp (y / 2) := h2
  have hfirst : 2 * D * Real.exp (y / 2) ≤ a * Real.exp y / (1 + y) ^ p := by
    apply (le_div_iff₀ hd).mpr
    calc 2 * D * Real.exp (y / 2) * (1 + y) ^ p ≤
          2 * D * Real.exp (y / 2) * (2 ^ p * (1 + y / 2) ^ p) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = Real.exp (y / 2) * (2 * D * 2 ^ p * (1 + y / 2) ^ p) := by ring
      _ ≤ Real.exp (y / 2) * (a * Real.exp (y / 2)) :=
          mul_le_mul_of_nonneg_left hu' (Real.exp_pos _).le
      _ = a * Real.exp y := by
          rw [show Real.exp (y / 2) * (a * Real.exp (y / 2)) =
            a * (Real.exp (y / 2) * Real.exp (y / 2)) by ring,
            ← Real.exp_add, show y / 2 + y / 2 = y by ring]
  have hv := hV y ((le_max_right _ _).trans hy)
  have hsecond : 2 * C₀ ≤ a * Real.exp y / (1 + y) ^ p := by
    have h := mul_le_mul_of_nonneg_left hv ha.le
    calc 2 * C₀ = a * (2 * C₀ / a) := by field_simp
      _ ≤ a * (Real.exp y / (1 + y) ^ p) := h
      _ = _ := by ring
  have hC : C + B ≤ C₀ := le_max_left _ _
  linarith

end Hilbert16.OneRateLayers.PrefixLeadModulus
