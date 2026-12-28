import Hilbert16.RegularSubdivision.Box.ResonanceMargins
/-! # Uniform scale cutoffs excluding a second bounded-slope retention -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

theorem finite_nonzero_exponent_floor_reg {I : Type*} [Fintype I] (γ : I → ℚ) :
    ∃ g : ℝ, 0 < g ∧ ∀ j, γ j ≠ 0 → g ≤ |(γ j : ℝ)| := by
  classical
  let v (j : I) : ℝ := if γ j = 0 then 1 else |(γ j : ℝ)|
  have hv (j : I) : 0 < v j := by
    dsimp only [v]
    split_ifs with h
    · exact zero_lt_one
    · apply abs_pos.mpr
      exact_mod_cast h
  obtain ⟨g, hg, hb⟩ := finite_positive_floor_reg v hv
  exact ⟨g, hg, fun j hj => by simpa only [v, hj, ↓reduceIte] using hb j⟩

/-- Positive powers of the new state scale are uniformly small. The
cutoff also applies when the finite nonzero exponent list is empty.
Source: 09-subdivision.tex:527–541. -/
theorem exists_power_cutoff_reg {n : ℕ} (hn : 0 < n) {M g b : ℝ}
    (hM : 0 ≤ M) (hg : 0 < g) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ s : ℝ, 0 ≤ s → s < δ → M * s ^ n < g / b := by
  let δ := min 1 ((g / b) / (M + 1))
  have hden : 0 < M + 1 := by linarith
  refine ⟨δ, lt_min zero_lt_one (div_pos (div_pos hg hb) hden), min_le_left _ _, ?_⟩
  intro s hs hsδ
  have hs1 : s ≤ 1 := hsδ.le.trans (min_le_left _ _)
  have hlinear := (lt_div_iff₀ hden).mp (hsδ.trans_le (min_le_right _ _))
  calc
    M * s ^ n ≤ M * s := mul_le_mul_of_nonneg_left (pow_le_of_le_one hs hs1 (ne_of_gt hn)) hM
    _ ≤ (M + 1) * s := mul_le_mul_of_nonneg_right (by linarith) hs
    _ < g / b := by nlinarith

theorem slope_gt_of_small_leading_reg {γ L b : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (hsmall : |L| < |γ| / b) : b < |γ / L| := by
  rw [abs_div]
  apply (lt_div_iff₀ (abs_pos.mpr hL)).mpr
  have h := (lt_div_iff₀ hb).mp hsmall
  nlinarith

/-- A fixed finite rational exponent list and a uniform coefficient
bound determine the cutoff before any final physical restriction.
Source: 09-subdivision.tex:527–550. -/
theorem exists_finite_exponent_cutoff_reg {I : Type*} [Fintype I] (γ : I → ℚ)
    {n : ℕ} (hn : 0 < n) {M b : ℝ} (hM : 0 ≤ M) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ j (h A s : ℝ),
      γ j ≠ 0 → |h| ≤ 1 → |A| ≤ M → 0 ≤ s → s < δ →
        |h * A * s ^ n| < |(γ j : ℝ)| / b := by
  obtain ⟨g, hg, hfloor⟩ := finite_nonzero_exponent_floor_reg γ
  obtain ⟨δ, hδ, hδ1, hpow⟩ := exists_power_cutoff_reg hn hM hg hb
  refine ⟨δ, hδ, hδ1, fun j h A s hj hh hA hs hsδ => ?_⟩
  have hfactor : |h| * |A| ≤ M := by
    calc
      |h| * |A| ≤ 1 * M := mul_le_mul hh hA (abs_nonneg A) (by norm_num)
      _ = M := one_mul _
  calc
    |h * A * s ^ n| = (|h| * |A|) * s ^ n := by rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hs n)]
    _ ≤ M * s ^ n := mul_le_mul_of_nonneg_right hfactor (pow_nonneg hs n)
    _ < g / b := hpow s hs hsδ
    _ ≤ |(γ j : ℝ)| / b := div_le_div_of_nonneg_right (hfloor j hj) hb.le

#print axioms finite_nonzero_exponent_floor_reg
#print axioms exists_power_cutoff_reg
#print axioms slope_gt_of_small_leading_reg
#print axioms exists_finite_exponent_cutoff_reg

end Hilbert16.ScalarSubdivision
