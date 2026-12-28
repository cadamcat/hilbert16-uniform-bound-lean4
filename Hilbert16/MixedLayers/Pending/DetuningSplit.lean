import Mathlib.Analysis.Complex.Basic
/-! # Real and imaginary parts of the relative detuning -/

noncomputable section

namespace Hilbert16.MixedLayers

/-- **The relative detuning in the comparable domain**: a small ratio defect and a real detuning small against
`Re L` give an imaginary part small against the clock angle `Re L / ‖L‖` and a small real part.
Source: `08-mixed.tex:217–246`. -/
theorem detuning_ratio_split_bounds {L W : ℂ} {c₀ δ₀ : ℝ} (hL : 0 < L.re)
    (hratio : ‖W / L - (c₀ : ℂ)‖ < δ₀) (hdet : |(W - (c₀ : ℂ) * L).re| < δ₀ * L.re) :
    |(W / L - (c₀ : ℂ)).im| ≤ 2 * δ₀ * (L.re / ‖L‖) ∧ |(W / L - (c₀ : ℂ)).re| ≤ δ₀ := by
  have hL0 : L ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hL
    exact lt_irrefl _ hL
  have hN : 0 < ‖L‖ := norm_pos_iff.mpr hL0
  -- the detuning is H / L with H := W - c₀ L
  have hsplit : W / L - (c₀ : ℂ) = (W - (c₀ : ℂ) * L) / L := by
    rw [sub_div, mul_div_assoc, div_self hL0, mul_one]
  rw [hsplit] at hratio ⊢
  set H : ℂ := W - (c₀ : ℂ) * L with hHdef
  -- ‖H‖ < δ₀ ‖L‖
  have hHn : ‖H‖ < δ₀ * ‖L‖ := by
    have h := hratio
    rw [norm_div, div_lt_iff₀ hN] at h
    exact h
  refine ⟨?_, ?_⟩
  · -- imaginary part via Im (H / L) = (Im H · Re L - Re H · Im L) / ‖L‖²
    rw [Complex.div_im, Complex.normSq_eq_norm_sq, ← sub_div, abs_div,
      abs_of_pos (pow_pos hN 2), div_le_iff₀ (pow_pos hN 2)]
    have hrhs : 2 * δ₀ * (L.re / ‖L‖) * ‖L‖ ^ 2 = 2 * δ₀ * L.re * ‖L‖ := by
      field_simp
    rw [hrhs]
    -- triangle inequality for the two products
    have h5 : |H.im * L.re - H.re * L.im| ≤ |H.im * L.re| + |H.re * L.im| := by
      rw [abs_le]
      constructor <;>
        linarith [le_abs_self (H.im * L.re), neg_abs_le (H.im * L.re),
          le_abs_self (H.re * L.im), neg_abs_le (H.re * L.im)]
    have ea : |H.im * L.re| = |H.im| * L.re := by
      rw [abs_mul, abs_of_pos hL]
    have eb : |H.re * L.im| = |H.re| * |L.im| := abs_mul _ _
    -- |Im H| ≤ ‖H‖, |Im L| ≤ ‖L‖
    have h1 : |H.im| * L.re ≤ ‖H‖ * L.re :=
      mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm H) hL.le
    have h2 : |H.re| * |L.im| ≤ |H.re| * ‖L‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm L) (abs_nonneg _)
    have h3 : ‖H‖ * L.re < δ₀ * ‖L‖ * L.re := mul_lt_mul_of_pos_right hHn hL
    have h4 : |H.re| * ‖L‖ < δ₀ * L.re * ‖L‖ := mul_lt_mul_of_pos_right hdet hN
    linarith
  · -- real part: |Re δ| ≤ ‖δ‖ < δ₀
    exact le_of_lt (lt_of_le_of_lt (Complex.abs_re_le_norm _) hratio)

end Hilbert16.MixedLayers
