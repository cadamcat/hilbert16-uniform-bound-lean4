import Mathlib.Analysis.Complex.Basic
/-!
# A product with the conjugate stays positive under small shifts
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. `W conj L - W₀ conj L₀ = (W - W₀) conj L + W₀ conj (L - L₀)` (`map_sub`, `ring`), so its norm is at
most `‖L‖ + ‖W₀‖ ≤ ‖L₀‖ + 1 + ‖W₀‖` (`norm_mul`, `Complex.norm_conj`, `norm_add_le`, `‖L‖ ≤ ‖L₀‖ + 1`). With
`a := ‖W₀‖ ≥ 16`, `b := ‖L₀‖ ≥ 16`: `a b / 4 = a b / 8 + a b / 8 ≥ 2 b + 2 a > a + b + 1`, hence
`(W conj L).re ≥ (W₀ conj L₀).re - ‖W conj L - W₀ conj L₀‖ > 0` (`Complex.abs_re_le_norm`, `nlinarith`). -/
/-- A product with the conjugate whose real part is at least a quarter of the product of the moduli stays positive when
both factors (of modulus at least `16`) move by at most `1`. -/
theorem re_mul_conj_pos_of_near {L₀ W₀ L W : ℂ} (hL : ‖L - L₀‖ ≤ 1) (hW : ‖W - W₀‖ ≤ 1)
    (hL₀ : 16 ≤ ‖L₀‖) (hW₀ : 16 ≤ ‖W₀‖) (h : ‖W₀‖ * ‖L₀‖ / 4 ≤ (W₀ * (starRingEnd ℂ) L₀).re) :
    0 < (W * (starRingEnd ℂ) L).re := by
  -- the difference of the two products is a sum of two terms, each small
  have hd : W * (starRingEnd ℂ) L - W₀ * (starRingEnd ℂ) L₀
      = (W - W₀) * (starRingEnd ℂ) L + W₀ * (starRingEnd ℂ) (L - L₀) := by
    rw [map_sub]; ring
  -- `‖L‖ ≤ ‖L₀‖ + 1`
  have hLn : ‖L‖ ≤ ‖L₀‖ + 1 := by
    have := norm_sub_norm_le L L₀
    linarith
  -- the difference has norm at most `‖L₀‖ + 1 + ‖W₀‖`
  have hnorm : ‖W * (starRingEnd ℂ) L - W₀ * (starRingEnd ℂ) L₀‖ ≤ ‖L₀‖ + 1 + ‖W₀‖ := by
    rw [hd]
    calc ‖(W - W₀) * (starRingEnd ℂ) L + W₀ * (starRingEnd ℂ) (L - L₀)‖
        ≤ ‖(W - W₀) * (starRingEnd ℂ) L‖ + ‖W₀ * (starRingEnd ℂ) (L - L₀)‖ := norm_add_le _ _
      _ = ‖W - W₀‖ * ‖L‖ + ‖W₀‖ * ‖L - L₀‖ := by
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      _ ≤ 1 * (‖L₀‖ + 1) + ‖W₀‖ * 1 :=
          add_le_add (mul_le_mul hW hLn (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hL (norm_nonneg _))
      _ = ‖L₀‖ + 1 + ‖W₀‖ := by ring
  -- the real part of the difference is bounded by its norm
  have hre : |(W * (starRingEnd ℂ) L - W₀ * (starRingEnd ℂ) L₀).re|
      ≤ ‖W * (starRingEnd ℂ) L - W₀ * (starRingEnd ℂ) L₀‖ :=
    Complex.abs_re_le_norm _
  rw [Complex.sub_re] at hre
  -- `‖W₀‖ ‖L₀‖ / 4 > ‖L₀‖ + 1 + ‖W₀‖`, from `‖W₀‖, ‖L₀‖ ≥ 16`
  have hbound : ‖L₀‖ + 1 + ‖W₀‖ < ‖W₀‖ * ‖L₀‖ / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hW₀) (sub_nonneg.2 hL₀)]
  linarith [(abs_le.1 hre).1]

end Hilbert16.MixedLayers
