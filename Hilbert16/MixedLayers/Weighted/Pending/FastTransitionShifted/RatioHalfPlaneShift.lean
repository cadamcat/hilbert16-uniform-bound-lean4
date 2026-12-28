import Mathlib.Analysis.Complex.Basic
/-!
# The ratio of two shifted clocks stays in the half-angle sector
-/

noncomputable section

namespace Hilbert16.MixedLayers

/-- The real part of `z * conj w` is bounded below by minus the product of the moduli. -/
private lemma re_mul_conj_ge_neg_norm_mul (z w : ℂ) :
    -(‖z‖ * ‖w‖) ≤ (z * (starRingEnd ℂ) w).re := by
  have h1 : |(z * (starRingEnd ℂ) w).re| ≤ ‖z * (starRingEnd ℂ) w‖ := Complex.abs_re_le_norm _
  rw [norm_mul, Complex.norm_conj] at h1
  linarith [neg_abs_le (z * (starRingEnd ℂ) w).re]

/- Proof sketch. As in `re_mul_conj_pos_of_near` (`ConjProductShift.lean`): `(W conj L).re ≥ -a b / 4 - (a + b + 1)` with
`a := ‖W₀‖ ≥ 16`, `b := ‖L₀‖ ≥ 16`, and `‖W‖ ‖L‖ ≥ (a - 1)(b - 1)`. Since `a b / 4 ≥ 2 a + 2 b > (3/2)(a + b) + 1/2`,
`-a b / 4 - (a + b + 1) > -(a - 1)(b - 1) / 2 ≥ -‖W‖ ‖L‖ / 2`. Divide by `‖L‖² > 0`: `(W / L).re = (W conj L).re / ‖L‖²`
(`Complex.div_re`, `Complex.normSq_eq_norm_sq`, `Complex.mul_re`, `Complex.conj_re`, `Complex.conj_im`) and
`‖W / L‖ = ‖W‖ / ‖L‖` (`norm_div`). -/
/-- The ratio of two clocks within `1` of clocks (of modulus at least `16`) whose product with the conjugate has real part
at least `-1/4` of the product of the moduli has real part above `-1/2` of its modulus. -/
theorem neg_half_lt_re_div_of_near {L₀ W₀ L W : ℂ} (hL : ‖L - L₀‖ ≤ 1) (hW : ‖W - W₀‖ ≤ 1)
    (hL₀ : 16 ≤ ‖L₀‖) (hW₀ : 16 ≤ ‖W₀‖) (h : -(‖W₀‖ * ‖L₀‖ / 4) ≤ (W₀ * (starRingEnd ℂ) L₀).re) :
    -‖W / L‖ / 2 < (W / L).re := by
  -- Split `W conj L` into the base product and three error terms.
  have hsplit : W * (starRingEnd ℂ) L
      = W₀ * (starRingEnd ℂ) L₀ + (W - W₀) * (starRingEnd ℂ) L₀
        + W₀ * (starRingEnd ℂ) (L - L₀) + (W - W₀) * (starRingEnd ℂ) (L - L₀) := by
    simp only [map_sub]
    ring
  have hre : (W * (starRingEnd ℂ) L).re
      = (W₀ * (starRingEnd ℂ) L₀).re + ((W - W₀) * (starRingEnd ℂ) L₀).re
        + (W₀ * (starRingEnd ℂ) (L - L₀)).re + ((W - W₀) * (starRingEnd ℂ) (L - L₀)).re := by
    rw [hsplit]
    simp only [Complex.add_re]
  -- Lower bounds for the four terms.
  have e2 := re_mul_conj_ge_neg_norm_mul (W - W₀) L₀
  have e3 := re_mul_conj_ge_neg_norm_mul W₀ (L - L₀)
  have e4 := re_mul_conj_ge_neg_norm_mul (W - W₀) (L - L₀)
  have b2 : ‖W - W₀‖ * ‖L₀‖ ≤ ‖L₀‖ := by nlinarith [norm_nonneg L₀]
  have b3 : ‖W₀‖ * ‖L - L₀‖ ≤ ‖W₀‖ := by nlinarith [norm_nonneg W₀]
  have b4 : ‖W - W₀‖ * ‖L - L₀‖ ≤ 1 := by
    nlinarith [norm_nonneg (L - L₀), norm_nonneg (W - W₀)]
  have hX : -(‖W₀‖ * ‖L₀‖ / 4) - ‖W₀‖ - ‖L₀‖ - 1 ≤ (W * (starRingEnd ℂ) L).re := by
    rw [hre]
    linarith
  -- Moduli of `W` and `L` are close to those of `W₀` and `L₀`.
  have hWlow : ‖W₀‖ - 1 ≤ ‖W‖ := by
    linarith [norm_sub_norm_le W₀ W, norm_sub_rev W₀ W]
  have hLlow : ‖L₀‖ - 1 ≤ ‖L‖ := by
    linarith [norm_sub_norm_le L₀ L, norm_sub_rev L₀ L]
  have hLpos : 0 < ‖L‖ := by linarith
  have hprod : (‖W₀‖ - 1) * (‖L₀‖ - 1) ≤ ‖W‖ * ‖L‖ :=
    mul_le_mul hWlow hLlow (by linarith) (norm_nonneg _)
  -- Quadratic inequality in the moduli `a = ‖W₀‖`, `b = ‖L₀‖`, both at least `16`.
  have hquad : -((‖W₀‖ - 1) * (‖L₀‖ - 1)) / 2 < -(‖W₀‖ * ‖L₀‖ / 4) - ‖W₀‖ - ‖L₀‖ - 1 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ ‖W₀‖ - 16) (by linarith : (0:ℝ) ≤ ‖L₀‖ - 16)]
  have hneg : -(‖W‖ * ‖L‖) / 2 < (W * (starRingEnd ℂ) L).re := by
    linarith
  -- Pass from `Re (W conj L)` to `Re (W / L)` and `‖W / L‖` to `‖W‖ / ‖L‖`.
  have hdiv : (W / L).re = (W * (starRingEnd ℂ) L).re / ‖L‖ ^ 2 := by
    rw [Complex.div_re, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hdiv, norm_div]
  have hlhs : -(‖W‖ / ‖L‖) / 2 = -(‖W‖ * ‖L‖) / 2 / ‖L‖ ^ 2 := by
    field_simp
  rw [hlhs]
  exact div_lt_div_of_pos_right hneg (pow_pos hLpos 2)

end Hilbert16.MixedLayers
