import Hilbert16.AdditiveA.ChargeData
/-! # The ratio premise at the actual charge arguments -/

noncomputable section

namespace Hilbert16.AdditiveA

/- Proof sketch. `chargeArguments d q Q 0 = chargePower d 1 q * chargePower d (-1) Q`
(`ChargeData.lean`), `chargePower d j z = z ^ ((j : ℂ) / d)`; for `z ≠ 0` and a real exponent,
`‖z ^ (t : ℂ)‖ = ‖z‖ ^ t` (`Complex.norm_cpow_eq_rpow_re_of_ne_zero` or
`Complex.abs_cpow_of_ne_zero` with `(t : ℂ).im = 0`). So `‖ζ₀‖ = ‖q‖^{1/d} ‖Q‖^{-1/d}` and
`‖ζ₀‖ ^ d = ‖q‖ / ‖Q‖` (`Real.rpow_natCast`, `← Real.rpow_mul`, `d · (1/d) = 1`). Then
`‖ζ₀‖ ^ d * R ≤ (‖q‖/‖Q‖) · 8 ‖Q‖ = 8 ‖q‖ < 64 ‖q‖` (`‖q‖ > 0`). -/
/-- The modulus of `z ^ (j / d)` is the real power `‖z‖ ^ (j / d)`. -/
private lemma chargePower_norm_real_exponent (d : ℕ) (j : ℤ) (z : ℂ) :
    ‖chargePower d j z‖ = ‖z‖ ^ ((j : ℝ) / (d : ℝ)) := by
  have hw : ((j : ℂ) / (d : ℂ)) = (((j : ℝ) / (d : ℝ) : ℝ) : ℂ) := by
    simp
  unfold chargePower
  rw [hw, Complex.norm_cpow_real]

/-- The `d`-th power of `x ^ (j / d)` is `x ^ j` for a nonnegative base. -/
private lemma rpow_div_natCast_pow_eq {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : d ≠ 0) (j : ℤ) :
    (x ^ ((j : ℝ) / (d : ℝ))) ^ d = x ^ (j : ℝ) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  field_simp

/-- At the actual arguments the ratio argument satisfies `‖ζ₀‖ ^ d = ‖q‖ / ‖Q‖`, so the ratio premise
of the fringe fields holds for every anchor `R ≤ 8 ‖Q‖`.
Source: `06-additive.tex:1077–1078,1212–1252`. -/
theorem norm_chargeArguments_zero_pow_mul_lt {d : ℕ} (hd : 0 < d) {q Q : ℂ} {R : ℝ}
    (hq : q ≠ 0) (hQ : Q ≠ 0) (hR : R ≤ 8 * ‖Q‖) :
    ‖chargeArguments d q Q 0‖ ^ d * R < 64 * ‖q‖ := by
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hQn : 0 < ‖Q‖ := norm_pos_iff.mpr hQ
  have hQne : ‖Q‖ ≠ 0 := hQn.ne'
  have hd0 : d ≠ 0 := hd.ne'
  have hz : chargeArguments d q Q 0 = chargePower d 1 q * chargePower d (-1) Q := rfl
  have hpow : ‖chargeArguments d q Q 0‖ ^ d = ‖q‖ / ‖Q‖ := by
    rw [hz, norm_mul, mul_pow, chargePower_norm_real_exponent, chargePower_norm_real_exponent,
      rpow_div_natCast_pow_eq (norm_nonneg q) hd0, rpow_div_natCast_pow_eq (norm_nonneg Q) hd0]
    simp only [Int.cast_one, Int.cast_neg, Real.rpow_one, Real.rpow_neg_one, div_eq_mul_inv]
  rw [hpow]
  have h1 : 0 ≤ ‖q‖ / ‖Q‖ := by positivity
  calc ‖q‖ / ‖Q‖ * R ≤ ‖q‖ / ‖Q‖ * (8 * ‖Q‖) := mul_le_mul_of_nonneg_left hR h1
    _ = 8 * ‖q‖ := by
      rw [div_mul_eq_mul_div, div_eq_iff hQne]
      ring
    _ < 64 * ‖q‖ := by linarith

end Hilbert16.AdditiveA
