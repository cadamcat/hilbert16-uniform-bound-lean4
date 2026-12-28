import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! # Logarithmic absorption for capped gaps

Source: 02-flags.tex:435–446. -/

namespace Hilbert16.PackageProofs.PathEstimates

/-- Exponential attenuation absorbs fixed powers of the logarithm of the
larger input. The constant is explicit and depends only on the fixed order. -/
theorem logarithmic_absorption (N : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (x / y) * (1 + Real.log y) ^ N ≤
      (Real.exp 1 * (N.factorial : ℝ)) * (1 + Real.log x) ^ N := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hypos : 0 < y := hxpos.trans_le hxy
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogxy : Real.log x ≤ Real.log y := Real.log_le_log hxpos hxy
  let a : ℝ := Real.log y - Real.log x
  have ha : 0 ≤ a := sub_nonneg.mpr hlogxy
  have hpoly : (1 + Real.log y) ^ N ≤ (1 + Real.log x) ^ N * (1 + a) ^ N := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by linarith) _ N
    dsimp only [a]
    nlinarith
  have hseries : (1 + a) ^ N ≤ Real.exp (1 + a) * (N.factorial : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))).mp
      (Real.pow_div_factorial_le_exp (1 + a) (by positivity) N)
  have hexpa : Real.exp a = y / x := by
    dsimp only [a]
    rw [Real.exp_sub, Real.exp_log hypos, Real.exp_log hxpos]
  have hcancel : (x / y) * Real.exp (1 + a) = Real.exp 1 := by
    rw [Real.exp_add, hexpa]
    field_simp
  calc
    _ ≤ (x / y) * ((1 + Real.log x) ^ N * (1 + a) ^ N) :=
      mul_le_mul_of_nonneg_left hpoly (div_nonneg hxpos.le hypos.le)
    _ ≤ (x / y) * ((1 + Real.log x) ^ N *
        (Real.exp (1 + a) * (N.factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hseries (pow_nonneg (by linarith) _))
        (div_nonneg hxpos.le hypos.le)
    _ = ((x / y) * Real.exp (1 + a)) * (N.factorial : ℝ) *
        (1 + Real.log x) ^ N := by ring
    _ = _ := by rw [hcancel]

end Hilbert16.PackageProofs.PathEstimates
