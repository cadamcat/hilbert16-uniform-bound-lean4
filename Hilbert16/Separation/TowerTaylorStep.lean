import Hilbert16.Separation.CappedFreeTube
import Hilbert16.Separation.CappedGapTaylor
/-!
Quadratic Taylor errors propagate through the exponential and square
operations of a free boundary tower. Real scale and derivative factors
are retained so the final error can be paid on the preceding-rate tube.
Source: §2, lines 324–336 and 449–468; §3, lines 959–977.
-/

namespace Hilbert16.Separation

/-- Exponentiation preserves a quadratic Taylor bound with its actual
positive real scale and the square of its input derivative speed. -/
theorem norm_exp_linear_remainder_le {w : ℂ} {r v d K : ℝ}
    (hd : 0 ≤ d) (hK : 0 ≤ K)
    (hsmall : |v| * d ≤ 1 / (4 * (K + 1)))
    (herr : ‖w - (r : ℂ) - Complex.I * (v : ℂ) * (d : ℂ)‖ ≤ K * v ^ 2 * d ^ 2) :
    ‖Complex.exp w - ((Real.exp r : ℝ) : ℂ) -
      Complex.I * (v : ℂ) * ((Real.exp r * d : ℝ) : ℂ)‖ ≤
      (K + 4) * Real.exp r * v ^ 2 * d ^ 2 := by
  let q := w - (r : ℂ)
  let t := v * d
  have hmodel : ‖q - Complex.I * (t : ℂ)‖ ≤ K * t ^ 2 := by
    simpa only [q, t, Complex.ofReal_mul, mul_assoc, mul_pow] using herr
  have hsmall' : |t| ≤ 1 / (4 * (K + 1)) := by
    simpa only [t, abs_mul, abs_of_nonneg hd] using hsmall
  obtain ⟨hq, hqHalf⟩ := norm_perturbation_le_of_quadratic_error hK hsmall' hmodel
  have hquad := Complex.norm_exp_sub_one_sub_id_le
    (hqHalf.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hsq : ‖q‖ ^ 2 ≤ 4 * t ^ 2 := by
    calc
      _ ≤ (2 * |t|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
      _ = _ := by rw [mul_pow, sq_abs]; ring
  have hsum : Complex.exp q - 1 - Complex.I * (t : ℂ) =
      (Complex.exp q - 1 - q) + (q - Complex.I * (t : ℂ)) := by ring
  have hnormalized : ‖Complex.exp q - 1 - Complex.I * (t : ℂ)‖ ≤ (K + 4) * t ^ 2 := by
    rw [hsum]
    have htriangle := norm_add_le (Complex.exp q - 1 - q) (q - Complex.I * (t : ℂ))
    linarith only [htriangle, hquad, hsq, hmodel]
  have hexp : Complex.exp w = ((Real.exp r : ℝ) : ℂ) * Complex.exp q := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp only [q]
    ring
  have heq : Complex.exp w - ((Real.exp r : ℝ) : ℂ) -
      Complex.I * (v : ℂ) * ((Real.exp r * d : ℝ) : ℂ) =
      ((Real.exp r : ℝ) : ℂ) * (Complex.exp q - 1 - Complex.I * (t : ℂ)) := by
    rw [hexp]
    dsimp only [t]
    push_cast
    ring
  rw [heq, norm_mul, Complex.norm_of_nonneg (Real.exp_pos r).le]
  calc
    _ ≤ Real.exp r * ((K + 4) * t ^ 2) :=
      mul_le_mul_of_nonneg_left hnormalized (Real.exp_pos r).le
    _ = _ := by dsimp only [t]; ring

/-- Squaring a normalized input retains a quadratic linear-model error.
The same height condition controls the full relative perturbation. -/
theorem norm_sq_relative_linear_remainder_le {a : ℂ} {t K : ℝ}
    (hK : 0 ≤ K) (hsmall : |t| ≤ 1 / (4 * (K + 1)))
    (herr : ‖a - 1 - Complex.I * (t : ℂ)‖ ≤ K * t ^ 2) :
    ‖a ^ 2 - 1 - Complex.I * ((2 * t : ℝ) : ℂ)‖ ≤ (2 * K + 4) * t ^ 2 := by
  obtain ⟨hsize, _⟩ := norm_perturbation_le_of_quadratic_error hK hsmall herr
  have hsq : ‖(a - 1) ^ 2‖ ≤ 4 * t ^ 2 := by
    rw [norm_pow]
    calc
      _ ≤ (2 * |t|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsize 2
      _ = _ := by rw [mul_pow, sq_abs]; ring
  have hlinear : ‖(2 : ℂ) * (a - 1 - Complex.I * (t : ℂ))‖ ≤ 2 * (K * t ^ 2) := by
    rw [norm_mul]
    norm_num only [Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left herr (by norm_num)
  have heq : a ^ 2 - 1 - Complex.I * ((2 * t : ℝ) : ℂ) =
      (2 : ℂ) * (a - 1 - Complex.I * (t : ℂ)) + (a - 1) ^ 2 := by
    push_cast
    ring
  rw [heq]
  have htriangle := norm_add_le ((2 : ℂ) * (a - 1 - Complex.I * (t : ℂ))) ((a - 1) ^ 2)
  nlinarith only [htriangle, hlinear, hsq]

/-- Squaring a positive-scale Taylor model keeps the square of that scale
and its logarithmic speed, rather than an additional derivative factor. -/
theorem norm_scaled_sq_linear_remainder_le {w : ℂ} {s v L K : ℝ}
    (hs : 0 < s) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hsmall : |v| * L ≤ 1 / (4 * (K + 1)))
    (herr : ‖w - (s : ℂ) - Complex.I * (v : ℂ) * ((s * L : ℝ) : ℂ)‖ ≤
      K * v ^ 2 * s * L ^ 2) :
    ‖w ^ 2 - ((s ^ 2 : ℝ) : ℂ) -
      Complex.I * (v : ℂ) * ((2 * s ^ 2 * L : ℝ) : ℂ)‖ ≤
      (2 * K + 4) * v ^ 2 * s ^ 2 * L ^ 2 := by
  let a := w / (s : ℂ)
  let t := v * L
  have hrelative := norm_relative_scale_linear_remainder_le hs herr
  have hmodel : ‖a - 1 - Complex.I * (t : ℂ)‖ ≤ K * t ^ 2 := by
    simpa only [a, t, Complex.ofReal_mul, mul_assoc, mul_pow] using hrelative
  have hsmall' : |t| ≤ 1 / (4 * (K + 1)) := by
    simpa only [t, abs_mul, abs_of_nonneg hL] using hsmall
  have hnormalized := norm_sq_relative_linear_remainder_le hK hsmall' hmodel
  have hsComplex : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have heq : w ^ 2 - ((s ^ 2 : ℝ) : ℂ) -
      Complex.I * (v : ℂ) * ((2 * s ^ 2 * L : ℝ) : ℂ) =
      ((s ^ 2 : ℝ) : ℂ) * (a ^ 2 - 1 - Complex.I * ((2 * t : ℝ) : ℂ)) := by
    dsimp only [a, t]
    push_cast
    field_simp [hsComplex]
  rw [heq, norm_mul, Complex.norm_of_nonneg (sq_nonneg s)]
  calc
    _ ≤ s ^ 2 * ((2 * K + 4) * t ^ 2) :=
      mul_le_mul_of_nonneg_left hnormalized (sq_nonneg s)
    _ = _ := by dsimp only [t]; ring

end Hilbert16.Separation

#print axioms Hilbert16.Separation.norm_exp_linear_remainder_le
#print axioms Hilbert16.Separation.norm_sq_relative_linear_remainder_le
#print axioms Hilbert16.Separation.norm_scaled_sq_linear_remainder_le
