import Hilbert16.ScalarSubdivision.CoefficientScaleRadius
import Hilbert16.ScalarSubdivision.InnerPolynomialBounds
/-! # Compact inner coefficients from the actual balance radius -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set

def normalizedLowerCoefficients {m : ℕ} (leading : ℝ) (lower : Fin m → ℝ)
    (s : ℝ) (j : Fin m) : ℝ := (lower j / leading) / s ^ (m - j.val)

theorem normalizedLowerCoefficients_abs {m : ℕ} (leading : ℝ) (lower : Fin m → ℝ)
    {s : ℝ} (hs : 0 < s) (j : Fin m) :
    |normalizedLowerCoefficients leading lower s j| =
      (coefficientBalanceRadius leading lower j / s) ^ (m - j.val) := by
  rw [normalizedLowerCoefficients, abs_div, abs_of_pos (pow_pos hs _), div_pow,
    coefficientBalanceRadius_pow]

theorem normalizedLowerCoefficients_bound {m : ℕ} (leading : ℝ) (lower : Fin m → ℝ)
    {s K : ℝ} (hs : 0 < s) (hK : 1 ≤ K)
    (hS : coefficientScaleRadius leading lower ≤ K * s) (j : Fin m) :
    |normalizedLowerCoefficients leading lower s j| ≤ K ^ m := by
  rw [normalizedLowerCoefficients_abs leading lower hs j]
  calc
    _ ≤ (coefficientScaleRadius leading lower / s) ^ (m - j.val) :=
      pow_le_pow_left₀ (div_nonneg (coefficientBalanceRadius_nonneg leading lower j) hs.le)
        (div_le_div_of_nonneg_right (coefficientBalanceRadius_le_scale leading lower j) hs.le) _
    _ ≤ K ^ (m - j.val) :=
      pow_le_pow_left₀ (div_nonneg (coefficientScaleRadius_nonneg leading lower) hs.le)
        ((div_le_iff₀ hs).mpr hS) _
    _ ≤ K ^ m := pow_le_pow_right₀ hK (Nat.sub_le _ _)

/-- A genuine lower coefficient survives normalization with one fixed
positive bound. Source: 09-subdivision.tex:487–505. -/
theorem normalizedLowerCoefficients_positive_lower {m : ℕ} (leading : ℝ) (lower : Fin m → ℝ)
    {s K : ℝ} (hs : 0 < s) (hK : 1 ≤ K)
    (hS : s ≤ K * coefficientScaleRadius leading lower)
    (hpos : 0 < coefficientScaleRadius leading lower) :
    ∃ j, (K ^ m)⁻¹ ≤ |normalizedLowerCoefficients leading lower s j| := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨j, hj⟩ := coefficientScaleRadius_attained leading lower hpos
  refine ⟨j, ?_⟩
  rw [normalizedLowerCoefficients_abs leading lower hs j, hj]
  have hratio : 1 / K ≤ coefficientScaleRadius leading lower / s := by
    apply (div_le_div_iff₀ hKpos hs).mpr
    simpa only [one_mul, mul_one, mul_comm] using hS
  calc
    _ ≤ (K ^ (m - j.val))⁻¹ := inv_anti₀ (pow_pos hKpos _) (pow_le_pow_right₀ hK (Nat.sub_le _ _))
    _ = (1 / K) ^ (m - j.val) := by simp only [one_div, inv_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hratio _

theorem normalizedLowerCoefficients_mem_centered {n : ℕ} (leading : ℝ)
    (lower : Fin (n + 1) → ℝ) (hmissing : lower (Fin.last n) = 0)
    {s K : ℝ} (hs : 0 < s) (hK : 1 ≤ K)
    (hupper : coefficientScaleRadius leading lower ≤ K * s)
    (hlower : s ≤ K * coefficientScaleRadius leading lower)
    (hpos : 0 < coefficientScaleRadius leading lower) :
    normalizedLowerCoefficients leading lower s ∈
      centeredCoefficientSet n (K ^ (n + 1)) ((K ^ (n + 1))⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (show 0 ≤ K ^ (n + 1) from pow_nonneg (by linarith) _)).mpr
    intro j
    simpa only [Real.norm_eq_abs] using normalizedLowerCoefficients_bound leading lower hs hK hupper j
  · simp only [normalizedLowerCoefficients, hmissing, zero_div]
  · obtain ⟨j, hj⟩ := normalizedLowerCoefficients_positive_lower leading lower hs hK hlower hpos
    exact hj.trans (Finset.single_le_sum (fun k _ => abs_nonneg
      (normalizedLowerCoefficients leading lower s k)) (Finset.mem_univ j))

#print axioms normalizedLowerCoefficients_abs
#print axioms normalizedLowerCoefficients_bound
#print axioms normalizedLowerCoefficients_positive_lower
#print axioms normalizedLowerCoefficients_mem_centered

end Hilbert16.ScalarSubdivision
