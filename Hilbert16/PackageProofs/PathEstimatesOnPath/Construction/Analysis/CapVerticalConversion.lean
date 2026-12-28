import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

/- Proof sketch. `exp (1/2) ≤ 2` and `exp (-(1/2)) ≥ 1/2` give `y / 2 ≤ η ≤ 2 y`.
Then `min x η ≤ 2 min x y ≤ 4 g` and `min 1 (x / η) ≤ min 1 (2 x / y) ≤ 2 min 1 (x / y)`, so
`1 + min 1 (x/η) Λ ≤ 1 + 2 K₁ p ≤ (1 + 2 K₁) p` (`p ≥ 1`); raise to the power `r ≤ S`
(`pow_le_pow_left₀`, then `pow_le_pow_right₀` for both factors, which are `≥ 1`). -/
/-- Conversion of the jet bound of the entire cap along a vertical segment, where the modulus
`η` of the cap value is within `e^(±1/2)` of its real value `y`. -/
theorem cap_vertical_conversion {x y η g K Λ K₁ p : ℝ} {r S : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hηlow : y * Real.exp (-(1 / 2)) ≤ η) (hηup : η ≤ y * Real.exp (1 / 2)) (hK : 0 ≤ K)
    (hΛ : 0 ≤ Λ) (hK₁ : 0 ≤ K₁) (hgxy : min x y ≤ 2 * g) (hp : 1 ≤ p)
    (hcm : min 1 (x / y) * Λ ≤ K₁ * p) (hrS : r ≤ S) :
    K * min x η * (1 + min 1 (x / η) * Λ) ^ r ≤ 4 * K * (1 + 2 * K₁) ^ S * g * p ^ S := by
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    exact (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)).mp hlog
  have hexpneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    rw [Real.exp_neg]
    have h := one_div_le_one_div_of_le (Real.exp_pos (1 / 2)) hexp
    simpa [one_div] using h
  have hηlower : y / 2 ≤ η := by
    calc
      y / 2 = y * (1 / 2) := by ring
      _ ≤ y * Real.exp (-(1 / 2)) := mul_le_mul_of_nonneg_left hexpneg hy.le
      _ ≤ η := hηlow
  have hηupper : η ≤ 2 * y := by
    calc
      η ≤ y * Real.exp (1 / 2) := hηup
      _ ≤ y * 2 := mul_le_mul_of_nonneg_left hexp hy.le
      _ = 2 * y := by ring
  have hη : 0 < η := lt_of_lt_of_le (by positivity) hηlower
  have hg : 0 < g := by
    have hmin : 0 < min x y := lt_min hx hy
    have : 0 < 2 * g := lt_of_lt_of_le hmin hgxy
    nlinarith
  have hminxy : min x η ≤ 2 * min x y := by
    by_cases hxy : x ≤ y
    · calc
        min x η ≤ x := min_le_left _ _
        _ ≤ 2 * x := by nlinarith
        _ = 2 * min x y := by rw [min_eq_left hxy]
    · have hyx : y ≤ x := le_of_not_ge hxy
      calc
        min x η ≤ η := min_le_right _ _
        _ ≤ 2 * y := hηupper
        _ = 2 * min x y := by rw [min_eq_right hyx]
  have hminxη : min x η ≤ 4 * g := by
    calc
      min x η ≤ 2 * min x y := hminxy
      _ ≤ 2 * (2 * g) := mul_le_mul_of_nonneg_left hgxy (by norm_num)
      _ = 4 * g := by ring
  have hyη : y ≤ 2 * η := by nlinarith
  have hdiv : x / η ≤ 2 * (x / y) := by
    calc
      x / η = 2 * (x / (2 * η)) := by field_simp [ne_of_gt hη]
      _ ≤ 2 * (x / y) := by
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hx.le hy hyη) (by norm_num)
  have hminratio : min 1 (x / η) ≤ 2 * min 1 (x / y) := by
    calc
      min 1 (x / η) ≤ min 1 (2 * (x / y)) := min_le_min le_rfl hdiv
      _ ≤ 2 * min 1 (x / y) := by
        by_cases hxy : x / y ≤ 1
        · calc
            min 1 (2 * (x / y)) ≤ 2 * (x / y) := min_le_right _ _
            _ = 2 * min 1 (x / y) := by rw [min_eq_right hxy]
        · have hyx : 1 ≤ x / y := le_of_not_ge hxy
          calc
            min 1 (2 * (x / y)) ≤ 1 := min_le_left _ _
            _ ≤ 2 * 1 := by norm_num
            _ = 2 * min 1 (x / y) := by rw [min_eq_left hyx]
  have hterm : min 1 (x / η) * Λ ≤ 2 * K₁ * p := by
    calc
      min 1 (x / η) * Λ ≤ (2 * min 1 (x / y)) * Λ :=
        mul_le_mul_of_nonneg_right hminratio hΛ
      _ = 2 * (min 1 (x / y) * Λ) := by ring
      _ ≤ 2 * (K₁ * p) := mul_le_mul_of_nonneg_left hcm (by norm_num)
      _ = 2 * K₁ * p := by ring
  have hbase : 1 + min 1 (x / η) * Λ ≤ (1 + 2 * K₁) * p := by
    calc
      1 + min 1 (x / η) * Λ ≤ 1 + 2 * K₁ * p := by linarith [hterm]
      _ ≤ (1 + 2 * K₁) * p := by nlinarith [hp]
  have hminratioPos : 0 < min 1 (x / η) := lt_min (by norm_num) (div_pos hx hη)
  have hbaseOne : 1 ≤ 1 + min 1 (x / η) * Λ := by
    have htermNonneg : 0 ≤ min 1 (x / η) * Λ := mul_nonneg hminratioPos.le hΛ
    linarith
  have hfactorOne : 1 ≤ 1 + 2 * K₁ := by
    nlinarith [hK₁]
  have hpowerBaseOne : 1 ≤ (1 + 2 * K₁) * p := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ (1 + 2 * K₁) * p :=
        mul_le_mul hfactorOne hp (by norm_num) (by linarith [hfactorOne])
  have hpow : (1 + min 1 (x / η) * Λ) ^ r ≤ ((1 + 2 * K₁) * p) ^ S := by
    calc
      (1 + min 1 (x / η) * Λ) ^ r ≤ ((1 + 2 * K₁) * p) ^ r :=
        pow_le_pow_left₀ (le_trans (by norm_num) hbaseOne) hbase _
      _ ≤ ((1 + 2 * K₁) * p) ^ S := pow_le_pow_right₀ hpowerBaseOne hrS
  calc
    K * min x η * (1 + min 1 (x / η) * Λ) ^ r ≤
        (K * (4 * g)) * (1 + min 1 (x / η) * Λ) ^ r := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hminxη hK)
        (pow_nonneg (le_trans (by norm_num) hbaseOne) r)
    _ ≤ (K * (4 * g)) * ((1 + 2 * K₁) * p) ^ S :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 4 * K * (1 + 2 * K₁) ^ S * g * p ^ S := by
      rw [mul_pow]
      ring

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
