import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.ScalarBounds
/-! # Numerical thresholds for an early leading-modulus comparison -/

noncomputable section

namespace Hilbert16.OneRateLayers.PrefixLeadModulus

open Set Filter
open scoped Topology

/-- A fixed power of the logarithm of a gap at most quadratic in the room
logarithm is smaller than that room logarithm, past a fixed threshold. -/
theorem near_gap_polylog_threshold (p : ℕ) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∀ g : ℝ,
      1 ≤ g → g ≤ x ^ 2 → (1 + Real.log g) ^ p ≤ x := by
  have hzero : Tendsto (fun x : ℝ => 3 ^ p * (Real.log x ^ p / x)) atTop (𝓝 0) := by
    simpa only [one_mul, mul_one, add_zero, mul_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 p one_ne_zero).const_mul ((3 : ℝ) ^ p)
  obtain ⟨U, hU⟩ := eventually_atTop.1 (hzero (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨max (Real.exp 1) U, ?_, ?_⟩
  · have h := Real.add_one_le_exp (1 : ℝ)
    exact (by linarith : (1 : ℝ) ≤ Real.exp 1).trans (le_max_left _ _)
  intro x hx g hg hgx
  have hxe : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hxe
  have hlogx : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxe
    simpa only [Real.log_exp] using h
  have hlogg : Real.log g ≤ 2 * Real.log x := by
    have h := Real.log_le_log (by linarith : 0 < g) hgx
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hbase : 1 + Real.log g ≤ 3 * Real.log x := by linarith
  have hbase0 : 0 ≤ 1 + Real.log g := by linarith [Real.log_nonneg hg]
  have hpow := pow_le_pow_left₀ hbase0 hbase p
  have hquot := hU x ((le_max_right _ _).trans hx)
  change 3 ^ p * (Real.log x ^ p / x) < 1 at hquot
  have hupper : 3 ^ p * Real.log x ^ p ≤ x := by
    rw [← mul_div_assoc] at hquot
    exact ((div_lt_iff₀ hx0).mp hquot).le.trans_eq (one_mul _)
  exact (hpow.trans_eq (mul_pow _ _ _)).trans hupper

/-- If the inverse logarithm is at most logarithmic in a room logarithm,
its fixed polynomial speed bound is small against the room logarithm. -/
theorem slow_child_polylog_threshold (p : ℕ) (A M η : ℝ)
    (hA : 0 < A) (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∀ y : ℝ,
      1 ≤ y → Real.exp y ≤ A * x ^ 2 →
      M * y * (1 + Real.log y) ^ p / x ≤ η := by
  let D := |Real.log A| + 3
  have hD : 0 < D := by dsimp [D]; linarith [abs_nonneg (Real.log A)]
  have hzero : Tendsto
      (fun x : ℝ => (M * D * (D + 1) ^ p) * (Real.log x ^ (p + 1) / x))
      atTop (𝓝 0) := by
    simpa only [one_mul, mul_one, add_zero, mul_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 (p + 1) one_ne_zero).const_mul
        (M * D * (D + 1) ^ p)
  obtain ⟨U, hU⟩ := eventually_atTop.1 (hzero (Iio_mem_nhds hη))
  refine ⟨max (Real.exp 1) U, ?_, ?_⟩
  · have h := Real.add_one_le_exp (1 : ℝ)
    exact (by linarith : (1 : ℝ) ≤ Real.exp 1).trans (le_max_left _ _)
  intro x hx y hy hexp
  have hxe : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hxe
  have hlogx : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxe
    simpa only [Real.log_exp] using h
  have hylog : y ≤ Real.log A + 2 * Real.log x := by
    have h := Real.log_le_log (Real.exp_pos y) hexp
    rwa [Real.log_exp, Real.log_mul hA.ne' (pow_pos hx0 2).ne', Real.log_pow] at h
  have hyD : y ≤ D * Real.log x := by
    have h0 := le_abs_self (Real.log A)
    have h1 := mul_le_mul_of_nonneg_left hlogx (abs_nonneg (Real.log A))
    dsimp only [D]
    nlinarith
  have hly : 1 + Real.log y ≤ (D + 1) * Real.log x := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < y)
    nlinarith
  have hpow := pow_le_pow_left₀ (by linarith [Real.log_nonneg hy]) hly p
  have hnum : M * y * (1 + Real.log y) ^ p ≤
      (M * D * (D + 1) ^ p) * Real.log x ^ (p + 1) := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hyD hM) hpow
      (pow_nonneg (by linarith [Real.log_nonneg hy]) p) (by positivity)
    exact h.trans_eq (by rw [mul_pow, pow_succ]; ring)
  have hquot := hU x ((le_max_right _ _).trans hx)
  change (M * D * (D + 1) ^ p) * (Real.log x ^ (p + 1) / x) < η at hquot
  have hquot' : (M * D * (D + 1) ^ p) * Real.log x ^ (p + 1) / x ≤ η := by
    rw [mul_div_assoc]
    exact hquot.le
  exact (div_le_div_of_nonneg_right hnum hx0.le).trans hquot'

end Hilbert16.OneRateLayers.PrefixLeadModulus
