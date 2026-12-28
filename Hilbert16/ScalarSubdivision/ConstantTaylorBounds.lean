import Hilbert16.ScalarSubdivision.ConstantTaylorFields
/-! # Relative bounds for a constant-dominated Taylor field -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

theorem normalized_positive_term_bound {b S η : ℝ} {k : ℕ} (hk : 0 < k)
    (hS : 0 ≤ S) (hη : 0 ≤ η) (hηone : η ≤ 1)
    (hweight : |b| * S ^ k ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ η * S) :
    ‖(b : ℂ) * z ^ k‖ ≤ η := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  calc
    _ ≤ |b| * (η * S) ^ k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hz k) (abs_nonneg _)
    _ = (|b| * S ^ k) * η ^ k := by rw [mul_pow]; ring
    _ ≤ 1 * η ^ k := mul_le_mul_of_nonneg_right hweight (pow_nonneg hη k)
    _ ≤ η := by
      rw [one_mul]
      obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      rw [hl, pow_succ]
      exact mul_le_of_le_one_left hη (pow_le_one₀ hη hηone)

/-- A state small relative to the constant-attaining scale makes all
positive Taylor terms a small fraction of the constant coefficient.
Source: 09-subdivision.tex:454–465. -/
theorem constantTaylorCorrection_bound (c : ℕ → ℝ) (m : ℕ) (H : ℂ → ℂ)
    {S η M : ℝ} (hS : 0 ≤ S) (hη : 0 ≤ η) (hηone : η ≤ 1)
    (hweight : ∀ k ∈ Finset.range m, |c (k + 1) / c 0| * S ^ (k + 1) ≤ 1)
    (hleading : |c m / c 0| * S ^ m ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ η * S) (hH : ‖H z‖ ≤ M) :
    ‖constantTaylorCorrection c m H z‖ ≤ (m : ℝ) * η + ‖z‖ * M := by
  have hzS : ‖z‖ ≤ S := hz.trans (mul_le_of_le_one_left hS hηone)
  have hlead : |c m / c 0| * ‖z‖ ^ m ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzS m) (abs_nonneg _)).trans hleading
  unfold constantTaylorCorrection
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    exact (Finset.sum_le_sum (fun k hk => normalized_positive_term_bound
      (Nat.succ_pos k) hS hη hηone (hweight k hk) hz)).trans_eq (by simp)
  · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, pow_succ]
    calc
      _ = (|c m / c 0| * ‖z‖ ^ m) * ‖z‖ * ‖H z‖ := by ring
      _ ≤ 1 * ‖z‖ * M := mul_le_mul (mul_le_mul_of_nonneg_right hlead (norm_nonneg _))
        hH (norm_nonneg _) (by positivity)
      _ = ‖z‖ * M := by ring

#print axioms normalized_positive_term_bound
#print axioms constantTaylorCorrection_bound

end Hilbert16.ScalarSubdivision
