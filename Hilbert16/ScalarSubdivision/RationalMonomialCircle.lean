import Hilbert16.ScalarSubdivision.MonomialCircleRatios
/-! # Polynomial ratios from rational monomial fields on small circles -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

/-- A normalized denominator with bounded coefficients is close to one
uniformly on a small complex circle. Source: 09-subdivision.tex:326–340,470–477. -/
theorem polynomial_denominator_circle_bound (D : Polynomial ℂ) {q : ℕ}
    (hdegree : D.natDegree ≤ q) (hzero : D.coeff 0 = 1)
    {K r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) (hrone : r ≤ 1)
    (hcoeff : ∀ k ≤ q, ‖D.coeff k‖ ≤ K) {z : ℂ} (hz : ‖z‖ = r) :
    ‖D.eval z - 1‖ ≤ (q : ℝ) * K * r := by
  have heq : D.eval z - 1 = ∑ k ∈ Finset.range q, D.coeff (k + 1) * z ^ (k + 1) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdegree), Finset.sum_range_succ']
    simp only [hzero, pow_zero, mul_one, add_sub_cancel_right]
  rw [heq]
  apply (norm_sum_le _ _).trans
  have hterm (k : ℕ) (hk : k ∈ Finset.range q) : ‖D.coeff (k + 1) * z ^ (k + 1)‖ ≤ K * r := by
    rw [norm_mul, norm_pow, hz]
    have hpow : r ^ (k + 1) ≤ r := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hr (pow_le_one₀ hr hrone)
    exact mul_le_mul (hcoeff (k + 1) (by have := Finset.mem_range.mp hk; omega)) hpow
      (pow_nonneg hr _) hK
  exact (Finset.sum_le_sum hterm).trans_eq (by simp; ring)

/-- Multiplying by the exact normalized denominator converts a rational
monomial margin into a polynomial residual margin. The leading scale is
retained algebraically and disappears only when taking coefficient ratios.
Source: 09-subdivision.tex:414–419,470–477. -/
theorem rational_monomial_circle_residual (N D : Polynomial ℂ) {scale leading : ℂ}
    (hleading : leading ≠ 0) (i : ℕ) (E : ℂ → ℂ)
    {r e d : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hidentity : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      scale * N.eval z = leading * z ^ i * (1 + E z) * D.eval z)
    (hE : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖E z‖ ≤ e)
    (hD : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖D.eval z - 1‖ ≤ d) :
    ∀ z ∈ Metric.sphere (0 : ℂ) r,
      ‖(polynomialMonomialResidual N (scale / leading) i).eval z‖ ≤
        (e * (1 + d) + d) * r ^ i := by
  intro z hz
  have hnorm : ‖z‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
  have hmain : scale / leading * N.eval z = z ^ i * (1 + E z) * D.eval z := by
    apply mul_left_cancel₀ hleading
    calc
      leading * (scale / leading * N.eval z) = scale * N.eval z := by field_simp
      _ = _ := hidentity z hz
      _ = _ := by ring
  have hres : (polynomialMonomialResidual N (scale / leading) i).eval z =
      z ^ i * (E z * D.eval z + (D.eval z - 1)) := by
    simp only [polynomialMonomialResidual, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hmain]
    ring
  have hDnorm : ‖D.eval z‖ ≤ 1 + d := by
    have h := norm_add_le (D.eval z - 1) 1
    simp only [sub_add_cancel, norm_one] at h
    linarith [hD z hz]
  have herror : ‖E z * D.eval z + (D.eval z - 1)‖ ≤ e * (1 + d) + d := by
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add (mul_le_mul (hE z hz) hDnorm (norm_nonneg _) he) (hD z hz)
  rw [hres, norm_mul, norm_pow, hnorm]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left herror (pow_nonneg hr i)

theorem rational_coefficient_ratios_of_circle (N D : Polynomial ℂ) {scale leading : ℂ}
    (hleading : leading ≠ 0) (i : ℕ) (E : ℂ → ℂ)
    {r e d : ℝ} (hr : 0 < r) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hsmall : e * (1 + d) + d ≤ 1 / 2)
    (hidentity : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      scale * N.eval z = leading * z ^ i * (1 + E z) * D.eval z)
    (hE : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖E z‖ ≤ e)
    (hD : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖D.eval z - 1‖ ≤ d) :
    N.coeff i ≠ 0 ∧ 1 / 2 ≤ ‖scale / leading * N.coeff i‖ ∧
      ∀ k, k ≠ i → ‖N.coeff k / N.coeff i‖ * r ^ k / r ^ i ≤ 2 * (e * (1 + d) + d) := by
  apply polynomial_ratios_of_monomial_circle N (scale / leading) i hr
    (by positivity) hsmall
  exact rational_monomial_circle_residual N D hleading i E hr.le he hd hidentity hE hD

#print axioms polynomial_denominator_circle_bound
#print axioms rational_monomial_circle_residual
#print axioms rational_coefficient_ratios_of_circle

end Hilbert16.ScalarSubdivision
