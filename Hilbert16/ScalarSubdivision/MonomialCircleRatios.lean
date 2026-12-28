import Hilbert16.ScalarSubdivision.PolynomialCircleBounds
/-! # Active polynomial monomials and small coefficient ratios -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

def polynomialMonomialResidual (P : Polynomial ℂ) (c : ℂ) (i : ℕ) : Polynomial ℂ :=
  Polynomial.C c * P - Polynomial.X ^ i

/-- A polynomial uniformly close to one monomial on a circle has an
active selected coefficient and small weighted ratios of every other
coefficient. The normalization scale cancels from the ratios.
Source: 09-subdivision.tex:414–419,470–477. -/
theorem polynomial_ratios_of_monomial_circle (P : Polynomial ℂ) (c : ℂ) (i : ℕ)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (hbound : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      ‖(polynomialMonomialResidual P c i).eval z‖ ≤ δ * r ^ i) :
    P.coeff i ≠ 0 ∧ 1 / 2 ≤ ‖c * P.coeff i‖ ∧
      ∀ k, k ≠ i → ‖P.coeff k / P.coeff i‖ * r ^ k / r ^ i ≤ 2 * δ := by
  have hcoeff := polynomial_coeff_circle_bound (polynomialMonomialResidual P c i) hr hbound
  have hlead : ‖c * P.coeff i - 1‖ ≤ δ := by
    have h := hcoeff i
    simp only [polynomialMonomialResidual, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, if_pos rfl] at h
    exact (mul_le_mul_iff_of_pos_right (pow_pos hr i)).mp h
  have htriangle : 1 ≤ ‖c * P.coeff i - 1‖ + ‖c * P.coeff i‖ := by
    have h := norm_sub_le (c * P.coeff i) (c * P.coeff i - 1)
    simpa only [sub_sub_cancel, norm_one, add_comm] using h
  have hmass : 1 / 2 ≤ ‖c * P.coeff i‖ := by linarith
  have hmasspos : 0 < ‖c * P.coeff i‖ := by linarith
  have hproduct : c * P.coeff i ≠ 0 := norm_pos_iff.mp hmasspos
  have hc : c ≠ 0 := (mul_ne_zero_iff.mp hproduct).1
  have hi : P.coeff i ≠ 0 := (mul_ne_zero_iff.mp hproduct).2
  refine ⟨hi, hmass, fun k hk => ?_⟩
  have hother : ‖c * P.coeff k‖ * r ^ k ≤ δ * r ^ i := by
    simpa only [polynomialMonomialResidual, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, if_neg hk, sub_zero] using hcoeff k
  have hquot : P.coeff k / P.coeff i = (c * P.coeff k) / (c * P.coeff i) :=
    (mul_div_mul_left _ _ hc).symm
  rw [hquot, norm_div]
  have heq : ‖c * P.coeff k‖ / ‖c * P.coeff i‖ * r ^ k / r ^ i =
      (‖c * P.coeff k‖ * r ^ k) / (‖c * P.coeff i‖ * r ^ i) := by ring
  rw [heq]
  apply (div_le_iff₀ (mul_pos hmasspos (pow_pos hr i))).mpr
  have hmass' := mul_le_mul_of_nonneg_right hmass (pow_nonneg hr.le i)
  have hδmass := mul_le_mul_of_nonneg_left hmass' (show 0 ≤ 2 * δ by positivity)
  nlinarith

#print axioms polynomial_ratios_of_monomial_circle

end Hilbert16.ScalarSubdivision
