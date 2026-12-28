import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.PoleFreeDenominatorFactors
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalJetContinuity
/-! # Uniform denominator coefficient bounds from a fixed pole-free disk -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set

/-- Degree and the pole-free radius alone bound every normalized
denominator coefficient. The bound precedes all numerator, parameter,
center and displacement choices. Source: 09-subdivision.tex:326–340,433–450. -/
theorem exists_normalizedDenominator_coefficient_bound (q : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ D : Polynomial ℝ, D.natDegree ≤ q →
      (∀ z ∈ Metric.ball (0 : ℂ) (2 * ρ), D.eval₂ Complex.ofRealHom z ≠ 0) →
      ∀ k ≤ q, |(normalizedRationalDenominator D).coeff k| ≤ K := by
  let C : (Fin q → ℂ) → (Fin (q + 1) → ℂ) := fun u k => (inversePolePolynomial u).coeff k.val
  have hC : Continuous C := continuous_pi fun k => inversePolePolynomial_coefficients_continuous q k.val
  have hcompact := (isCompact_closedBall (0 : Fin q → ℂ) (2 * ρ)⁻¹).image hC
  obtain ⟨K, hK⟩ := hcompact.isBounded.exists_norm_le
  refine ⟨max 1 K, le_max_left _ _, fun D hdegree hregular k hk => ?_⟩
  obtain ⟨u, hfactor, hu⟩ := exists_inversePolePolynomial_of_poleFree D hdegree
    (show 0 < 2 * ρ by linarith) hregular
  have huBall : u ∈ Metric.closedBall (0 : Fin q → ℂ) (2 * ρ)⁻¹ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (by linarith))).mpr hu
  have hcoeff := congrArg (fun P : Polynomial ℂ => P.coeff k) hfactor
  simp only [Polynomial.coeff_map, Complex.ofRealHom_eq_coe] at hcoeff
  have hcoord : |(normalizedRationalDenominator D).coeff k| = ‖C u ⟨k, Nat.lt_succ_of_le hk⟩‖ := by
    dsimp only [C]
    rw [← hcoeff, Complex.norm_real, Real.norm_eq_abs]
  rw [hcoord]
  exact (norm_le_pi_norm _ _).trans ((hK _ ⟨u, huBall, rfl⟩).trans (le_max_right _ _))

#print axioms exists_normalizedDenominator_coefficient_bound

end Hilbert16.ScalarSubdivision
