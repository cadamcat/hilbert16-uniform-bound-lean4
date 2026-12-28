import Hilbert16.ScalarSubdivision.CompactRationalJets
import Hilbert16.ScalarSubdivision.FiniteCoefficientPolynomials
import Hilbert16.ScalarSubdivision.NormalizedCoefficientCompactness
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.PolynomialCoefficientScale
import Hilbert16.ScalarSubdivision.RationalJetContinuity
import Hilbert16.ScalarSubdivision.RationalJetFormulaGoal
/-! # Uniform jets for arbitrary normalized real rational numerators -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set

theorem normalized_real_rational_jet_lower_bound (hformula : RationalJetFormulaStatement)
    (M q : ℕ) {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hroom : 2 * R * B ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : Polynomial ℝ) (u : Fin q → ℂ) (z : ℝ),
      P.natDegree ≤ M → polynomialCoefficientScale M P = 1 →
      (∀ k, ‖u k‖ ≤ B) → |z| ≤ R →
      c ≤ ∑ k ∈ Finset.range (M + 1),
        ‖iteratedDeriv k (fun w => P.eval₂ Complex.ofRealHom w /
          (inversePolePolynomial u).eval w) (z : ℂ)‖ := by
  obtain ⟨c, hc, hbound⟩ := normalized_rational_jet_lower_bound hformula M q hB hR hroom
  refine ⟨c, hc, fun P u z hdegree hscale hu hz => ?_⟩
  let x : NormalizedRationalParameter M q := ((fun k => P.coeff k.val, u), z)
  have hx : x ∈ normalizedRationalParameterSet M q B R := by
    refine ⟨⟨hscale, ?_⟩, abs_le.mp hz⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hB).mpr hu
  have hP : finiteComplexCoefficientPolynomial x.1.1 = P.map Complex.ofRealHom := by
    unfold finiteComplexCoefficientPolynomial
    rw [finiteCoefficientPolynomial_reconstruct P hdegree]
  have h := hbound x hx
  simpa only [hP, Polynomial.eval_map] using h

#print axioms normalized_real_rational_jet_lower_bound

end Hilbert16.ScalarSubdivision
