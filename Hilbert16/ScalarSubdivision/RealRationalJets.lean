import Hilbert16.ScalarSubdivision.CompactRationalJets
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.NormalizedRationalJets
import Hilbert16.ScalarSubdivision.PolynomialCoefficientScale
import Hilbert16.ScalarSubdivision.PolynomialFamilyEvaluation
import Hilbert16.ScalarSubdivision.RationalAnalytic
import Hilbert16.ScalarSubdivision.RationalJetFormula
import Hilbert16.ScalarSubdivision.RealHolomorphicJets
/-! # Real state jets of arbitrary normalized rational numerators -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set

theorem complexRational_iteratedDeriv_real (N D : Polynomial ℝ) {r z : ℝ}
    (hF : AnalyticOnNhd ℂ (complexRational N D) (Metric.ball 0 r))
    (hz : |z| < r) (k : ℕ) :
    iteratedDeriv k (complexRational N D) (z : ℂ) =
      ((iteratedDeriv k (fun t : ℝ => N.eval t / D.eval t) z : ℝ) : ℂ) := by
  have hfun : (fun t : ℝ => (complexRational N D (t : ℂ)).re) =
      (fun t : ℝ => N.eval t / D.eval t) := by
    funext t
    rw [complexRational_real, Complex.ofReal_re]
  apply Complex.ext
  · simpa only [hfun, Complex.ofReal_re] using
      (real_iteratedDeriv_eq_complex_re hF k z hz).symm
  · simpa only [Complex.ofReal_im] using
      holomorphic_jets_im_eq_zero hF
        (fun t _ => by rw [complexRational_real, Complex.ofReal_im]) k z hz

/-- All real jets through the numerator degree have a uniform positive
sum on the compact normalized pole-free family.
Source: 09-subdivision.tex:326–340,355–363. -/
theorem normalized_real_rational_realJet_lower_bound (M l : ℕ)
    {B ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ) (hroom : 2 * ρ * B ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N D : Polynomial ℝ) (u : Fin l → ℂ) (z : ℝ),
      N.natDegree ≤ M → polynomialCoefficientScale M N = 1 →
      D.map Complex.ofRealHom = inversePolePolynomial u →
      (∀ k, ‖u k‖ ≤ B) → |z| ≤ ρ →
      c ≤ ∑ k ∈ Finset.range (M + 1),
        |iteratedDeriv k (fun t : ℝ => N.eval t / D.eval t) z| := by
  obtain ⟨c, hc, hbound⟩ := normalized_real_rational_jet_lower_bound
    rational_jet_formula M l hB hρ.le hroom
  refine ⟨c, hc, fun N D u z hdeg hscale hfactor hu hz => ?_⟩
  have hfun : (fun w => N.eval₂ Complex.ofRealHom w / (inversePolePolynomial u).eval w) =
      complexRational N D := by
    funext w
    rw [← hfactor, Polynomial.eval_map]
    rfl
  have hF : AnalyticOnNhd ℂ (complexRational N D) (Metric.ball 0 (2 * ρ)) := by
    apply complexRational_analyticOnNhd
    intro w hw
    rw [← Polynomial.eval_map, hfactor]
    apply inversePolePolynomial_regular
    intro k
    have hw' : ‖w‖ < 2 * ρ := by simpa only [Metric.mem_ball, dist_zero_right] using hw
    have hnorm : ‖u k * w‖ ≤ B * (2 * ρ) := by
      rw [norm_mul]
      exact mul_le_mul (hu k) hw'.le (norm_nonneg _) hB
    nlinarith
  have hb := hbound N u z hdeg hscale hu hz
  rw [hfun] at hb
  simpa only [complexRational_iteratedDeriv_real N D hF
    (show |z| < 2 * ρ by linarith), Complex.norm_real, Real.norm_eq_abs] using hb

#print axioms complexRational_iteratedDeriv_real
#print axioms normalized_real_rational_realJet_lower_bound

end Hilbert16.ScalarSubdivision
