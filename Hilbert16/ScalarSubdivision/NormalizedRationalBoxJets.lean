import Hilbert16.ScalarSubdivision.RationalBoxScaleComparison
import Hilbert16.ScalarSubdivision.RealRationalJets
/-! # Actual normalized rational jet margins and scalar box scales -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q l : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

namespace RationalDiskData

theorem normalizedData_analytic (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    {v : Space (a + 1)} (hv : v ∈ D.base) :
    AnalyticOnNhd ℂ (complexRational ((D.normalizedData hN).numerator v)
      ((D.normalizedData hN).denominator v)) (Metric.ball 0 (2 * ρ)) := by
  apply complexRational_analyticOnNhd
  intro z hz
  change (Polynomial.C (((R.denominator v).eval 0)⁻¹) * R.denominator v).eval₂
    Complex.ofRealHom z ≠ 0
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
  apply mul_ne_zero _ (D.denominator_regular v hv z hz)
  change ((((R.denominator v).eval (0 : ℝ))⁻¹ : ℝ) : ℂ) ≠ 0
  exact_mod_cast inv_ne_zero (D.denominator_center_ne hv)

theorem normalized_realJet_lower_bound (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (u : Space (a + 1) → Fin l → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hroom : 2 * ρ * B ≤ 1 / 2)
    (hfactor : ∀ v ∈ D.base, (normalizedRationalDenominator (R.denominator v)).map Complex.ofRealHom =
      inversePolePolynomial (u v))
    (hu : ∀ v ∈ D.base, ∀ k, ‖u v k‖ ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ P.region,
      c ≤ ∑ k ∈ Finset.range (M + 1),
        |iteratedDeriv k (fun t : ℝ => ((D.normalizedData hN).numerator (clockBasePoint P x)).eval t /
          ((D.normalizedData hN).denominator (clockBasePoint P x)).eval t) (P.coordinate x).2| := by
  obtain ⟨c, hc, hbound⟩ := normalized_real_rational_realJet_lower_bound M l hB D.radius_positive hroom
  refine ⟨c, hc, fun x hx => ?_⟩
  exact hbound _ _ (u (clockBasePoint P x)) (P.coordinate x).2
    ((D.normalizedData hN).numerator_degree _)
    (normalizedRationalNumerator_scale _ _ (R.numerator_degree _) (hN x hx)
      (D.denominator_center_ne (D.base_actual x hx)))
    (hfactor _ (D.base_actual x hx)) (hu _ (D.base_actual x hx)) (D.state_small x hx).le

/-- The selected order of the actual box, rather than the rational
numerator degree, determines when the first-jet terminal alternatives
apply. Source: 09-subdivision.tex:355–401. -/
theorem normalized_firstJet_lower_bound_of_box_order_le_one (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (T : UniformBoxForm P) (horder : T.order ≤ 1)
    (u : Space (a + 1) → Fin l → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hroom : 2 * ρ * B ≤ 1 / 2)
    (hfactor : ∀ v ∈ D.base, (normalizedRationalDenominator (R.denominator v)).map Complex.ofRealHom =
      inversePolePolynomial (u v))
    (hu : ∀ v ∈ D.base, ∀ k, ‖u v k‖ ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ P.region,
      c ≤ |(D.normalizedData hN).rationalValue x| +
        |(D.normalizedData hN).rationalStateDerivative x| := by
  obtain ⟨c, hc, hm⟩ := D.normalized_realJet_lower_bound hN u hB hroom hfactor hu
  exact (D.normalizedData hN).firstJet_lower_bound_of_order_le_one T horder hc hm

end RationalDiskData

end Hilbert16.ScalarSubdivision
