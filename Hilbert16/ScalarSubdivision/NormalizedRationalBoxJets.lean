import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ActualRationalBoxJets
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.PolynomialCoefficientScale
import Hilbert16.ScalarSubdivision.PreparedRationalJetRegularity
import Hilbert16.ScalarSubdivision.RationalAnalytic
import Hilbert16.ScalarSubdivision.RationalBoxScaleComparison
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealRationalJets
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.UniformBoxRealJets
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

/-- The exact complex jets of the two actual extensions agree after
retaining the positive rational coefficient scale.
Source: 09-subdivision.tex:326–340,355–363. -/
theorem normalized_box_jet_eq (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) {x : Space (a + 2)} (hx : x ∈ P.region) (k : ℕ) :
    iteratedDeriv k (B.extension (fun j => x (Fin.castAdd 2 j))
      (P.coordinate x).1) ((P.coordinate x).2 : ℂ) =
      ((D.normalizedData hN).scale (clockBasePoint P x) : ℂ) *
        iteratedDeriv k (complexRational ((D.normalizedData hN).numerator (clockBasePoint P x))
          ((D.normalizedData hN).denominator (clockBasePoint P x))) ((P.coordinate x).2 : ℂ) := by
  have hcast : iteratedDeriv k (B.extension (fun j => x (Fin.castAdd 2 j))
      (P.coordinate x).1) ((P.coordinate x).2 : ℂ) =
      (boxRealJet B k (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 (P.coordinate x).2 : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using UniformBoxForm.jet_im_eq_zero B hx k
        (show |(P.coordinate x).2| < 2 * B.radius by
          linarith [(B.estimates x hx).1, B.radius_positive])
  rw [hcast, (D.normalizedData hN).boxRealJet_eq B hx k, Complex.ofReal_mul,
    complexRational_iteratedDeriv_real _ _
      (D.normalizedData_analytic hN (D.base_actual x hx))
      (show |(P.coordinate x).2| < 2 * ρ by linarith [D.state_small x hx, D.radius_positive]) k]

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

theorem normalized_boxScale_lower_bound (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (T : UniformBoxForm P) (u : Space (a + 1) → Fin l → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hroom : 2 * ρ * B ≤ 1 / 2)
    (hfactor : ∀ v ∈ D.base, (normalizedRationalDenominator (R.denominator v)).map Complex.ofRealHom =
      inversePolePolynomial (u v))
    (hu : ∀ v ∈ D.base, ∀ k, ‖u v k‖ ≤ B) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ P.region,
      κ * (D.normalizedData hN).scale (clockBasePoint P x) ≤
        T.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 := by
  obtain ⟨c, hc, hm⟩ := D.normalized_realJet_lower_bound hN u hB hroom hfactor hu
  exact (D.normalizedData hN).boxScale_lower_bound T hc hm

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

#print axioms RationalDiskData.normalizedData_analytic
#print axioms RationalDiskData.normalized_box_jet_eq
#print axioms RationalDiskData.normalized_realJet_lower_bound
#print axioms RationalDiskData.normalized_boxScale_lower_bound
#print axioms RationalDiskData.normalized_firstJet_lower_bound_of_box_order_le_one

end Hilbert16.ScalarSubdivision
