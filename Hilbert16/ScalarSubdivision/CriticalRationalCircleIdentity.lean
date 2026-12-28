import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.ClockRationalBoxJets
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchExtensions
import Hilbert16.ScalarSubdivision.CriticalNumeratorNonvanishing
import Hilbert16.ScalarSubdivision.RationalAnalytic
import Hilbert16.ScalarSubdivision.RationalBoxComplexRoom
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Exact signed rational extensions on critical complex circles -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q n : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ} {B : UniformBoxForm P} {θ : ℝ}

/-- Both signed rational translations agree with the full translated
holomorphic field on a common complex room, including off-image centers.
The center drift and orientation sign are retained exactly.
Source: 09-subdivision.tex:407–419,433–465,470–477. -/
theorem RegularCriticalBranch.signed_rational_extension_identity
    (C : RegularCriticalBranch P B n θ) (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (ν : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {v : Space (a + 1)} (hv : v ∈ C.center.base) (hroom : |C.center.center v| < ρ)
    {z : ℂ} (hz : ‖z‖ < min ρ B.radius) :
    complexRational ((R.signedNear C.center ν hσ).numerator v)
      ((R.signedNear C.center ν hσ).denominator v) z =
        (σ : ℂ) * C.translatedExtension v ((σ : ℂ) * z) := by
  let w : ℂ := (C.center.center v : ℂ) + (σ : ℂ) * z
  have hσnorm : ‖(σ : ℂ) * z‖ = ‖z‖ := by
    rcases hσ with rfl | rfl <;> simp
  have hcenter : ‖(C.center.center v : ℂ)‖ < min ρ B.radius := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using lt_min hroom (C.center_room v hv)
  have hw : w ∈ Metric.ball (0 : ℂ) (2 * min ρ B.radius) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_add_le _ _).trans_lt (by rw [hσnorm]; linarith)
  have hbox := D.box_extension_eq_on_complex_room hN B (C.clock_domain v hv) hw
  have hden := D.denominator_regular v (D.clockDomain_subset_base (C.clock_domain v hv)) w
    ((Metric.ball_subset_ball (show 2 * min ρ B.radius ≤ 2 * ρ by
      linarith [min_le_left ρ B.radius])) hw)
  rw [(R.signedNear_polynomials C.center ν hσ v).1,
    (R.signedNear_polynomials C.center ν hσ v).2]
  change complexRational (translatedNumerator (R.numerator v) (R.denominator v)
    (C.center.center v) σ (v (Fin.last a)) (clockDerivative C.center.center v))
    (translatedPolynomial (R.denominator v) (C.center.center v) σ) z = _
  unfold RegularCriticalBranch.translatedExtension RegularCriticalBranch.shiftedExtension
  rw [hbox]
  simp only [complexRational, translatedNumerator, Polynomial.eval₂_sub,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, eval₂_translatedPolynomial,
    map_mul, Complex.ofReal_mul]
  change ((σ : ℂ) * (R.numerator v).eval₂ Complex.ofRealHom w -
    (σ : ℂ) * (v (Fin.last a) : ℂ) * (clockDerivative C.center.center v : ℂ) *
      (R.denominator v).eval₂ Complex.ofRealHom w) /
        (R.denominator v).eval₂ Complex.ofRealHom w = _
  field_simp

/-- The positive normalized scale still multiplies the exact signed
extension on every common complex circle.
Source: 09-subdivision.tex:326–340,433–465,470–477. -/
theorem RegularCriticalBranch.normalized_signed_extension_identity
    (C : RegularCriticalBranch P B n θ) (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (ν : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ρ' : ℝ}
    (D' : RationalDiskData (R.signedNear C.center ν hσ) ρ')
    (hN' : ∀ x ∈ (signedNearCenterPiece P C.center ν hσ).region,
      (R.signedNear C.center ν hσ).numerator (clockBasePoint (signedNearCenterPiece P C.center ν hσ) x) ≠ 0)
    {v : Space (a + 1)} (hv : v ∈ C.center.base) (hvD : v ∈ D'.base)
    (hNv : (R.signedNear C.center ν hσ).numerator v ≠ 0)
    (hroom : |C.center.center v| < ρ) {z : ℂ} (hz : ‖z‖ < min ρ B.radius) :
    ((D'.normalizedData hN').scale v : ℂ) *
      complexRational ((D'.normalizedData hN').numerator v)
        ((D'.normalizedData hN').denominator v) z =
      (σ : ℂ) * C.translatedExtension v ((σ : ℂ) * z) := by
  have hnorm := rationalCoefficientNormalization_identity
    ((R.signedNear C.center ν hσ).numerator v) ((R.signedNear C.center ν hσ).denominator v)
    ((R.signedNear C.center ν hσ).numerator_degree v) hNv (D'.denominator_center_ne hvD) z
  exact hnorm.symm.trans (C.signed_rational_extension_identity D hN ν hσ hv hroom hz)

#print axioms RegularCriticalBranch.signed_rational_extension_identity
#print axioms RegularCriticalBranch.normalized_signed_extension_identity

end Hilbert16.ScalarSubdivision
