import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CompactRealRationalCoefficients
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.NormalizedRationalCoefficientImages
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ScaledCoefficientRegularity
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Compact bounded coefficient data of actual positive-scale normalizations -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q l : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

theorem RationalDiskData.normalizedData_coefficientState (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0) (x : Space (a + 2)) :
    (D.normalizedData hN).coefficientState x =
      normalizedRationalCoefficientState M q (R.numerator (clockBasePoint P x))
        (R.denominator (clockBasePoint P x)) (P.coordinate x).2 := rfl

/-- Exact bounded inverse pole factors place every actual normalized
coefficient-state tuple in a fixed compact regular family.
Source: 09-subdivision.tex:326–340. -/
theorem RationalDiskData.normalizedData_compact_regular (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (u : Space (a + 1) → Fin l → ℂ) (hlq : l ≤ q) {B : ℝ} (hB : 0 ≤ B)
    (hroom : 2 * ρ * B ≤ 1 / 2)
    (hfactor : ∀ v ∈ D.base, (normalizedRationalDenominator (R.denominator v)).map Complex.ofRealHom =
      inversePolePolynomial (u v))
    (hu : ∀ v ∈ D.base, ∀ k, ‖u v k‖ ≤ B) :
    let K := compactRealRationalCoefficients M q l B ρ
    IsCompact K ∧ (∀ v ∈ K, rationalStateDenominator M q (complexify v) ≠ 0) ∧
      ∀ x ∈ P.region, (D.normalizedData hN).coefficientState x ∈ K := by
  refine ⟨compactRealRationalCoefficients_isCompact M q l B ρ,
    fun _ hv => compactRealRationalCoefficients_regular M q l hlq hB D.radius_positive.le hroom hv, ?_⟩
  intro x hx
  rw [D.normalizedData_coefficientState]
  exact normalizedRationalCoefficientState_mem _ _ (R.numerator_degree _) (hN x hx)
    (D.denominator_center_ne (D.base_actual x hx)) _ (hfactor _ (D.base_actual x hx)) hB
    (hu _ (D.base_actual x hx)) (D.state_small x hx).le

theorem RationalDiskData.normalizedData_coefficients_bounded (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hNbase : ∀ v ∈ D.base, R.numerator v ≠ 0)
    (u : Space (a + 1) → Fin l → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hfactor : ∀ v ∈ D.base, (normalizedRationalDenominator (R.denominator v)).map Complex.ofRealHom =
      inversePolePolynomial (u v))
    (hu : ∀ v ∈ D.base, ∀ k, ‖u v k‖ ≤ B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ v ∈ D.base, ∀ k, |(D.normalizedData hN).coefficients v k| ≤ L := by
  obtain ⟨L, hL⟩ := (compactRealRationalCoefficients_isCompact M q l B ρ).isBounded.exists_norm_le
  refine ⟨max 0 L, le_max_left _ _, fun v hv k => ?_⟩
  let y := normalizedRationalCoefficientState M q (R.numerator v) (R.denominator v) 0
  have hy : y ∈ compactRealRationalCoefficients M q l B ρ :=
    normalizedRationalCoefficientState_mem _ _ (R.numerator_degree v) (hNbase v hv)
      (D.denominator_center_ne hv) _ (hfactor v hv) hB (hu v hv)
      (by simpa only [abs_zero] using D.radius_positive.le)
  have hk := norm_le_pi_norm y (Fin.castAdd 1 k)
  simp only [y, normalizedRationalCoefficientState, stateProfileArguments, Fin.append_left,
    Real.norm_eq_abs] at hk
  exact hk.trans ((hL _ hy).trans (le_max_right _ _))

#print axioms RationalDiskData.normalizedData_coefficientState
#print axioms RationalDiskData.normalizedData_compact_regular
#print axioms RationalDiskData.normalizedData_coefficients_bounded

end Hilbert16.ScalarSubdivision
