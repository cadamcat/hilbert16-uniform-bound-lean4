import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CompactRealRationalCoefficients
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.NormalizedScaledCoefficientData
import Hilbert16.ScalarSubdivision.PoleFreeDenominatorFactors
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ScaledCoefficientRegularity
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Compact coefficient normalization from retained pole-free disks -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

/-- Every retained denominator has a fixed-size inverse-pole tuple on
its entire coefficient base. No analytic choice of its individual poles
is needed for the compact coefficient estimate.
Source: 09-subdivision.tex:326–340. -/
theorem RationalDiskData.exists_inversePoleFamily (D : RationalDiskData R ρ) :
    ∃ u : Space (a + 1) → Fin q → ℂ,
      (∀ v ∈ D.base, (normalizedRationalDenominator (R.denominator v)).map Complex.ofRealHom =
        inversePolePolynomial (u v)) ∧
      ∀ v ∈ D.base, ∀ k, ‖u v k‖ ≤ (2 * ρ)⁻¹ := by
  classical
  have hex (v : Space (a + 1)) : ∃ u : Fin q → ℂ, v ∈ D.base →
      (normalizedRationalDenominator (R.denominator v)).map Complex.ofRealHom =
        inversePolePolynomial u ∧ ∀ k, ‖u k‖ ≤ (2 * ρ)⁻¹ := by
    by_cases hv : v ∈ D.base
    · obtain ⟨u, hu⟩ := exists_inversePolePolynomial_of_poleFree (R.denominator v)
        (R.denominator_degree v) (show 0 < 2 * ρ by linarith [D.radius_positive])
        (D.denominator_regular v hv)
      exact ⟨u, fun _ => hu⟩
    · exact ⟨fun _ => 0, fun hv' => (hv hv').elim⟩
  choose u hu using hex
  exact ⟨u, fun v hv => (hu v hv).1, fun v hv => (hu v hv).2⟩

/-- The actual larger disk itself supplies all inverse-pole bounds
needed for uniform bounded normalized coefficients. Nonvanishing on the
full coefficient base is retained. Source: 09-subdivision.tex:326–340. -/
theorem RationalDiskData.normalizedData_coefficients_bounded_of_poleFree
    (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hNbase : ∀ v ∈ D.base, R.numerator v ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ v ∈ D.base, ∀ k, |(D.normalizedData hN).coefficients v k| ≤ L := by
  obtain ⟨u, hfactor, hu⟩ := D.exists_inversePoleFamily
  exact D.normalizedData_coefficients_bounded hN hNbase u
    (inv_nonneg.mpr (by linarith [D.radius_positive])) hfactor hu

/-- A fixed smaller real state interval gives one compact regular
coefficient-state family for every nonzero retained rational disk.
The factorization and pole bounds follow from its original larger disk.
Source: 09-subdivision.tex:326–340,433–450. -/
theorem RationalDiskData.normalizedData_compact_regular_of_poleFree
    (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    {r : ℝ} (hr : 0 < r) (hroom : r ≤ ρ / 2)
    (hstate : ∀ x ∈ P.region, |(P.coordinate x).2| < r) :
    let K := compactRealRationalCoefficients M q q (2 * ρ)⁻¹ r
    IsCompact K ∧ (∀ v ∈ K, rationalStateDenominator M q (complexify v) ≠ 0) ∧
      ∀ x ∈ P.region, (D.normalizedData hN).coefficientState x ∈ K := by
  obtain ⟨u, hfactor, hu⟩ := D.exists_inversePoleFamily
  have hsmall : 2 * r * (2 * ρ)⁻¹ ≤ 1 / 2 := by
    rw [mul_inv_le_iff₀ (show 0 < 2 * ρ by linarith [D.radius_positive])]
    linarith
  let S := D.shrink hr (by linarith [D.radius_positive]) hstate
  exact S.normalizedData_compact_regular hN u le_rfl
    (inv_nonneg.mpr (by linarith [D.radius_positive])) hsmall hfactor hu

#print axioms RationalDiskData.exists_inversePoleFamily
#print axioms RationalDiskData.normalizedData_coefficients_bounded_of_poleFree
#print axioms RationalDiskData.normalizedData_compact_regular_of_poleFree

end Hilbert16.ScalarSubdivision
