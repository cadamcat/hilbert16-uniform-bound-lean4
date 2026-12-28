import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockRationalBoxJets
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.RationalAnalytic
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.UniformBoxRealJets
/-! # Raw rational state jets on full clock-domain fibers -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

/-- Every raw rational jet agrees with the actual box jet on the common
real diameter, including states outside the physical coordinate image.
Source: 09-subdivision.tex:403–419,433–465. -/
theorem RationalDiskData.boxRealJet_eq_raw_on_clockDomain (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) {v : Space (a + 1)} (hv : v ∈ scalarClockDomain P)
    {s : ℝ} (hs : |s| < 2 * min ρ B.radius) (k : ℕ) :
    boxRealJet B k (Fin.init v) (v (Fin.last a)) s =
      iteratedDeriv k (fun t : ℝ => (R.numerator v).eval t / (R.denominator v).eval t) s := by
  have hNv : R.numerator v ≠ 0 := by
    obtain ⟨t, x, hx, hxy⟩ := hv
    rw [← clockBasePoint_eq_of_scalarCoordinateTuple hxy]
    exact hN x hx
  have hfun : (fun t : ℝ => (R.numerator v).eval t / (R.denominator v).eval t) =
      (fun t : ℝ => (D.normalizedData hN).scale v *
        (((D.normalizedData hN).numerator v).eval t /
          ((D.normalizedData hN).denominator v).eval t)) := by
    funext t
    have h := rationalCoefficientNormalization_identity (R.numerator v) (R.denominator v)
      (R.numerator_degree v) hNv (D.denominator_center_ne (D.clockDomain_subset_base hv)) (t : ℂ)
    rw [complexRational_real, complexRational_real, ← Complex.ofReal_mul] at h
    exact congrArg Complex.re h
  rw [hfun, iteratedDeriv_const_mul_field]
  exact D.normalized_boxRealJet_eq_on_clockDomain hN B hv hs k

#print axioms RationalDiskData.boxRealJet_eq_raw_on_clockDomain

end Hilbert16.ScalarSubdivision
