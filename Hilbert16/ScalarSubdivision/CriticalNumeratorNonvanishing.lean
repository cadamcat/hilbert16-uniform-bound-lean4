import Hilbert16.ScalarSubdivision.FullSignedRationalCertificates
import Hilbert16.ScalarSubdivision.RawRationalBoxJets
import Hilbert16.ScalarSubdivision.TranslatedNumeratorNonvanishing
/-! # Nonzero rational numerators on signed regular critical branches -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q n : ℕ} {A : PolynomialFieldFamily d a} {P Q : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ} {B : UniformBoxForm P} {θ : ℝ}

/-- The nonzero leading critical jet forbids cancellation of the whole
translated numerator. This holds on the full branch base, even when
the center is outside the physical state image.
Source: 09-subdivision.tex:407–419,433–465. -/
theorem RegularCriticalBranch.signedNear_numerator_ne
    (C : RegularCriticalBranch P B n θ) (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {v : Space (a + 1)} (hv : v ∈ C.center.base) :
    (R.signedNear C.center η hσ).numerator v ≠ 0 := by
  have hcommon : |C.center.center v| < min ρ B.radius :=
    lt_min (hroom v hv) (C.center_room v hv)
  have hcommon2 : |C.center.center v| < 2 * min ρ B.radius := by
    have hr : 0 < min ρ B.radius := lt_min D.radius_positive B.radius_positive
    linarith
  have hD : (R.denominator v).eval (C.center.center v) ≠ 0 := by
    have h := D.denominator_regular v (D.clockDomain_subset_base (C.clock_domain v hv))
      (C.center.center v : ℂ) (by
        simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        linarith [hroom v hv, D.radius_positive])
    change (R.denominator v).eval₂ Complex.ofRealHom (Complex.ofRealHom (C.center.center v)) ≠ 0 at h
    rw [Polynomial.eval₂_at_apply] at h
    intro hz
    exact h (by rw [hz, map_zero])
  have hjet := C.jet_leading_ne_zero hv
  change boxRealJet B (n + 1) (Fin.init v) (v (Fin.last a)) (C.center.center v) ≠ 0 at hjet
  rw [D.boxRealJet_eq_raw_on_clockDomain hN B (C.clock_domain v hv) hcommon2 (n + 1)] at hjet
  rw [(R.signedNear_polynomials C.center η hσ v).1]
  exact translatedNumerator_ne_zero_of_jet _ _ _ _ _ hσ hD (Nat.succ_pos n) hjet

end Hilbert16.ScalarSubdivision
