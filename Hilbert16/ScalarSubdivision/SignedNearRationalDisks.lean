import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CenterSignSubdivision
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.MovingCenterRationalData
import Hilbert16.ScalarSubdivision.NearCenterClockPieces
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalDiskTransforms
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Exact rational disks after signed near-center translation -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The exact translated numerator includes the full derivative of the
moving center. Both signs retain fixed state-degree bounds.
Source: 09-subdivision.tex:407–419. -/
def RationalScalarData.signedNear (R : RationalScalarData P M q) (C : ClockBandCenter a)
    (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    RationalScalarData (signedNearCenterPiece P C η hσ) (max M q) q :=
  (R.restrictTo (Q := nearCenterClockPiece P C η) (fun _ hx => hx.1.1) rfl rfl).movingCenter
    C.value hσ (clockBandDomain (nearCenterClockPiece P C η) C σ)

theorem RationalScalarData.signedNear_polynomials (R : RationalScalarData P M q)
    (C : ClockBandCenter a) (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (v : Space (a + 1)) :
    (R.signedNear C η hσ).numerator v = translatedNumerator (R.numerator v) (R.denominator v)
      (C.center v) σ (v (Fin.last a)) (deriv (C.value (Fin.init v)) (v (Fin.last a))) ∧
      (R.signedNear C η hσ).denominator v = translatedPolynomial (R.denominator v) (C.center v) σ := by
  constructor <;> simp only [RationalScalarData.signedNear, RationalScalarData.movingCenter,
    RationalScalarData.restrictTo, ClockBandCenter.value, Fin.snoc_init_self]

theorem RationalScalarData.signedNear_definable (R : RationalScalarData P M q)
    (C : ClockBandCenter a) (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hR : R.DefinableOn C.base) : (R.signedNear C η hσ).DefinableOn C.base := by
  apply RationalScalarData.movingCenter_definable
  · exact C.base_definable
  · exact hR
  · simpa only [ClockBandCenter.value, Fin.snoc_init_self] using C.center_definable
  · exact C.derivative_definable

/-- The old disk is first restricted to the actual center branch base.
The center bound is required on that base only. The signed state interval
fits the new fixed smaller disk, whose denominator is still pole-free.
Source: 09-subdivision.tex:403–419,566–573. -/
def RationalDiskData.signedNear {R : RationalScalarData P M q} {ρ : ℝ}
    (D : RationalDiskData R ρ) (C : ClockBandCenter a) (η : ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hbase : C.base ⊆ D.base)
    (hcenter : ∀ v ∈ C.base, |C.center v| < ρ) (hη : η ≤ ρ / 4) :
    RationalDiskData (R.signedNear C η hσ) (ρ / 4) := by
  let E := D.restrictTo (Q := nearCenterClockPiece P C η) (fun _ hx => hx.1.1) rfl rfl
  have hactual : ∀ x ∈ (nearCenterClockPiece P C η).region,
      clockBasePoint (nearCenterClockPiece P C η) x ∈ C.base := fun _ hx => hx.1.2
  let F := E.onBase C.base C.base_definable hbase hactual
  apply F.movingCenter C.value hσ (clockBandDomain (nearCenterClockPiece P C η) C σ)
    (show 0 < ρ / 4 by linarith [D.radius_positive])
  · intro v hv
    simpa only [ClockBandCenter.value, Fin.snoc_init_self] using
      (show |C.center v| + 2 * (ρ / 4) ≤ 2 * ρ by linarith [hcenter v hv, D.radius_positive])
  · intro x hx
    exact ((signedNearCenterPiece_state_bounds P C η hσ hx).2).trans_le hη

theorem RationalDiskData.signedNear_base {R : RationalScalarData P M q} {ρ : ℝ}
    (D : RationalDiskData R ρ) (C : ClockBandCenter a) (η : ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hbase : C.base ⊆ D.base)
    (hcenter : ∀ v ∈ C.base, |C.center v| < ρ) (hη : η ≤ ρ / 4) :
    (D.signedNear C η hσ hbase hcenter hη).base = C.base := rfl

#print axioms RationalScalarData.signedNear
#print axioms RationalScalarData.signedNear_polynomials
#print axioms RationalScalarData.signedNear_definable
#print axioms RationalDiskData.signedNear
#print axioms RationalDiskData.signedNear_base

end Hilbert16.ScalarSubdivision
