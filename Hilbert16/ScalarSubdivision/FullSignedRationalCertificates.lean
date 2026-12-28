import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticGraphs
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockRationalBoxJets
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalClockBands
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinablePolynomialCalculus
import Hilbert16.ScalarSubdivision.FullMarginCriticalBranches
import Hilbert16.ScalarSubdivision.MarginCriticalRootGraphs
import Hilbert16.ScalarSubdivision.RationalCriticalRootGraphs
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
/-! # Retained rational disks on signed full critical children -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P Q : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

namespace RationalDiskData

theorem fullCriticalBranch_common_room (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) (hR : R.DefinableOn (scalarClockDomain P)) (k : ℕ)
    {θ : ℝ} (hθ : 0 < θ) (G : FiniteAnalyticGraphs (D.fullCriticalRootSet hN B k θ))
    (j : OpenGraphClockBand G) {v : Space (a + 1)}
    (hv : v ∈ (D.fullCriticalBranch hN B hR k hθ G j).center.base) :
    |(D.fullCriticalBranch hN B hR k hθ G j).center.center v| < min ρ B.radius := by
  rw [D.fullCriticalBranch_center] at hv ⊢
  have hmem : Fin.snoc v (G.function j.val v) ∈ D.fullCriticalRootSet hN B k θ :=
    (G.covers _ _).mpr ⟨j.val, hv, rfl⟩
  exact ((marginCriticalRootSet_mem_iff _ _ _ _ _ _ _ _ _).mp hmem).2.1

/-- Every later same-chart physical restriction has the exact signed
rational field and a fixed larger pole-free disk. The coefficient base
is the full critical branch, even if its center is outside the physical
coordinate image. Source: 09-subdivision.tex:403–419,566–573. -/
def fullSignedNear (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) (hR : R.DefinableOn (scalarClockDomain P)) (k : ℕ)
    {θ : ℝ} (hθ : 0 < θ) (G : FiniteAnalyticGraphs (D.fullCriticalRootSet hN B k θ))
    (j : OpenGraphClockBand G) (hsub : Q.region ⊆ P.region)
    (hcoord : Q.coordinate = P.coordinate) (hscalar : Q.scalar = P.scalar)
    (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hη : η ≤ ρ / 4) :
    RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear
      (D.fullCriticalBranch hN B hR k hθ G j).center η hσ) (ρ / 4) := by
  let C := D.fullCriticalBranch hN B hR k hθ G j
  exact (D.restrictTo hsub hcoord hscalar).signedNear C.center η hσ
    (fun v hv => D.clockDomain_subset_base (C.clock_domain v hv))
    (fun v hv => (D.fullCriticalBranch_common_room hN B hR k hθ G j hv).trans_le
      (min_le_left ρ B.radius)) hη

theorem fullSignedNear_base (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) (hR : R.DefinableOn (scalarClockDomain P)) (k : ℕ)
    {θ : ℝ} (hθ : 0 < θ) (G : FiniteAnalyticGraphs (D.fullCriticalRootSet hN B k θ))
    (j : OpenGraphClockBand G) (hsub : Q.region ⊆ P.region)
    (hcoord : Q.coordinate = P.coordinate) (hscalar : Q.scalar = P.scalar)
    (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hη : η ≤ ρ / 4) :
    (D.fullSignedNear hN B hR k hθ G j hsub hcoord hscalar η hσ hη).base =
      (D.fullCriticalBranch hN B hR k hθ G j).center.base := rfl

theorem fullSignedNear_definable (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) (hR : R.DefinableOn (scalarClockDomain P)) (k : ℕ)
    {θ : ℝ} (hθ : 0 < θ) (G : FiniteAnalyticGraphs (D.fullCriticalRootSet hN B k θ))
    (j : OpenGraphClockBand G) (hsub : Q.region ⊆ P.region)
    (hcoord : Q.coordinate = P.coordinate) (hscalar : Q.scalar = P.scalar)
    (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ((R.restrictTo hsub hcoord hscalar).signedNear
      (D.fullCriticalBranch hN B hR k hθ G j).center η hσ).DefinableOn
        (D.fullCriticalBranch hN B hR k hθ G j).center.base := by
  let C := D.fullCriticalBranch hN B hR k hθ G j
  apply RationalScalarData.signedNear_definable
  exact ⟨hR.1.mono C.center.base_definable (fun v hv => C.clock_domain v hv),
    hR.2.mono C.center.base_definable (fun v hv => C.clock_domain v hv)⟩

end RationalDiskData

#print axioms RationalDiskData.fullCriticalBranch_common_room
#print axioms RationalDiskData.fullSignedNear
#print axioms RationalDiskData.fullSignedNear_base
#print axioms RationalDiskData.fullSignedNear_definable

end Hilbert16.ScalarSubdivision
