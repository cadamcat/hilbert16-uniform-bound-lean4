import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.PositiveCriticalTerminalFamilies
import Hilbert16.ScalarSubdivision.CenterSignSubdivision
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.NearCenterClockPieces
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PositiveCenterCellSplit
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
/-!
Proof sketch:
- Intersect the prepared positive-center cell with its positive signed-near chart.
- The intersection inherits the positive cell's region, coordinate, and scalar.
- The signed-near state bounds give the required absolute displacement window.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a n m : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {B : UniformBoxForm P} {θ : ℝ}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- Intersecting a prepared positive-center cell with its signed-near chart
retains the positive coordinates and supplies a strict displacement window.
Source: 09-subdivision.tex:403–419,467–493,540–573. -/
theorem positiveSignedPreparedCell_window_reg
    (C : RegularCriticalBranch P B n θ)
    (F : FullCriticalPreparation C earlier)
    (cell : OpenClockCell F.partition) {ν η : ℝ}
    (hν : 0 < ν) (hη : 0 < η) (hην : η ≤ ν) :
    let L := signedNearCenterPiece P C.center ν (stateSign_sign true)
    let N := signedNearCenterPiece P C.center η (stateSign_sign true)
    let Q := intersectScalarPiece (positiveCenterCellPiece C F cell) N
    Q.region ⊆ L.region ∧
    Q.region ⊆ (positiveCenterCellPiece C F cell).region ∧
      Q.coordinate = C.positiveCenterPiece.coordinate ∧
      Q.scalar = C.positiveCenterPiece.scalar ∧
      ∀ x ∈ Q.region, |(C.positiveCenterPiece.coordinate x).2| < η := by
  intro L N Q
  obtain ⟨-, hNcoord, -⟩ := C.positive_signedNear_restriction_reg (S := P) subset_rfl rfl rfl η
  have _ := hν
  have _ := hη
  refine ⟨?_, fun _ hx => hx.2, rfl, rfl, ?_⟩
  · intro x hx
    exact ⟨⟨hx.1.1.1, lt_of_lt_of_le hx.1.1.2 hην⟩, hx.1.2.1, hx.1.2.2⟩
  · intro x hx
    have hb := (signedNearCenterPiece_state_bounds P C.center η (stateSign_sign true) hx.1).2
    rwa [hNcoord] at hb

#print axioms positiveSignedPreparedCell_window_reg

end Hilbert16.ScalarSubdivision
