import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockCellRestrictions
import Hilbert16.ScalarSubdivision.CoefficientClockSubdivision
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.FullCriticalPreparedSubdivision
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
/-! # Clock cells of a signed near chart

The clock base of a signed near chart on a full critical branch already
lies in the nonvanishing center base. The open clock cells of the fixed
preparation therefore subdivide that chart. A point whose last clock
coordinate vanishes is not in the chart.
Source: 09-subdivision.tex:50–67,158–174,433–470.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a n m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {C : RegularCriticalBranch P B n θ}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- A signed near chart of a full critical branch subdivides into the open
clock cells of its fixed preparation. Every clock base point of the chart
lies in the nonvanishing center base.
Source: 09-subdivision.tex:50–67,158–174,433–470. -/
theorem exists_signedNear_clockCell_subdivision
    (F : FullCriticalPreparation C earlier) (Q : ScalarIdentityPiece A)
    (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ T : ScalarPieceSubdivision (signedNearCenterPiece Q C.center η hσ),
      ∀ l, ∃ j : OpenClockCell F.partition,
        T.piece l = clockCellRestriction (signedNearCenterPiece Q C.center η hσ)
          (F.partition.cell j.val) (F.partition.definableCell j.val) j.property := by
  exact exists_clockCellRestrictionSubdivision
    (signedNearCenterPiece Q C.center η hσ) F.partition
    (fun x hx => F.signedNear_base Q η hσ hx)

#print axioms exists_signedNear_clockCell_subdivision

end Hilbert16.ScalarSubdivision
