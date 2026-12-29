import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.SmallScaleInnerOuter
/-! # Scale and state pieces of one positive-center cell -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily)

variable {d a n m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {earlier : Fin m → Space (a + 1) → ℝ}

/-- The positive-center chart cut to one prepared cell. The coordinate and
the scalar stay those of the positive center.
Source: 09-subdivision.tex:467–493. -/
def positiveCenterCellPiece (C : RegularCriticalBranch P B n θ)
    (F : FullCriticalPreparation C earlier) (cell : OpenClockCell F.partition) :
    ScalarIdentityPiece A :=
  restrictScalarPiece C.positiveCenterPiece
    (preparedClockRegion C.positiveCenterPiece (F.partition.cell cell.val))
    (fun _ hx => hx.1)
    (preparedClockDomain C.positiveCenterPiece (F.partition.definableCell cell.val)
      cell.property (F.prepared cell.val)).fiber_open
    (preparedClockDomain C.positiveCenterPiece (F.partition.definableCell cell.val)
      cell.property (F.prepared cell.val)).definable

/-- The centered state is positive on the positive-center chart.
Source: 09-subdivision.tex:158–174. -/
theorem positiveCenter_state_pos (C : RegularCriticalBranch P B n θ)
    {x : Space (a + 2)} (hx : x ∈ C.positiveCenterPiece.region) :
    0 < (C.positiveCenterPiece.coordinate x).2 := by
  simpa only [RegularCriticalBranch.positiveCenterPiece, clockBandPiece] using
    movingCenterPiece_positive_state P C.center.value (Or.inl rfl)
      (clockBandDomain P C.center 1) x hx

end Hilbert16.ScalarSubdivision
