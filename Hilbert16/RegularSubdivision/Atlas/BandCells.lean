import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Atlas.Basic
import Hilbert16.RegularSubdivision.Atlas.PoleSplit
import Hilbert16.RegularSubdivision.Init.PoleInitialForms
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PolePrefactorData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Literal chart atlases on the prepared cells of a pole band

The prepared clock of a cell is a parameter-only shift of the band clock, and
the moving state center of the band (the real part of the nearest pole) has an
exact prepared representation in that clock on the cell, with bounded unit
arguments. Hence a literal chart atlas of the parent physical chart gives one
on every prepared cell. Inside a cell, the initial pole split uses only
parameter-only clock shifts, restrictions, and state scalings and shifts by
prepared data of the cell, so the cell atlas passes to every initial piece.
Source: 09-subdivision.tex:148–340,662–666,746–764.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}

/-- The slot of the nearest real pole center in the prepared pole-band data. -/
def poleBandCenterIndex (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F) (m : ℕ) :
    Fin (poleBandDataCount f F j m) :=
  Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd m (0 : Fin 3)))))

theorem poleBandJointData_center (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ) :
    poleBandJointData f F j i earlier (poleBandCenterIndex f F j m) =
      (regularPoleBandCenters F j).center i.1 := by
  simp only [poleBandJointData, jointRadiusData, poleBandExtraData, poleBandCenterIndex,
    Fin.append_right, Fin.append_left]
  rfl

/-- Every prepared cell of a nearest-pole chart has a literal chart atlas when
its parent chart has one: the new clock is a parameter-only shift, and the
nearest real pole center is prepared in the new clock on the cell.
Source: 09-subdivision.tex:148–206,662–666,746–764. -/
theorem nearestCenterBand_cellPiece_atlas (P : ScalarIdentityPiece A)
    (hP : P.HasLiteralChartAtlas)
    (c : OpenStratifiedClockCell (nearestCenterBand f F j i).preparation) :
    (preparedClockPiece (nearestCenterPiece P (regularPoleBandCenters F j) i)
      ((nearestCenterBand f F j i).preparation.definableCell c.val) c.property
      ((nearestCenterBand f F j i).preparation.prepared c.val)).HasLiteralChartAtlas := by
  refine preparedClock_movingCenter_atlas P hP _ (stateSign_sign i.2) _ _ c.property _
    (poleBandCenterIndex f F j _) (fun x _ => ?_)
  rw [poleBandJointData_center, clockBasePoint_eq]
  rfl

end Hilbert16.ScalarSubdivision
