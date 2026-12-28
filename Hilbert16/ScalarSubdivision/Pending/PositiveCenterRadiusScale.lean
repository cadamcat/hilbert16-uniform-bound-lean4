import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
/-! # Prepared radius scale on a positive-center cell -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily)

variable {d a n m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {earlier : Fin m → Space (a + 1) → ℝ}

/-- On a prepared positive-center cell the branch radius is at most the
preparation constant times the radius scale, and that scale is nonnegative.
Let `L` be the positive center and `q` the clock base of `x`. Cell membership
is `hx.2`. The second `F.radius_bounds` comparison is `C.radius q` at most
`F.constant` times the pure representative. Rewrite that representative by
`PreparedFamily.pureRepresentative_eq_clockScale`, then `clockBasePoint_eq`,
`Fin.init_snoc`, `Fin.snoc_last`, and `preparedScaleValue`. Positivity of
`F.constant` is `constant_ge_one`. Nonnegativity of the scale is the positive
factor test on `C.radius_nonneg q` and that comparison.
Source: 09-subdivision.tex:433–470,487–495. -/
theorem positiveCenter_prepared_radius_scale
    (C : RegularCriticalBranch P B n θ)
    (F : FullCriticalPreparation C earlier)
    (cell : OpenClockCell F.partition)
    {x : Space (a + 2)}
    (hx : x ∈ preparedClockRegion C.positiveCenterPiece (F.partition.cell cell.val)) :
    0 ≤ preparedScaleValue C.positiveCenterPiece (F.prepared cell.val)
        (RegularCriticalBranch.radiusIndex n m) x ∧
      C.radius (clockBasePoint C.positiveCenterPiece x) ≤
        F.constant * preparedScaleValue C.positiveCenterPiece (F.prepared cell.val)
          (RegularCriticalBranch.radiusIndex n m) x := by
  let q := clockBasePoint C.positiveCenterPiece x
  have hq : q ∈ F.partition.cell cell.val := hx.2
  have hs : PreparedFamily.pureRepresentative (F.prepared cell.val)
      (RegularCriticalBranch.radiusIndex n m) q =
      preparedScaleValue C.positiveCenterPiece (F.prepared cell.val)
        (RegularCriticalBranch.radiusIndex n m) x := by
    rw [PreparedFamily.pureRepresentative_eq_clockScale
      (F.prepared cell.val) _ hq]
    simp only [q, preparedScaleValue, clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last]
  have hcompare := (F.radius_bounds cell.val q hq).2
  rw [hs] at hcompare
  have hconstant : 0 < F.constant := lt_of_lt_of_le zero_lt_one F.constant_ge_one
  refine ⟨?_, hcompare⟩
  exact (mul_nonneg_iff_of_pos_left hconstant).mp
    ((C.radius_nonneg q).trans hcompare)

#print axioms positiveCenter_prepared_radius_scale

end Hilbert16.ScalarSubdivision
