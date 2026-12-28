import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.OuterCutoffRegions
import Hilbert16.RegularSubdivision.Box.PreparedOuterCutoff
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.Pending.PositiveCenterRadiusScale
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedOuterDomains
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.SmallScaleInnerOuter
/-! # Far small-scale points inside the positive-center cutoff -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily)

variable {d a n m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {earlier : Fin m → Space (a + 1) → ℝ}

/-- A far small-scale point of the positive center lies in the outer cutoff
of that prepared cell. `positiveCenter_prepared_radius_scale` supplies the
nonnegative scale and the bound by `F.constant` on the whole clock region.
`smallScaleOuterPiece_radius_tube` at that constant, with `K ≤ (α / 2) * H`
and `η ≤ δCut`, gives state below `δCut` and radius strictly below
`(α / 2) * state`. The clock projection `hx.2.1` is membership in
`preparedClockRegion`, which is the parent region. The parent coordinate is
the positive-center coordinate, so those three facts are the cutoff region.
Source: 09-subdivision.tex:487–495,540–571. -/
theorem smallScaleOuter_mem_positive_cutoff_reg
    (C : RegularCriticalBranch P B n θ)
    (F : FullCriticalPreparation C earlier)
    (cell : OpenClockCell F.partition)
    {H α δScale η δCut : ℝ} (hα : 0 < α)
    (hfac : F.constant ≤ (α / 2) * H) (hη : η ≤ δCut)
    {x : Space (a + 2)}
    (hx : x ∈ (smallScaleOuterPiece C.positiveCenterPiece
        (F.partition.definableCell cell.val) cell.property
        (F.prepared cell.val) (RegularCriticalBranch.radiusIndex n m)
        (H := H) δScale η).region) :
    x ∈ outerCutoffRegion_reg
      (restrictScalarPiece C.positiveCenterPiece
        (preparedClockRegion C.positiveCenterPiece (F.partition.cell cell.val))
        (fun _ hx => hx.1)
        (preparedClockRegion_fiber_open_reg C.positiveCenterPiece cell.property)
        (preparedClockRegion_definable_reg C.positiveCenterPiece
          (F.partition.definableCell cell.val)))
      (fun y => C.radius (clockBasePoint C.positiveCenterPiece y)) α δCut := by
  have hconst : 0 < F.constant := lt_of_lt_of_le zero_lt_one F.constant_ge_one
  have hscale (y : Space (a + 2))
      (hy : y ∈ preparedClockRegion C.positiveCenterPiece
        (F.partition.cell cell.val)) :
      0 ≤ preparedScaleValue C.positiveCenterPiece (F.prepared cell.val)
          (RegularCriticalBranch.radiusIndex n m) y ∧
        C.radius (clockBasePoint C.positiveCenterPiece y) ≤
          F.constant * preparedScaleValue C.positiveCenterPiece (F.prepared cell.val)
            (RegularCriticalBranch.radiusIndex n m) y := by
    have hq : clockBasePoint C.positiveCenterPiece y ∈
        F.partition.cell cell.val := hy.2
    have hrep : PreparedFamily.pureRepresentative (F.prepared cell.val)
        (RegularCriticalBranch.radiusIndex n m)
        (clockBasePoint C.positiveCenterPiece y) =
          preparedScaleValue C.positiveCenterPiece (F.prepared cell.val)
            (RegularCriticalBranch.radiusIndex n m) y := by
      rw [PreparedFamily.pureRepresentative_eq_clockScale (F.prepared cell.val)
        (RegularCriticalBranch.radiusIndex n m) hq]
      simp only [clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last, preparedScaleValue]
    have hradius : C.radius (clockBasePoint C.positiveCenterPiece y) ≤ F.constant *
        preparedScaleValue C.positiveCenterPiece (F.prepared cell.val)
          (RegularCriticalBranch.radiusIndex n m) y := by
      rw [← hrep]
      exact (F.radius_bounds cell.val (clockBasePoint C.positiveCenterPiece y) hq).2
    have hprod : 0 ≤ F.constant *
        preparedScaleValue C.positiveCenterPiece (F.prepared cell.val)
          (RegularCriticalBranch.radiusIndex n m) y :=
      (C.radius_nonneg (clockBasePoint C.positiveCenterPiece y)).trans hradius
    exact ⟨by
        exact (mul_nonneg_iff_of_pos_left hconst).mp hprod,
      hradius⟩
  have hclock : x ∈ preparedClockRegion C.positiveCenterPiece
      (F.partition.cell cell.val) := hx.2.1
  have hbounds := smallScaleOuterPiece_radius_tube C.positiveCenterPiece
    (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
    (RegularCriticalBranch.radiusIndex n m)
    (fun y => C.radius (clockBasePoint C.positiveCenterPiece y))
    (H := H) (K := F.constant) (α := α) (δ := δScale) (η := η) (δCut := δCut)
    hα hfac hη
    (fun y hy => (hscale y hy).1)
    (fun y hy => (hscale y hy).2)
    hx
  change x ∈ preparedClockRegion C.positiveCenterPiece
      (F.partition.cell cell.val) ∧
    (C.positiveCenterPiece.coordinate x).2 < δCut ∧
      C.radius (clockBasePoint C.positiveCenterPiece x) <
        (α / 2) * (C.positiveCenterPiece.coordinate x).2
  exact ⟨hclock, hbounds.1, hbounds.2⟩

#print axioms smallScaleOuter_mem_positive_cutoff_reg

end Hilbert16.ScalarSubdivision
