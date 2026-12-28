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
/-! # A large prepared scale forces a large branch radius -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily)

variable {d a n m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {earlier : Fin m → Space (a + 1) → ℝ}

/-- On a positive-center cell, a prepared scale above `δ` forces the branch
radius above `F.constant⁻¹ * δ`.
Source: 09-subdivision.tex:467–493,540–571. -/
theorem largeScale_radius_gt
    (C : RegularCriticalBranch P B n θ)
    (F : FullCriticalPreparation C earlier)
    (cell : OpenClockCell F.partition)
    {δ : ℝ} {x : Space (a + 2)}
    (hx : x ∈ preparedClockRegion C.positiveCenterPiece (F.partition.cell cell.val))
    (hscale : δ < preparedScaleValue C.positiveCenterPiece (F.prepared cell.val)
      (RegularCriticalBranch.radiusIndex n m) x) :
    F.constant⁻¹ * δ < C.radius (clockBasePoint C.positiveCenterPiece x) := by
  let q := clockBasePoint C.positiveCenterPiece x
  have hq : q ∈ F.partition.cell cell.val := hx.2
  have hs : PreparedFamily.pureRepresentative (F.prepared cell.val)
      (RegularCriticalBranch.radiusIndex n m) q =
      preparedScaleValue C.positiveCenterPiece (F.prepared cell.val)
        (RegularCriticalBranch.radiusIndex n m) x := by
    rw [PreparedFamily.pureRepresentative_eq_clockScale (F.prepared cell.val) _ hq]
    simp only [q, preparedScaleValue, clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last]
  have hcompare := (F.radius_bounds cell.val q hq).1
  rw [hs] at hcompare
  have hconstant : 0 < F.constant := lt_of_lt_of_le zero_lt_one F.constant_ge_one
  have hinv : 0 < F.constant⁻¹ := inv_pos.mpr hconstant
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hscale hinv) hcompare

/-- A prepared scale above `F.constant * δ` is a branch radius above `δ`.
That is the radius hypothesis of a large-radius terminal at cutoff `δ`.
Source: 09-subdivision.tex:467–493,540–571. -/
theorem scale_above_constant_radius_gt
    (C : RegularCriticalBranch P B n θ)
    (F : FullCriticalPreparation C earlier)
    (cell : OpenClockCell F.partition)
    {δ : ℝ} {x : Space (a + 2)}
    (hx : x ∈ preparedClockRegion C.positiveCenterPiece (F.partition.cell cell.val))
    (hscale : F.constant * δ < preparedScaleValue C.positiveCenterPiece
      (F.prepared cell.val) (RegularCriticalBranch.radiusIndex n m) x) :
    δ < C.radius (clockBasePoint C.positiveCenterPiece x) := by
  have hconstant : 0 < F.constant := lt_of_lt_of_le zero_lt_one F.constant_ge_one
  have hrew : F.constant⁻¹ * (F.constant * δ) = δ := by
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hconstant), one_mul]
  have hgt := largeScale_radius_gt C F cell hx hscale
  rwa [hrew] at hgt

#print axioms largeScale_radius_gt
#print axioms scale_above_constant_radius_gt

end Hilbert16.ScalarSubdivision
