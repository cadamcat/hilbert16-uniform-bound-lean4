import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Init.PoleInitialForms
import Hilbert16.RegularSubdivision.WSplit.WeightedBandBase
import Hilbert16.RegularSubdivision.WSplit.WeightedBandData
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.ReclockedRationalData
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ResonantWeighting
import Hilbert16.ScalarSubdivision.ScaledPoleGeometry
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Base points, positive state and pole separation of a weighted band cell

Proof sketch. Write `Q = nearestCenterPiece P (regularPoleBandCenters F j) i`,
`W = bandCellPiece P E c` (a `preparedClockPiece` of `Q`), `WA = weightedScalarPiece W α`.
1. `WA.region = W.region = preparedClockRegion Q cell` (both rfl), so `x ∈ Q.region` and
   `clockBasePoint Q x ∈ cell`. `clockBasePoint WA x = clockBasePoint W x`
   (`clockBasePoint_eq`, `weightedScalarPiece_coordinate`), and
   `previousClockBase Q'.center Q'.side (clockBasePoint W x) = clockBasePoint Q x`
   (`preparedClockPiece_original_base`, ScaledPoleGeometry.lean:52; unfold
   `PreparedFamily.originalClockPoint`, `previousClockBase`, `clockBasePoint_eq`). The last
   coordinate is `(W.coordinate x).1 > 0` (`W.positive_clock`). This gives the base point.
2. `(WA.coordinate x).2 = (Q.coordinate x).2 / s` with `s = Real.rpow (W.coordinate x).1 α > 0`
   (`weightedScalarPiece_coordinate`, `preparedClockPiece_state_eq`), and
   `weightScale α (clockBasePoint WA x) = s`. Positivity: `movingCenterPiece_positive_state`
   (`nearestCenterPiece` is a `movingCenterPiece`).
3. Separation: `nearestCenterPiece_displaced_pole_distance_init P F j i x hxQ k`
   (Init/PoleInitialForms.lean) divided by `s`: `‖u/s - d/s‖ = ‖u - d‖ / s`.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set
open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The weighted cell of a prepared pole band lies over the prepared cell base,
has positive weighted state, and keeps the nearest-center separation from the
scaled poles. Source: 09-subdivision.tex:158–174,600–624. -/
theorem weightedBand_geometry (P : ScalarIdentityPiece A) (E : PreparedPoleBand f F j i earlier)
    (c : OpenStratifiedClockCell E.preparation) (α : ℚ) (x : Space (a + 2))
    (hx : x ∈ (weightedScalarPiece (bandCellPiece P E c) α).region) :
    clockBasePoint (weightedScalarPiece (bandCellPiece P E c) α) x ∈ preparedCellBase E c ∧
      0 < ((weightedScalarPiece (bandCellPiece P E c) α).coordinate x).2 ∧
      ∀ k, ((weightedScalarPiece (bandCellPiece P E c) α).coordinate x).2 ≤
        ‖(((weightedScalarPiece (bandCellPiece P E c) α).coordinate x).2 : ℂ) -
          weightedPole E c α k (clockBasePoint (weightedScalarPiece (bandCellPiece P E c) α) x)‖ := by
  let Q := nearestCenterPiece P (regularPoleBandCenters F j) i
  let W := bandCellPiece P E c
  let WA := weightedScalarPiece W α
  have hxW : x ∈ W.region := hx
  have hxQ : x ∈ Q.region := hx.1
  have hxCell : clockBasePoint Q x ∈ E.preparation.cell c.val := hx.2
  have hcoord := weightedScalarPiece_coordinate W α x
  have hcoord1 : (WA.coordinate x).1 = (W.coordinate x).1 := rfl
  have hbase : clockBasePoint WA x = clockBasePoint W x := by
    rw [clockBasePoint_eq, clockBasePoint_eq, hcoord1]
  have hold : previousClockBase (E.preparation.prepared c.val).center
      (E.preparation.prepared c.val).side (clockBasePoint W x) = clockBasePoint Q x :=
    previousClockBase_actual _ (E.preparation.prepared c.val).sideSign _ x
  have hbaseQ : previousClockBase (E.preparation.prepared c.val).center
      (E.preparation.prepared c.val).side (clockBasePoint WA x) = clockBasePoint Q x := by
    rw [hbase, hold]
  have hτpos : 0 < (W.coordinate x).1 := W.positive_clock x hxW
  have hlast : (clockBasePoint WA x) (Fin.last a) = (W.coordinate x).1 := by
    rw [clockBasePoint_eq, Fin.snoc_last, hcoord1]
  have hbase_mem : clockBasePoint WA x ∈ preparedCellBase E c := by
    refine ⟨?_, ?_⟩
    · change previousClockBase _ _ (clockBasePoint WA x) ∈ E.preparation.cell c.val
      rw [hbaseQ]
      exact hxCell
    · change 0 < (clockBasePoint WA x) (Fin.last a)
      rw [hlast]
      exact hτpos
  let s := Real.rpow (W.coordinate x).1 (α : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hτpos _
  have hcoord2 : (WA.coordinate x).2 = (Q.coordinate x).2 / s := by
    change ((weightedScalarPiece W α).coordinate x).2 = _
    rw [hcoord]
    rfl
  have hposQ : 0 < (Q.coordinate x).2 :=
    movingCenterPiece_positive_state P ((regularPoleBandCenters F j).single i.1).value
      (stateSign_sign i.2) (nearestCenterDomain P (regularPoleBandCenters F j) i) x hxQ
  have hpos : 0 < (WA.coordinate x).2 := by
    rw [hcoord2]
    exact div_pos hposQ hs
  refine ⟨hbase_mem, hpos, fun k => ?_⟩
  have hscale : weightScale α (clockBasePoint WA x) = s := by
    dsimp only [weightScale]
    rw [hlast]
  have hpole : weightedPole E c α k (clockBasePoint WA x) =
      poleBandDisplacement F j i k (clockBasePoint Q x) / (s : ℂ) := by
    simp only [weightedPole, hbaseQ, hscale]
  have hsep := nearestCenterPiece_displaced_pole_distance_init P F j i x hxQ k
  have hdist := scaled_pole_distance hs (poleBandDisplacement F j i k (clockBasePoint Q x)) hsep
  rw [hcoord2, hpole]
  exact hdist

end Hilbert16.ResonantRedo
