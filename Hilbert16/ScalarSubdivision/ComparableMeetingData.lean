import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientStrata
import Hilbert16.ScalarSubdivision.ComparablePoleFreeBins
import Hilbert16.ScalarSubdivision.ComparableStateCharts
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedPoleRadii
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.PreparedRadiusCuts
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ScaledPoleGeometry
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Actual base and scale witnesses on comparable meeting sets -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand.comparableScaledPiece_original_base
    (E : PreparedPoleBand f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) (x : Space (a + 2)) :
    let v := clockBasePoint (E.comparableScaledPiece P c hH hpos r) x
    PreparedFamily.originalClockPoint (E.preparation.prepared c.val)
      (Fin.init v) (v (Fin.last a)) = clockBasePoint P x := by
  dsimp only
  rw [clockBasePoint_eq, E.comparableScaledPiece_coordinate]
  simp only [Fin.init_snoc, Fin.snoc_last]
  exact preparedClockPiece_original_base P (E.preparation.definableCell c.val)
    c.property (E.preparation.prepared c.val) x

/-- A projected meeting point supplies the original preparation base,
both positive clock values and the nonzero pure scale coefficient.
Source: 09-subdivision.tex:278–289. -/
theorem PreparedPoleBand.comparableMeetingBase_data
    (E : PreparedPoleBand f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (center δ : ℝ) (v : Space (a + 1))
    (hv : v ∈ stateBinMeetingBase (E.comparableScaledPiece P c hH hpos r) center δ) :
    let oldv := PreparedFamily.originalClockPoint (E.preparation.prepared c.val)
      (Fin.init v) (v (Fin.last a))
    0 < v (Fin.last a) ∧ oldv ∈ E.preparation.cell c.val ∧ oldv ∈ F.base j.val ∧
      0 < oldv (Fin.last a) ∧ 0 < E.radiusScale c.val r (Fin.init v) (v (Fin.last a)) ∧
      (E.preparation.prepared c.val).coefficient (poleBandRadiusSlot f F j m r) (Fin.init v) ≠ 0 := by
  obtain ⟨x, hx, rfl⟩ := hv
  have hcomp := hx.1
  have hprep : x ∈ preparedClockRegion P (E.preparation.cell c.val) := hcomp.1
  dsimp only
  rw [E.comparableScaledPiece_original_base P c hH hpos r x]
  have hb := E.strata.subset _ (E.preparation.subset c.val hprep.2)
  refine ⟨?_, hprep.2, hb, ?_, ?_, ?_⟩
  · rw [clockBasePoint_eq, Fin.snoc_last]
    exact (E.comparableScaledPiece P c hH hpos r).positive_clock x hcomp
  · rw [clockBasePoint_eq, Fin.snoc_last]
    exact P.positive_clock x hprep.1
  · rw [clockBasePoint_eq, E.comparableScaledPiece_coordinate]
    simp only [Fin.init_snoc, Fin.snoc_last]
    exact (E.comparable_scale_ratio P c hH hpos r x hcomp).1
  · rw [clockBasePoint_eq, Fin.init_snoc]
    exact E.comparable_scale_coefficient_nonzero P c hH hpos r x hcomp

#print axioms PreparedPoleBand.comparableScaledPiece_original_base
#print axioms PreparedPoleBand.comparableMeetingBase_data

end Hilbert16.ScalarSubdivision
