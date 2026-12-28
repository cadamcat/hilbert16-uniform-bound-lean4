import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedStateScaling
import Hilbert16.ScalarSubdivision.ShiftedPureStateScaling
/-! # Physical continuity supplied by exact prepared representations -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic PreparedFamily)

variable {d a N : ℕ} {A : PolynomialFieldFamily d a}
  {C : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}

theorem preparedClockScale_continuous (P : ScalarIdentityPiece A)
    (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C f) (i : Fin N) (p : Space a) :
    ContinuousOn (fun z : Plane => PreparedFamily.clockScale Q i p
      (P.coordinate (Fin.append p (planeCoordinates z))).1)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ preparedClockRegion P C} := by
  intro z hz
  have hclock := (P.coordinate_analytic p z hz.1).continuousAt.fst
  have hpos := (preparedClockDomain P hC hopen Q).positive_clock _ hz
  simp only [Fin.append_left] at hpos
  exact ((shiftedPureScale_analytic (Q.coefficient i) Q.center Q.side (Q.exponent i) p hpos).continuousAt.comp
    (f := fun w : Plane =>
      (P.coordinate (Fin.append p (planeCoordinates w))).1) hclock).continuousWithinAt

/-- The prepared formula gives continuity on physical fibers even when
the cell is not open in its ordinary parameters.
Source: 09-subdivision.tex:433–470. -/
theorem preparedClockDatum_continuous (P : ScalarIdentityPiece A)
    (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C f) (i : Fin N) (p : Space a) :
    ContinuousOn (fun z : Plane => f i (clockBasePoint P (Fin.append p (planeCoordinates z))))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ preparedClockRegion P C} := by
  let T := preparedClockPiece P hC hopen Q
  let arguments : Plane → Space Q.argumentCount := fun z j =>
    Q.argumentCoefficient j p *
      Real.rpow (T.coordinate (Fin.append p (planeCoordinates z))).1 (Q.argumentExponent j : ℝ)
  let g : Plane → ℝ := fun z => Q.coefficient i p *
    Real.rpow (T.coordinate (Fin.append p (planeCoordinates z))).1 (Q.exponent i : ℝ) *
      Q.unit i (arguments z)
  have hg : ContinuousOn g
      {z : Plane | Fin.append p (planeCoordinates z) ∈ preparedClockRegion P C} := by
    intro z hz
    have ht := (T.coordinate_analytic p z hz).continuousAt.fst
    have hpos := T.positive_clock _ hz
    have hargs : ContinuousAt arguments z := by
      apply continuousAt_pi.mpr
      intro j
      exact continuousAt_const.mul (ht.rpow_const (Or.inl (ne_of_gt hpos)))
    have hargmem : arguments z ∈ Hilbert16.Preparation.argumentCube Q.argumentCount := by
      simpa only [T, arguments, Fin.append_left] using
        preparedClockPiece_bounded_arguments P hC hopen Q _ hz
    obtain ⟨W, _, hcube, hu⟩ := Q.unitNeighborhood
    exact ((continuousAt_const.mul (ht.rpow_const (Or.inl (ne_of_gt hpos)))).mul
      (((hu i).1 _ (hcube hargmem)).continuousAt.comp hargs)).continuousWithinAt
  apply hg.congr
  intro z hz
  simpa only [g, arguments, T, Fin.append_left] using
    preparedClockPiece_representation P hC hopen Q i (Fin.append p (planeCoordinates z)) hz

#print axioms preparedClockScale_continuous
#print axioms preparedClockDatum_continuous

end Hilbert16.ScalarSubdivision
