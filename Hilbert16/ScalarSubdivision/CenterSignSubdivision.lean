import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Actual signed center subdivisions including the center graph frontiers -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def singletonClockBandCenters {a : ℕ} (C : ClockBandCenter a) : ClockBandCenters a 1 where
  base := C.base
  base_definable := C.base_definable
  fiber_open := C.fiber_open
  center _ := C.center
  center_definable _ := C.center_definable
  center_analytic _ := C.center_analytic

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def centerClockPiece (P : ScalarIdentityPiece A) (C : ClockBandCenter a) : ScalarIdentityPiece A :=
  restrictScalarPiece P (centerBaseRegion P (singletonClockBandCenters C)) (fun _ hx => hx.1)
    (centerBaseRegion_fiber_open P (singletonClockBandCenters C))
    (centerBaseRegion_definable P (singletonClockBandCenters C))

/-- The two actual signed center charts form a dense physical
subdivision. The omitted center graph is therefore covered by their
actual frontiers. Source: 09-subdivision.tex:158–174,472–474. -/
def centerSignSubdivision (P : ScalarIdentityPiece A) (C : ClockBandCenter a) :
    ScalarPieceSubdivision (centerClockPiece P C) where
  count := 2
  piece := ![clockBandPiece P C (Or.inr rfl), clockBandPiece P C (Or.inl rfl)]
  subset j x hx := by
    fin_cases j
    · exact ⟨hx.1, hx.2.1⟩
    · exact ⟨hx.1, hx.2.1⟩
  dense p z hz := by
    let S := singletonClockBandCenters C
    obtain ⟨i, hi⟩ := nearestCenterPiece_covers P S (by decide) p z hz
    have hsub : {w : Plane | Fin.append p (planeCoordinates w) ∈ (nearestCenterPiece P S i).region} ⊆
        {w : Plane | Fin.append p (planeCoordinates w) ∈ (clockBandPiece P C (stateSign_sign i.2)).region} := by
      intro w hw
      have hb := (physicalFiberInterior_subset _ hw).1
      exact ⟨hb.1, hb.2, nearestCenterRegion_positive P S i p w hw⟩
    have hnearest : z ∈ closure
        {w : Plane | Fin.append p (planeCoordinates w) ∈ (nearestCenterPiece P S i).region} := by
      rcases hi with hpoint | hfrontier
      · exact subset_closure hpoint
      · exact frontier_subset_closure hfrontier
    have hclock := closure_mono hsub hnearest
    cases hbool : i.2
    · refine mem_iUnion.mpr ⟨0, ?_⟩
      change z ∈ closure {w : Plane | Fin.append p (planeCoordinates w) ∈
        (clockBandPiece P C (Or.inr rfl)).region}
      simpa only [hbool, stateSign, Bool.false_eq_true, ↓reduceIte] using hclock
    · refine mem_iUnion.mpr ⟨1, ?_⟩
      change z ∈ closure {w : Plane | Fin.append p (planeCoordinates w) ∈
        (clockBandPiece P C (Or.inl rfl)).region}
      simpa only [hbool, stateSign, ↓reduceIte] using hclock

/-- Every represented point on the center graph lies on an actual
frontier of one of the two signed pieces.
Source: 09-subdivision.tex:472–474. -/
theorem center_graph_frontier (P : ScalarIdentityPiece A) (C : ClockBandCenter a)
    (p : Space a) (z : Plane)
    (hz : Fin.append p (planeCoordinates z) ∈ (centerClockPiece P C).region)
    (hcenter : (P.coordinate (Fin.append p (planeCoordinates z))).2 =
      C.center (clockBasePoint P (Fin.append p (planeCoordinates z)))) :
    ∃ j, z ∈ frontier {w : Plane | Fin.append p (planeCoordinates w) ∈
      ((centerSignSubdivision P C).piece j).region} := by
  obtain ⟨j, hj⟩ := (centerSignSubdivision P C).covers p z hz
  refine ⟨j, ?_⟩
  rcases hj with hpoint | hfrontier
  · fin_cases j <;> have hp := hpoint.2.2 <;>
      rw [hcenter, sub_self, mul_zero] at hp <;> exact (lt_irrefl 0 hp).elim
  · exact hfrontier

#print axioms centerClockPiece
#print axioms centerSignSubdivision
#print axioms center_graph_frontier

end Hilbert16.ScalarSubdivision
