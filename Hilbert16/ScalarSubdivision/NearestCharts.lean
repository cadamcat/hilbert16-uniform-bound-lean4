import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.RegularStateCuts
/-! # Physical nearest-center charts with actual frontier coverage -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

structure ClockBandCenters (a q : ℕ) where
  base : Set (Space (a + 1))
  base_definable : GloballySubanalytic base
  fiber_open : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ base}
  center : Fin q → Space (a + 1) → ℝ
  center_definable : ∀ k, GloballySubanalyticOn base (center k)
  center_analytic : ∀ k, AnalyticOn ℝ (center k) base

def ClockBandCenters.single {a q : ℕ} (C : ClockBandCenters a q) (k : Fin q) :
    ClockBandCenter a where
  base := C.base
  base_definable := C.base_definable
  fiber_open := C.fiber_open
  center := C.center k
  center_definable := C.center_definable k
  center_analytic := C.center_analytic k

variable {d a q : ℕ} {A : PolynomialFieldFamily d a}

def centerBaseRegion (P : ScalarIdentityPiece A) (C : ClockBandCenters a q) :
    Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧ clockBasePoint P x ∈ C.base}

def centerDisplacement (P : ScalarIdentityPiece A) (C : ClockBandCenters a q)
    (k : Fin q) (x : Space (a + 2)) : ℝ :=
  (P.coordinate x).2 - C.center k (clockBasePoint P x)

theorem centerBaseRegion_definable (P : ScalarIdentityPiece A) (C : ClockBandCenters a q) :
    GloballySubanalytic (centerBaseRegion P C) :=
  globallySubanalytic_definable_preimage P.region_definable (clockInput P)
    (clockInput_definable P) C.base_definable

theorem centerDisplacement_definable (P : ScalarIdentityPiece A)
    (C : ClockBandCenters a q) (k : Fin q) :
    GloballySubanalyticOn (centerBaseRegion P C) (centerDisplacement P C k) := by
  have hc : GloballySubanalyticOn (centerBaseRegion P C)
      (fun x => C.center k (clockBasePoint P x)) :=
    globallySubanalyticOn_comp_tuple P.region_definable (clockInput P)
      (clockInput_definable P) (C.center_definable k)
  have hs : GloballySubanalyticOn (centerBaseRegion P C) (fun x => (P.coordinate x).2) := by
    simpa using globallySubanalyticOn_mono (P.coordinate_definable 1)
      (centerBaseRegion_definable P C) (fun _ hx => hx.1)
  change GloballySubanalyticOn (centerBaseRegion P C)
    (fun x => (P.coordinate x).2 - C.center k (clockBasePoint P x))
  simpa only [one_mul] using globallySubanalyticOn_signed_sub hs hc 1

theorem centerBaseRegion_fiber_open (P : ScalarIdentityPiece A)
    (C : ClockBandCenters a q) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ centerBaseRegion P C} := by
  have hc : ContinuousOn (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).1)
      {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
    intro z hz
    exact (P.coordinate_analytic p z hz).continuousAt.fst.continuousWithinAt
  convert hc.isOpen_inter_preimage (P.region_fiber_open p) (C.fiber_open p) using 1
  ext z
  simp only [centerBaseRegion, mem_setOf_eq, mem_inter_iff, mem_preimage,
    clockBasePoint_append]

theorem centerDisplacement_fiber_continuous (P : ScalarIdentityPiece A)
    (C : ClockBandCenters a q) (p : Space a) (k : Fin q) :
    ContinuousOn (fun z : Plane => centerDisplacement P C k (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ centerBaseRegion P C} := by
  intro z hz
  have hc := (P.coordinate_analytic p z hz.1).continuousAt
  have hbase : Fin.snoc p (P.coordinate (Fin.append p (planeCoordinates z))).1 ∈ C.base := by
    simpa only [clockBasePoint_append] using hz.2
  have hcenter := (C.single k).value_analytic p _ hbase
  have hcomp : ContinuousAt (fun w : Plane =>
      (C.single k).value p (P.coordinate (Fin.append p (planeCoordinates w))).1) z :=
    ContinuousAt.comp (f := fun w : Plane => (P.coordinate (Fin.append p (planeCoordinates w))).1)
      hcenter.continuousAt hc.fst
  have hdiff : ContinuousAt (fun w : Plane => (P.coordinate (Fin.append p (planeCoordinates w))).2 -
      (C.single k).value p (P.coordinate (Fin.append p (planeCoordinates w))).1) z := hc.snd.sub hcomp
  simpa only [centerDisplacement, clockBasePoint_append, ClockBandCenter.value,
    ClockBandCenters.single] using hdiff.continuousWithinAt

def nearestCenterRegion (P : ScalarIdentityPiece A) (C : ClockBandCenters a q)
    (i : Fin q × Bool) : Set (Space (a + 2)) :=
  physicalFiberInterior (rawNearestRegion (centerBaseRegion P C) (centerDisplacement P C) i)

theorem nearestCenterRegion_definable (P : ScalarIdentityPiece A)
    (C : ClockBandCenters a q) (i : Fin q × Bool) :
    GloballySubanalytic (nearestCenterRegion P C i) :=
  globallySubanalytic_physicalFiberInterior (rawNearestRegion_definable
    (centerBaseRegion_definable P C) (centerDisplacement P C) (centerDisplacement_definable P C) i)

theorem nearestCenterRegion_positive (P : ScalarIdentityPiece A) (C : ClockBandCenters a q)
    (i : Fin q × Bool) (p : Space a) (z : Plane)
    (hz : Fin.append p (planeCoordinates z) ∈ nearestCenterRegion P C i) :
    0 < stateSign i.2 * centerDisplacement P C i.1 (Fin.append p (planeCoordinates z)) := by
  have hint := (mem_physicalFiberInterior_iff _ p z).mp hz
  have hraw := physicalFiberInterior_subset _ hz
  have hbase : Fin.snoc p (P.coordinate (Fin.append p (planeCoordinates z))).1 ∈ C.base := by
    simpa only [clockBasePoint_append] using hraw.1.2
  have hc := (C.single i.1).value_analytic p _ hbase
  have hd := signedState_fderiv_ne_zero
    (P.coordinate_analytic p z hraw.1.1).differentiableAt.hasFDerivAt
    (P.chart_regular p z hraw.1.1).surjective hc.differentiableAt (stateSign_sign i.2)
  apply rawNearestRegion_interior_positive
    (fun k w => centerDisplacement P C k (Fin.append p (planeCoordinates w))) i hint
  simpa only [centerDisplacement, clockBasePoint_append, ClockBandCenter.value,
    ClockBandCenters.single] using hd

def nearestCenterDomain (P : ScalarIdentityPiece A) (C : ClockBandCenters a q)
    (i : Fin q × Bool) : MovingCenterDomain P (C.single i.1).value (stateSign i.2) where
  region := nearestCenterRegion P C i
  subset x hx := (physicalFiberInterior_subset _ hx).1.1
  fiber_open := physicalFiberInterior_fiber_open _
  definable := nearestCenterRegion_definable P C i
  center_analytic p z hz := by
    have hbase := (physicalFiberInterior_subset _ hz).1.2
    rw [clockBasePoint_append] at hbase
    exact (C.single i.1).value_analytic p _ hbase
  center_definable := by
    have hc := globallySubanalyticOn_comp_tuple P.region_definable (clockInput P)
      (clockInput_definable P) (C.center_definable i.1)
    have h := globallySubanalyticOn_mono hc (nearestCenterRegion_definable P C i)
      (fun _ hx => (physicalFiberInterior_subset _ hx).1)
    change GloballySubanalyticOn (nearestCenterRegion P C i)
      (fun x => C.center i.1 (clockBasePoint P x)) at h
    simpa only [ClockBandCenters.single, ClockBandCenter.value, clockBasePoint_eq] using h
  positive_state x hx := by
    let p : Space a := fun j => x (Fin.castAdd 2 j)
    let z : Plane := (x (Fin.natAdd a 0), x (Fin.natAdd a 1))
    have hz : Fin.append p (planeCoordinates z) = x := physicalTuple_reconstruction x
    have hpos := nearestCenterRegion_positive P C i p z (by rwa [hz])
    simpa only [hz, centerDisplacement, ClockBandCenters.single, ClockBandCenter.value,
      clockBasePoint_eq] using hpos

/-- Interior nearest pieces retain repeated centers and have actual
frontiers for every omitted state tie. Source: 09-subdivision.tex:158–174. -/
def nearestCenterPiece (P : ScalarIdentityPiece A) (C : ClockBandCenters a q)
    (i : Fin q × Bool) : ScalarIdentityPiece A :=
  movingCenterPiece P (C.single i.1).value (stateSign_sign i.2) (nearestCenterDomain P C i)

theorem nearestCenterPiece_covers (P : ScalarIdentityPiece A) (C : ClockBandCenters a q)
    (hq : 0 < q) (p : Space a) (z : Plane)
    (hz : Fin.append p (planeCoordinates z) ∈ centerBaseRegion P C) :
    ∃ i, Fin.append p (planeCoordinates z) ∈ (nearestCenterPiece P C i).region ∨
      z ∈ frontier {w : Plane | Fin.append p (planeCoordinates w) ∈ (nearestCenterPiece P C i).region} := by
  obtain ⟨i, hi⟩ := rawNearestRegion_frontier_cover hq (centerBaseRegion_fiber_open P C p)
    (fun k w => centerDisplacement P C k (Fin.append p (planeCoordinates w)))
    (centerDisplacement_fiber_continuous P C p) z hz
  have heq : {w : Plane | Fin.append p (planeCoordinates w) ∈ (nearestCenterPiece P C i).region} =
      interior (rawNearestRegion {w : Plane | Fin.append p (planeCoordinates w) ∈ centerBaseRegion P C}
        (fun k w => centerDisplacement P C k (Fin.append p (planeCoordinates w))) i) := by
    ext w
    exact mem_physicalFiberInterior_iff _ p w
  refine ⟨i, ?_⟩
  rcases hi with hi | hi
  · left
    exact (Set.ext_iff.mp heq z).mpr hi
  · right
    rwa [heq]

theorem nearestCenterPiece_nearest (P : ScalarIdentityPiece A) (C : ClockBandCenters a q)
    (i : Fin q × Bool) (x : Space (a + 2)) (hx : x ∈ (nearestCenterPiece P C i).region)
    (k : Fin q) : |centerDisplacement P C i.1 x| ≤ |centerDisplacement P C k x| :=
  sq_le_sq.mp ((physicalFiberInterior_subset _ hx).2.1 k)

def poleClockBandCenters {a : ℕ} {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f) (j : Fin F.count)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ F.base j}) :
    ClockBandCenters a (F.degree j) where
  base := F.base j
  base_definable := F.baseDefinable j
  fiber_open := hopen
  center := fun k v => (F.pole j k v).re
  center_definable := F.pole_real_definable j
  center_analytic k v hv := (Complex.reCLM.analyticAt _).comp_analyticWithinAt (F.pole_analytic j k v hv)

#print axioms nearestCenterPiece
#print axioms nearestCenterPiece_covers
#print axioms nearestCenterPiece_nearest

end Hilbert16.ScalarSubdivision
