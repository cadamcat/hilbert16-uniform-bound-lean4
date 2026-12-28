import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticGraphs
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDensity
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.RegularClockBands
/-! # Open clock bands of complete finite critical candidate families -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic)

abbrev OpenGraphClockBand {a : ℕ} {X : Set (Space (a + 1 + 1))}
    (G : FiniteAnalyticGraphs X) :=
  {j : Fin G.count // ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ G.base j}}

instance {a : ℕ} {X : Set (Space (a + 1 + 1))} (G : FiniteAnalyticGraphs X) :
    Finite (OpenGraphClockBand G) := inferInstanceAs (Finite {j : Fin G.count // _})

def graphClockBandCenter {a : ℕ} {X : Set (Space (a + 1 + 1))}
    (G : FiniteAnalyticGraphs X) (j : OpenGraphClockBand G) : ClockBandCenter a where
  base := G.base j.val
  base_definable := globallySubanalyticOn_domain (G.definable j.val)
  fiber_open := j.property
  center := G.function j.val
  center_definable := G.definable j.val
  center_analytic := G.analytic j.val

def ClockBandCenter.restrict {a : ℕ} (C : ClockBandCenter a)
    (U : Set (Space (a + 1))) (hU : GloballySubanalytic U) (hsub : U ⊆ C.base)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ U}) : ClockBandCenter a where
  base := U
  base_definable := hU
  fiber_open := hopen
  center := C.center
  center_definable := globallySubanalyticOn_mono C.center_definable hU hsub
  center_analytic := C.center_analytic.mono hsub

/-- Omitting the finite clock-graph obstructions leaves dense physical
coverage by actual open clock branches. Any pointwise candidate condition
is retained, including its derivative margin and root displacement.
Source: 09-subdivision.tex:403–465,543–555. -/
theorem finiteAnalyticGraphBands_dense {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {X : Set (Space (a + 1 + 1))}
    (G : FiniteAnalyticGraphs X) (H : Fin G.count → Space (a + 2) → Prop)
    (hcover : ∀ x ∈ P.region, ∃ j, clockBasePoint P x ∈ G.base j ∧ H j x)
    (p : Space a) :
    {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} ⊆
      closure {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region ∧
        ∃ j : OpenGraphClockBand G,
          clockBasePoint P (Fin.append p (planeCoordinates z)) ∈ G.base j.val ∧
            H j.val (Fin.append p (planeCoordinates z))} := by
  have hd := scalarPiece_avoid_clock_levels_dense P
    (fun j => cellClockObstruction (G.baseCell j)) p
  apply hd.trans
  apply closure_mono
  rintro z ⟨hz, havoid⟩
  obtain ⟨j, hj, hH⟩ := hcover (Fin.append p (planeCoordinates z)) hz
  have hj' : Fin.snoc p (P.coordinate (Fin.append p (planeCoordinates z))).1 ∈ G.base j := by
    simpa only [clockBasePoint_append] using hj
  exact ⟨hz, ⟨j, cellClockObstruction_open (G.baseCell j) p _ hj' (havoid j)⟩, hj, hH⟩

#print axioms graphClockBandCenter
#print axioms ClockBandCenter.restrict
#print axioms finiteAnalyticGraphBands_dense

end Hilbert16.ScalarSubdivision
