import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PhysicalScalarJets
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockContinuity
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
import Hilbert16.ScalarSubdivision.ScalarJetBounds
/-! # Preparation of the actual definable scale of a uniform box -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def boxScalePreparationData (P : ScalarIdentityPiece A) (B : UniformBoxForm P) :
    Fin 1 → Space (a + 1) → ℝ :=
  fun _ v => scalarBoxScale P B (Fin.init v) (v (Fin.last a))

def physicalBoxScale (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    (x : Space (a + 2)) : ℝ :=
  scalarBoxScale P B (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1

theorem physicalBoxScale_definable (P : ScalarIdentityPiece A) (B : UniformBoxForm P) :
    GloballySubanalyticOn P.region (physicalBoxScale P B) := by
  have h := globallySubanalyticOn_comp_tuple P.region_definable (clockInput P)
    (clockInput_definable P) (scalarBoxScale_definable P B)
  have hm : GloballySubanalyticOn P.region (fun x =>
      scalarBoxScale P B (Fin.init (clockBasePoint P x)) ((clockBasePoint P x) (Fin.last a))) := by
    refine globallySubanalyticOn_mono h P.region_definable (fun x hx => ⟨hx, ?_⟩)
    change clockBasePoint P x ∈ scalarClockDomain P
    rw [clockBasePoint_eq]
    exact scalarClockDomain_actual P hx
  change GloballySubanalyticOn P.region
    (fun x => scalarBoxScale P B (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1)
  simpa only [clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last] using hm

theorem physicalBoxScale_positive (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {x : Space (a + 2)} (hx : x ∈ P.region) : 0 < physicalBoxScale P B x :=
  scalarBoxScale_positive P B hx

theorem physicalBoxScale_le_jetSum (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    physicalBoxScale P B x ≤ ∑ j ∈ Finset.range (B.order + 1), |physicalScalarJet P j x| := by
  exact (scalarBoxScale_comparison P B hx).1.trans (scalarJetSum_bounds P B hx).1

/-- Preparing only the actual replacement scale makes it continuous on
every retained open physical clock cell. State jets already have generic
physical continuity. Source: 09-subdivision.tex:355–363,384–401. -/
theorem preparedBoxScale_continuousOn (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C (boxScalePreparationData P B)) (p : Space a) :
    ContinuousOn (fun z : Plane => physicalBoxScale P B (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ preparedClockRegion P C} := by
  simpa only [boxScalePreparationData, physicalBoxScale, clockBasePoint_eq,
    Fin.init_snoc, Fin.snoc_last] using preparedClockDatum_continuous P hC hopen Q 0 p

#print axioms physicalBoxScale_definable
#print axioms physicalBoxScale_positive
#print axioms physicalBoxScale_le_jetSum
#print axioms preparedBoxScale_continuousOn

end Hilbert16.ScalarSubdivision
