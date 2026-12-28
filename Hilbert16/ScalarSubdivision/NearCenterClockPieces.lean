import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CenterSignSubdivision
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Open physical neighborhoods of full analytic center branches -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def nearCenterClockRegion (P : ScalarIdentityPiece A) (C : ClockBandCenter a) (η : ℝ) :
    Set (Space (a + 2)) :=
  {x | x ∈ (centerClockPiece P C).region ∧
    |(P.coordinate x).2 - C.center (clockBasePoint P x)| < η}

theorem nearCenterClockRegion_definable (P : ScalarIdentityPiece A) (C : ClockBandCenter a)
    (η : ℝ) : GloballySubanalytic (nearCenterClockRegion P C η) := by
  let T := centerClockPiece P C
  have hclock (j) : GloballySubanalyticOn T.region (clockInput P j) :=
    globallySubanalyticOn_mono (clockInput_definable P j) T.region_definable (fun _ hx => hx.1)
  have hc0 := globallySubanalyticOn_comp_tuple T.region_definable (clockInput P) hclock
    C.center_definable
  have hc : GloballySubanalyticOn T.region (fun x => C.center (clockBasePoint P x)) :=
    globallySubanalyticOn_mono hc0 T.region_definable (fun _ hx => ⟨hx, hx.2⟩)
  have hu : GloballySubanalyticOn T.region (fun x => (P.coordinate x).2) := by
    simpa using globallySubanalyticOn_mono (P.coordinate_definable 1)
      T.region_definable (fun _ hx => hx.1)
  have hdiff : GloballySubanalyticOn T.region
      (fun x => |(P.coordinate x).2 - C.center (clockBasePoint P x)|) := by
    simpa only [one_mul] using globallySubanalyticOn_abs
      (globallySubanalyticOn_signed_sub hu hc 1)
  have hη : GloballySubanalyticOn T.region (fun _ => η) := by
    simpa using globallySubanalytic_polynomialGraphOn T.region_definable (MvPolynomial.C η)
  exact globallySubanalytic_lt hdiff hη

theorem nearCenterClockRegion_fiber_open (P : ScalarIdentityPiece A) (C : ClockBandCenter a)
    (η : ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ nearCenterClockRegion P C η} := by
  simp_rw [nearCenterClockRegion, mem_setOf_eq, clockBasePoint_append]
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hcoord := (P.coordinate_analytic p z hz.1.1).continuousAt
  have hb : Fin.snoc p (P.coordinate (Fin.append p (planeCoordinates z))).1 ∈ C.base := by
    simpa only [clockBasePoint_append, singletonClockBandCenters] using hz.1.2
  have hcenter := C.value_analytic p (P.coordinate (Fin.append p (planeCoordinates z))).1 hb
  have hcomp : ContinuousAt (fun w : Plane =>
      C.value p (P.coordinate (Fin.append p (planeCoordinates w))).1) z :=
    ContinuousAt.comp (f := fun w : Plane => (P.coordinate (Fin.append p (planeCoordinates w))).1)
      hcenter.continuousAt hcoord.fst
  have hdiff : ContinuousAt (fun w : Plane =>
      |(P.coordinate (Fin.append p (planeCoordinates w))).2 -
        C.value p (P.coordinate (Fin.append p (planeCoordinates w))).1|) z :=
    (hcoord.snd.sub hcomp).abs
  have hold := ((centerClockPiece P C).region_fiber_open p).mem_nhds hz.1
  have hnear := hdiff.preimage_mem_nhds (isOpen_Iio.mem_nhds hz.2)
  filter_upwards [hold, hnear] with w hw hn
  exact ⟨hw, hn⟩

/-- The current physical chart is restricted near a full center without
changing its clock, state or scalar field. Center branches themselves
remain unrestricted by this later displacement cutoff.
Source: 09-subdivision.tex:433–465,566–573. -/
def nearCenterClockPiece (P : ScalarIdentityPiece A) (C : ClockBandCenter a) (η : ℝ) :
    ScalarIdentityPiece A :=
  restrictScalarPiece P (nearCenterClockRegion P C η) (fun _ hx => hx.1.1)
    (nearCenterClockRegion_fiber_open P C η) (nearCenterClockRegion_definable P C η)

theorem nearCenterClockPiece_mem (P : ScalarIdentityPiece A) (C : ClockBandCenter a)
    (η : ℝ) (x : Space (a + 2)) :
    x ∈ (nearCenterClockPiece P C η).region ↔
      x ∈ P.region ∧ clockBasePoint P x ∈ C.base ∧
        |(P.coordinate x).2 - C.center (clockBasePoint P x)| < η := by
  change (_ ∧ _) ↔ _
  exact and_assoc

#print axioms nearCenterClockRegion_definable
#print axioms nearCenterClockRegion_fiber_open
#print axioms nearCenterClockPiece
#print axioms nearCenterClockPiece_mem

end Hilbert16.ScalarSubdivision
