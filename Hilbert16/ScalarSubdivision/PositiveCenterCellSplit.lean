import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockContinuity
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedOuterDomains
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.SlopeRegimeSubdivision
import Hilbert16.ScalarSubdivision.SmallScaleInnerOuter
/-! # Scale and state pieces of one positive-center cell -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily)

variable {d a n m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {earlier : Fin m → Space (a + 1) → ℝ}

/-- The positive-center chart cut to one prepared cell. The coordinate and
the scalar stay those of the positive center.
Source: 09-subdivision.tex:467–493. -/
def positiveCenterCellPiece (C : RegularCriticalBranch P B n θ)
    (F : FullCriticalPreparation C earlier) (cell : OpenClockCell F.partition) :
    ScalarIdentityPiece A :=
  restrictScalarPiece C.positiveCenterPiece
    (preparedClockRegion C.positiveCenterPiece (F.partition.cell cell.val))
    (fun _ hx => hx.1)
    (preparedClockDomain C.positiveCenterPiece (F.partition.definableCell cell.val)
      cell.property (F.prepared cell.val)).fiber_open
    (preparedClockDomain C.positiveCenterPiece (F.partition.definableCell cell.val)
      cell.property (F.prepared cell.val)).definable

/-- The centered state is positive on the positive-center chart.
Source: 09-subdivision.tex:158–174. -/
theorem positiveCenter_state_pos (C : RegularCriticalBranch P B n θ)
    {x : Space (a + 2)} (hx : x ∈ C.positiveCenterPiece.region) :
    0 < (C.positiveCenterPiece.coordinate x).2 := by
  simpa only [RegularCriticalBranch.positiveCenterPiece, clockBandPiece] using
    movingCenterPiece_positive_state P C.center.value (Or.inl rfl)
      (clockBandDomain P C.center 1) x hx

/-- One positive-center cell is covered by the small positive chart, the
open set where the prepared scale exceeds `δ / 2`, and the open set where
the state exceeds `η / 2`. The thresholds themselves lie in those opens.
Source: 09-subdivision.tex:467–493,540–571. -/
theorem exists_positiveCenterCell_scaleState_subdivision
    (C : RegularCriticalBranch P B n θ)
    (F : FullCriticalPreparation C earlier) (cell : OpenClockCell F.partition)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    let S := positiveCenterCellPiece C F cell
    let i := RegularCriticalBranch.radiusIndex n m
    ∃ D : ScalarPieceSubdivision S,
      (∃ k, D.piece k = smallScalePositivePiece C.positiveCenterPiece
        (F.partition.definableCell cell.val) cell.property (F.prepared cell.val) i δ η) ∧
      (∃ k, ∀ x ∈ (D.piece k).region,
        δ / 2 < preparedScaleValue C.positiveCenterPiece (F.prepared cell.val) i x) ∧
      (∃ k, ∀ x ∈ (D.piece k).region, η / 2 < (C.positiveCenterPiece.coordinate x).2) := by
  intro S i
  let Q := F.prepared cell.val
  let hV := F.partition.definableCell cell.val
  let hopen := cell.property
  have hconst (c : ℝ) : GloballySubanalyticOn S.region (fun _ => c) := by
    simpa using globallySubanalytic_polynomialGraphOn S.region_definable (MvPolynomial.C c)
  have hcconst (c : ℝ) (p : Space a) : ContinuousOn (fun _ : Plane => c)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ S.region} := continuousOn_const
  have hscaleDef : GloballySubanalyticOn S.region
      (preparedScaleValue C.positiveCenterPiece Q i) :=
    preparedScaleValue_definable C.positiveCenterPiece hV hopen Q i
  have hscaleCont (p : Space a) : ContinuousOn
      (fun z : Plane => preparedScaleValue C.positiveCenterPiece Q i
        (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ S.region} := by
    apply (preparedClockScale_continuous C.positiveCenterPiece hV hopen Q i p).congr
    intro z _
    simp only [preparedScaleValue, Fin.append_left]
  have hstateDef : GloballySubanalyticOn S.region
      (fun x => (C.positiveCenterPiece.coordinate x).2) := by
    simpa using globallySubanalyticOn_mono
      (by simpa using C.positiveCenterPiece.coordinate_definable 1)
      S.region_definable (fun _ hx => hx.1)
  have hstateCont (p : Space a) : ContinuousOn
      (fun z : Plane => (C.positiveCenterPiece.coordinate
        (Fin.append p (planeCoordinates z))).2)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ S.region} :=
    fun z hz => (C.positiveCenterPiece.coordinate_analytic p z hz.1).continuousAt.snd.continuousWithinAt
  let small := smallScalePositivePiece C.positiveCenterPiece hV hopen Q i δ η
  let largeScale := scalarLessPiece S (fun _ => δ / 2)
    (preparedScaleValue C.positiveCenterPiece Q i)
    (hconst (δ / 2)) hscaleDef (hcconst (δ / 2)) hscaleCont
  let largeState := scalarLessPiece S (fun _ => η / 2)
    (fun x => (C.positiveCenterPiece.coordinate x).2)
    (hconst (η / 2)) hstateDef (hcconst (η / 2)) hstateCont
  refine ⟨{
    count := 3
    piece := ![small, largeScale, largeState]
    subset := ?_
    dense := ?_ }, ?_, ?_, ?_⟩
  · intro k x hx
    fin_cases k
    · exact hx.1
    · exact hx.1
    · exact hx.1
  · intro p z hz
    let x := Fin.append p (planeCoordinates z)
    have hpos : 0 < (C.positiveCenterPiece.coordinate x).2 :=
      positiveCenter_state_pos C hz.1
    by_cases hscale : preparedScaleValue C.positiveCenterPiece Q i x < δ
    · by_cases hstate : (C.positiveCenterPiece.coordinate x).2 < η
      · exact mem_iUnion.mpr ⟨0, subset_closure ⟨hz, hpos, hstate, hscale⟩⟩
      · have hle : η ≤ (C.positiveCenterPiece.coordinate x).2 := le_of_not_gt hstate
        exact mem_iUnion.mpr ⟨2, subset_closure ⟨hz,
          lt_of_lt_of_le (half_lt_self hη) hle⟩⟩
    · have hle : δ ≤ preparedScaleValue C.positiveCenterPiece Q i x :=
        le_of_not_gt hscale
      exact mem_iUnion.mpr ⟨1, subset_closure ⟨hz,
        lt_of_lt_of_le (half_lt_self hδ) hle⟩⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, fun _ hx => hx.2⟩
  · exact ⟨2, fun _ hx => hx.2⟩

#print axioms positiveCenter_state_pos
#print axioms exists_positiveCenterCell_scaleState_subdivision

end Hilbert16.ScalarSubdivision
