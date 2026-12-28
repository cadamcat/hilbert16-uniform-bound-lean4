import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.OuterCutoffRegions
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedCriticalCoefficientData
import Hilbert16.ScalarSubdivision.PreparedCriticalRadius
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
/-! # Outer cutoff on a prepared positive-center cell -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem preparedClockRegion_definable_reg {V : Set (Space (a + 1))}
    (P : ScalarIdentityPiece A) (hV : GloballySubanalytic V) :
    GloballySubanalytic (preparedClockRegion P V) := by
  have h := globallySubanalytic_definable_preimage P.region_definable (clockInput P)
    (clockInput_definable P) hV
  change GloballySubanalytic (preparedClockRegion P V) at h
  exact h

theorem preparedClockRegion_fiber_open_reg {V : Set (Space (a + 1))}
    (P : ScalarIdentityPiece A)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V}) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ preparedClockRegion P V} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hbase : Fin.snoc p (P.coordinate (Fin.append p (planeCoordinates z))).1 ∈ V := by
    simpa only [clockBasePoint_append] using hz.2
  have hold := (P.region_fiber_open p).mem_nhds hz.1
  have hcoord := (P.coordinate_analytic p z hz.1).continuousAt.fst
  have hnew := hcoord.preimage_mem_nhds ((hopen p).mem_nhds hbase)
  filter_upwards [hold, hnew] with w hw hb
  exact ⟨hw, by simpa only [clockBasePoint_append, mem_preimage, mem_setOf_eq] using hb⟩

variable {P : ScalarIdentityPiece A} {B : UniformBoxForm P} {n m : ℕ} {θ : ℝ}

/-- A prepared cell of the positive center carries the outer cutoff.
The radius is continuous on that cell, and the state coordinate stays
the positive-center coordinate. Source: 09-subdivision.tex:540–571. -/
theorem positiveCenter_outerCutoffPiece_reg (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) {V : Set (Space (a + 1))}
    (hV : V ⊆ C.center.base) (hcell : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V (C.preparationData earlier)) (α δ : ℝ) :
    let L := C.positiveCenterPiece
    let radius : Space (a + 2) → ℝ := fun x => C.radius (clockBasePoint L x)
    let parent := restrictScalarPiece L (preparedClockRegion L V) (fun _ hx => hx.1)
      (preparedClockRegion_fiber_open_reg L hopen)
      (preparedClockRegion_definable_reg L hcell)
    ∃ hradius : GloballySubanalyticOn parent.region radius,
      ∃ hcont : ∀ p : Space a, ContinuousOn
        (fun z : Plane => radius (Fin.append p (planeCoordinates z)))
        {z : Plane | Fin.append p (planeCoordinates z) ∈ parent.region},
      let piece := outerCutoffPiece_reg parent radius hradius hcont α δ
      ∀ x ∈ piece.region,
        (L.coordinate x).2 < δ ∧
          C.radius (clockBasePoint L x) ≤ α * (L.coordinate x).2 / 2 := by
  intro L radius parent
  let hradius : GloballySubanalyticOn (preparedClockRegion L V) radius := by
    have hsub := globallySubanalyticOn_comp_tuple L.region_definable (clockInput L)
      (clockInput_definable L) (globallySubanalyticOn_mono C.radius_definable hcell hV)
    change GloballySubanalyticOn (preparedClockRegion L V)
      (fun p => C.radius (clockBasePoint L p)) at hsub
    exact hsub
  have hcont : ∀ p : Space a, ContinuousOn
      (fun z : Plane => radius (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ parent.region} :=
    fun p => C.prepared_radius_continuous earlier hcell hopen Q p
  refine ⟨hradius, hcont, ?_⟩
  intro _ x hx
  exact outerCutoffPiece_bounds_reg parent radius hradius hcont α δ hx

/-- The positive signed-near chart uses the positive-center coordinate.
Source: 09-subdivision.tex:403–419,540–571. -/
theorem positive_signedNear_coordinate_eq_reg
    (C : RegularCriticalBranch P B n θ) (η : ℝ) (x : Space (a + 2)) :
    (signedNearCenterPiece P C.center η (stateSign_sign true)).coordinate x =
      C.positiveCenterPiece.coordinate x := by
  rw [signedNearCenterPiece_coordinate, C.positiveCenterPiece_coordinate]
  simp only [stateSign, ↓reduceIte, one_mul]

/-- The positive signed-near chart uses the positive-center clock base.
Source: 09-subdivision.tex:403–419. -/
theorem positive_signedNear_clockBasePoint_eq_reg
    (C : RegularCriticalBranch P B n θ) (η : ℝ) (x : Space (a + 2)) :
    clockBasePoint (signedNearCenterPiece P C.center η (stateSign_sign true)) x =
      clockBasePoint C.positiveCenterPiece x := by
  rw [signedNearCenterPiece_clockBasePoint, C.positiveCenterPiece_clockBasePoint]

/-- Outer cutoff bounds on the positive center are the same bounds on the
positive signed-near chart. Source: 09-subdivision.tex:540–571. -/
theorem positive_signedNear_outer_bounds_reg
    (C : RegularCriticalBranch P B n θ) (η α δ : ℝ) {x : Space (a + 2)}
    (hst : (C.positiveCenterPiece.coordinate x).2 < δ)
    (hrad : C.radius (clockBasePoint C.positiveCenterPiece x) ≤
      α * (C.positiveCenterPiece.coordinate x).2 / 2) :
    let L := signedNearCenterPiece P C.center η (stateSign_sign true)
    (L.coordinate x).2 < δ ∧
      C.radius (clockBasePoint L x) ≤ α * (L.coordinate x).2 / 2 := by
  intro L
  refine ⟨?_, ?_⟩
  · rw [show (L.coordinate x).2 = (C.positiveCenterPiece.coordinate x).2 from
      congrArg Prod.snd (positive_signedNear_coordinate_eq_reg C η x)]
    exact hst
  · rw [positive_signedNear_clockBasePoint_eq_reg C η x,
      show (L.coordinate x).2 = (C.positiveCenterPiece.coordinate x).2 from
        congrArg Prod.snd (positive_signedNear_coordinate_eq_reg C η x)]
    exact hrad

#print axioms preparedClockRegion_definable_reg
#print axioms preparedClockRegion_fiber_open_reg
#print axioms positiveCenter_outerCutoffPiece_reg
#print axioms positive_signedNear_coordinate_eq_reg
#print axioms positive_signedNear_clockBasePoint_eq_reg
#print axioms positive_signedNear_outer_bounds_reg

end Hilbert16.ScalarSubdivision
