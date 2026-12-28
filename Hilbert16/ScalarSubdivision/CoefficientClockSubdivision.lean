import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDensity
import Hilbert16.ScalarSubdivision.CoefficientStrata
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Coefficient strata as physical refinements with the current clock -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def clockCellRestriction (P : ScalarIdentityPiece A) (C : Set (Space (a + 1)))
    (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C}) : ScalarIdentityPiece A :=
  restrictScalarPiece P (preparedClockRegion P C) (fun _ hx => hx.1) (by
    intro p
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hbase : Fin.snoc p (P.coordinate (Fin.append p (planeCoordinates z))).1 ∈ C := by
      simpa only [clockBasePoint_append] using hz.2
    have hold := (P.region_fiber_open p).mem_nhds hz.1
    have hc := (P.coordinate_analytic p z hz.1).continuousAt.fst
    have hnew := hc.preimage_mem_nhds ((hopen p).mem_nhds hbase)
    filter_upwards [hold, hnew] with w hw hb
    exact ⟨hw, by simpa only [clockBasePoint_append, mem_preimage, mem_setOf_eq] using hb⟩)
    (globallySubanalytic_definable_preimage P.region_definable
      (clockInput P) (clockInput_definable P) hC)

/-- Regular coefficient strata subdivide the actual physical piece
without changing its scalar or clock. Graph strata are included in the
actual new frontiers through density. Source: 09-subdivision.tex:278–289,326–340. -/
theorem exists_coefficientClockSubdivision {q : ℕ} {B : Set (Space (a + 1))}
    {f : Fin q → Space (a + 1) → ℝ} (P : ScalarIdentityPiece A)
    (S : RegularCoefficientStrata B f) (hbase : ∀ x ∈ P.region, clockBasePoint P x ∈ B) :
    ∃ D : ScalarPieceSubdivision P, ∀ k, ∃ j : Fin S.count,
      ∃ hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ S.base j},
        D.piece k = clockCellRestriction P (S.base j) (S.baseDefinable j) hopen := by
  classical
  let I := {j : Fin S.count // ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ S.base j}}
  let e := Fintype.equivFin I
  let piece (k : Fin (Fintype.card I)) :=
    clockCellRestriction P (S.base (e.symm k).val) (S.baseDefinable (e.symm k).val) (e.symm k).property
  refine ⟨{
    count := Fintype.card I
    piece := piece
    subset := fun _ _ hx => hx.1
    dense := ?_ }, fun k => ⟨(e.symm k).val, (e.symm k).property, rfl⟩⟩
  intro p
  apply (scalarPiece_avoid_clock_levels_dense P (fun j => cellClockObstruction (S.baseCell j)) p).trans
  apply closure_minimal
  · rintro z ⟨hz, havoid⟩
    obtain ⟨j, hj⟩ := (S.covers _).mp (hbase _ hz)
    have hmem : Fin.snoc p (P.coordinate (Fin.append p (planeCoordinates z))).1 ∈ S.base j := by
      simpa only [clockBasePoint_append] using hj
    let ij : I := ⟨j, cellClockObstruction_open (S.baseCell j) p _ hmem (havoid j)⟩
    refine mem_iUnion.mpr ⟨e ij, subset_closure ?_⟩
    change Fin.append p (planeCoordinates z) ∈ (piece (e ij)).region
    simp only [piece, e.symm_apply_apply]
    exact ⟨hz, hj⟩
  · exact isClosed_iUnion_of_finite (fun _ => isClosed_closure)

#print axioms clockCellRestriction
#print axioms exists_coefficientClockSubdivision

end Hilbert16.ScalarSubdivision
