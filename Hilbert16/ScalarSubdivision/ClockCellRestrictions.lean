import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientClockSubdivision
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
/-! # Dense clock-cell restrictions with unchanged scalar coordinates -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (AnalyticCellPartition)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Open clock cells retain the original coordinate and scalar functions.
Their dense union preserves the omitted cells on actual physical
frontiers. Source: 09-subdivision.tex:50–67,355–363. -/
theorem exists_clockCellRestrictionSubdivision (P : ScalarIdentityPiece A)
    {B : Set (Space (a + 1))} (E : AnalyticCellPartition B)
    (hbase : ∀ x ∈ P.region, clockBasePoint P x ∈ B) :
    ∃ T : ScalarPieceSubdivision P, ∀ l, ∃ j : OpenClockCell E,
      T.piece l = clockCellRestriction P (E.cell j.val) (E.definableCell j.val) j.property := by
  classical
  let e := clockCellEnumeration E
  let piece (k : Fin (Fintype.card (OpenClockCell E))) :=
    clockCellRestriction P (E.cell (e.symm k).val) (E.definableCell (e.symm k).val) (e.symm k).property
  refine ⟨{
    count := Fintype.card (OpenClockCell E)
    piece := piece
    subset := fun _ _ hx => hx.1
    dense := ?_ }, fun k => ⟨e.symm k, rfl⟩⟩
  intro p
  apply (openClockCells_dense P E hbase p).trans
  apply closure_minimal ?_ (isClosed_iUnion_of_finite (fun _ => isClosed_closure))
  rintro z ⟨j, hj⟩
  refine mem_iUnion.mpr ⟨e j, subset_closure ?_⟩
  change Fin.append p (planeCoordinates z) ∈ (piece (e j)).region
  simp only [piece, e.symm_apply_apply]
  exact hj

#print axioms exists_clockCellRestrictionSubdivision

end Hilbert16.ScalarSubdivision
