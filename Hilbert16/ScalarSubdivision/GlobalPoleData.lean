import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCoverRefinement
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.GlobalPoleCover
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.PhysicalCharts
import Hilbert16.ScalarSubdivision.PhysicalCover
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ShiftedDenominators
/-! # Recovering the local pieces and positive states of the global pole cover -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

theorem assembledCover_piece {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (D : ∀ j, ScalarPieceSubdivision (S.piece j))
    (k : Fin (assembledCover S D).count) :
    ∃ (j : Fin S.count) (i : Fin (D j).count), (assembledCover S D).piece k = (D j).piece i := by
  classical
  let I := (j : Fin S.count) × Fin (D j).count
  let e := Fintype.equivFin I
  exact ⟨(e.symm k).1, (e.symm k).2, rfl⟩

theorem assembledCover_positive_state {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (D : ∀ j, ScalarPieceSubdivision (S.piece j))
    (hD : ∀ j k x, x ∈ ((D j).piece k).region → 0 < (((D j).piece k).coordinate x).2)
    (k : Fin (assembledCover S D).count) (x : Space (a + 2))
    (hx : x ∈ ((assembledCover S D).piece k).region) :
    0 < (((assembledCover S D).piece k).coordinate x).2 := by
  obtain ⟨j, i, heq⟩ := assembledCover_piece S D k
  rw [heq] at hx ⊢
  exact hD j i x hx

theorem physicalPoleCover_piece {d a : ℕ} (A : PolynomialFieldFamily d a)
    (H : RegularPolynomialFactorizations (horizontalClockPolynomial A.first))
    (V : RegularPolynomialFactorizations (verticalClockPolynomial A.second))
    (k : Fin (physicalPoleCover A H V).count) :
    (∃ (j : OpenPoleBand H) (i : Fin (poleBandCenterCount H j) × Bool),
      (physicalPoleCover A H V).piece k =
        nearestCenterPiece (horizontalPiece A) (regularPoleBandCenters H j) i) ∨
    (∃ (j : OpenPoleBand V) (i : Fin (poleBandCenterCount V j) × Bool),
      (physicalPoleCover A H V).piece k =
        nearestCenterPiece (verticalPiece A) (regularPoleBandCenters V j) i) := by
  obtain ⟨j, i, heq⟩ := assembledCover_piece (physicalCover A) (physicalPoleSubdivisions A H V) k
  change Fin 2 at j
  fin_cases j
  · obtain ⟨b, t, ht⟩ := polePieceSubdivision_piece (horizontalPiece A) H
      (horizontalPiece_nonzero_clock_fiber A) i
    exact Or.inl ⟨b, t, heq.trans ht⟩
  · obtain ⟨b, t, ht⟩ := polePieceSubdivision_piece (verticalPiece A) V
      (verticalPiece_nonzero_clock_fiber A) i
    exact Or.inr ⟨b, t, heq.trans ht⟩

theorem physicalPoleCover_positive_state {d a : ℕ} (A : PolynomialFieldFamily d a)
    (H : RegularPolynomialFactorizations (horizontalClockPolynomial A.first))
    (V : RegularPolynomialFactorizations (verticalClockPolynomial A.second))
    (k : Fin (physicalPoleCover A H V).count) (x : Space (a + 2))
    (hx : x ∈ ((physicalPoleCover A H V).piece k).region) :
    0 < (((physicalPoleCover A H V).piece k).coordinate x).2 := by
  apply assembledCover_positive_state (physicalCover A) (physicalPoleSubdivisions A H V) ?_ k x hx
  intro j
  change Fin 2 at j
  fin_cases j
  · exact polePieceSubdivision_positive_state (horizontalPiece A) H
      (horizontalPiece_nonzero_clock_fiber A)
  · exact polePieceSubdivision_positive_state (verticalPiece A) V
      (verticalPiece_nonzero_clock_fiber A)

theorem exists_positive_physicalPoleCover {d a : ℕ} (A : PolynomialFieldFamily d a) :
    ∃ S : ScalarCover A, Nonempty (ScalarCoverRefinement (physicalCover A) S) ∧
      ∀ j x, x ∈ (S.piece j).region → 0 < ((S.piece j).coordinate x).2 := by
  obtain ⟨H⟩ := regularPolynomialFactorizations (horizontalClockPolynomial A.first)
  obtain ⟨V⟩ := regularPolynomialFactorizations (verticalClockPolynomial A.second)
  exact ⟨physicalPoleCover A H V, ⟨physicalPoleRefinement A H V⟩,
    physicalPoleCover_positive_state A H V⟩

#print axioms physicalPoleCover_piece
#print axioms exists_positive_physicalPoleCover

#print axioms assembledCover_piece
#print axioms physicalPoleCover_positive_state

end Hilbert16.ScalarSubdivision
