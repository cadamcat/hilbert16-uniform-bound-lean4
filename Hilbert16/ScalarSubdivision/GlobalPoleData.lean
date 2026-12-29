import Hilbert16.ScalarSubdivision.GlobalPoleCover
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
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

end Hilbert16.ScalarSubdivision
