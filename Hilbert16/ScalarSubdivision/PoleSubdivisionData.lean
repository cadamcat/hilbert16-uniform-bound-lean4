import Hilbert16.ScalarSubdivision.PoleSubdivision
/-! # Recovery of the pole bands and distance estimates of subdivided pieces -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem poleSubdivisionPiece_piece {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f) (k : Fin (poleSubdivisionCount F)) :
    ∃ (j : OpenPoleBand F) (i : Fin (poleBandCenterCount F j) × Bool),
      poleSubdivisionPiece P F k = nearestCenterPiece P (regularPoleBandCenters F j) i := by
  let t := (poleSubdivisionEnumeration F).symm k
  exact ⟨t.1, t.2, rfl⟩

theorem polePieceSubdivision_piece {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f)
    (hnonzero : NonzeroClockFibers P f)
    (k : Fin (polePieceSubdivision P F hnonzero).count) :
    ∃ (j : OpenPoleBand F) (i : Fin (poleBandCenterCount F j) × Bool),
      (polePieceSubdivision P F hnonzero).piece k =
        nearestCenterPiece P (regularPoleBandCenters F j) i := by
  let k' := Fin.cast (polePieceSubdivision_count P F hnonzero) k
  have heq : (polePieceSubdivision P F hnonzero).piece k = poleSubdivisionPiece P F k' := by
    simpa only [k', Fin.cast_cast, Fin.cast_refl, id_eq] using
      polePieceSubdivision_piece_cast P F hnonzero k'
  rw [heq]
  exact poleSubdivisionPiece_piece P F k'

end Hilbert16.ScalarSubdivision
