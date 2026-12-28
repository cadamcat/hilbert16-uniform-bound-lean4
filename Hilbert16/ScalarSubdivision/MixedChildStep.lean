import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.ScalarSubdivision.CoverAssembly
/-! # Mixed terminal and rank subdivisions of every child -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A child that already splits into terminal pieces and lower-rank boxes
composes to one terminal-or-lower-rank subdivision of the parent.
Source: 09-subdivision.tex:540–583. -/
theorem exists_terminal_or_rank_of_mixed_children
    (s : ScalarBoxState A) (ε : ℝ) {P : ScalarIdentityPiece A}
    (D : ScalarPieceSubdivision P)
    (h : ∀ k, ∃ E : ScalarPieceSubdivision (D.piece k), ∀ l,
      terminalScalarPiece (E.piece l) ε ∨
        ∃ t : ScalarBoxState A, t.piece = E.piece l ∧ t.rank < s.rank) :
    ∃ R : ScalarPieceSubdivision P, ∀ j,
      terminalScalarPiece (R.piece j) ε ∨
        ∃ t : ScalarBoxState A, t.piece = R.piece j ∧ t.rank < s.rank := by
  classical
  choose E hE using h
  obtain ⟨R, hR⟩ := D.exists_compose E
  refine ⟨R, fun j => ?_⟩
  obtain ⟨k, l, hj⟩ := hR j
  rw [hj]
  exact hE k l

#print axioms exists_terminal_or_rank_of_mixed_children

end Hilbert16.ScalarSubdivision
