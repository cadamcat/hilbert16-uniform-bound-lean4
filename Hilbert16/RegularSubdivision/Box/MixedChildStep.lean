import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.ScalarSubdivision.CoverAssembly
/-! # Mixed terminal and rank_reg subdivisions of every child -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A child that already splits into terminal pieces and lower-rank_reg boxes
composes to one terminal-or-lower-rank_reg subdivision of the parent.
Source: 09-subdivision.tex:540–583. -/
theorem exists_terminal_or_rank_of_mixed_children_reg
    (s : ScalarBoxState_reg A) (ε : ℝ) {P : ScalarIdentityPiece A}
    (D : ScalarPieceSubdivision P)
    (h : ∀ k, ∃ E : ScalarPieceSubdivision (D.piece k), ∀ l,
      terminalScalarPiece_reg (E.piece l) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = E.piece l ∧ t.rank_reg < s.rank_reg) :
    ∃ R : ScalarPieceSubdivision P, ∀ j,
      terminalScalarPiece_reg (R.piece j) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = R.piece j ∧ t.rank_reg < s.rank_reg := by
  classical
  choose E hE using h
  obtain ⟨R, hR⟩ := D.exists_compose_reg E
  refine ⟨R, fun j => ?_⟩
  obtain ⟨k, l, hj⟩ := hR j
  rw [hj]
  exact hE k l

#print axioms exists_terminal_or_rank_of_mixed_children_reg

end Hilbert16.ScalarSubdivision
