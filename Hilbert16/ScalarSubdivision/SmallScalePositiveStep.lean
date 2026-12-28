import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.ScalarSubdivision.CoverAssembly
/-! # Annuli and rank drops on one small positive chart -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Nested annulus subdivisions and lower-rank subdivisions of the
children compose to one terminal-or-lower-rank subdivision. An annulus
child is terminal. Source: 09-subdivision.tex:540–583. -/
theorem exists_terminal_or_rank_of_split
    (s : ScalarBoxState A) (ε : ℝ) {P : ScalarIdentityPiece A}
    (D : ScalarPieceSubdivision P)
    (h : ∀ k, (∃ E : ScalarPieceSubdivision (D.piece k), ∀ l,
        ∃ G : ScalarPieceSubdivision (E.piece l),
          ∀ i, Nonempty (AnnulusForm (G.piece i) ε)) ∨
      (∃ E : ScalarPieceSubdivision (D.piece k), ∀ l,
        ∃ t : ScalarBoxState A, t.piece = E.piece l ∧ t.rank < s.rank)) :
    ∃ R : ScalarPieceSubdivision P, ∀ j,
      terminalScalarPiece (R.piece j) ε ∨
        ∃ t : ScalarBoxState A, t.piece = R.piece j ∧ t.rank < s.rank := by
  classical
  have hE : ∀ k, ∃ E : ScalarPieceSubdivision (D.piece k), ∀ l,
      terminalScalarPiece (E.piece l) ε ∨
        ∃ t : ScalarBoxState A, t.piece = E.piece l ∧ t.rank < s.rank := by
    intro k
    rcases h k with ⟨E, hE⟩ | ⟨E, hE⟩
    · choose G hG using hE
      obtain ⟨R, hR⟩ := E.exists_compose G
      refine ⟨R, fun j => ?_⟩
      obtain ⟨l, i, hj⟩ := hR j
      rw [hj]
      exact Or.inl (Or.inr (Or.inr (hG l i)))
    · exact ⟨E, fun l => Or.inr (hE l)⟩
  choose E hE using hE
  obtain ⟨R, hR⟩ := D.exists_compose E
  refine ⟨R, fun j => ?_⟩
  obtain ⟨k, l, hj⟩ := hR j
  rw [hj]
  exact hE k l

#print axioms exists_terminal_or_rank_of_split

end Hilbert16.ScalarSubdivision
