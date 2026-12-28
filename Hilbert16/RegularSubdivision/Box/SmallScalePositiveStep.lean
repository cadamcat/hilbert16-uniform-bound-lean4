import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.CoverAssembly
/-! # Annuli and rank_reg drops on one small positive chart -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular RegAnn)

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Nested annulus subdivisions and lower-rank_reg subdivisions of the
children compose to one terminal-or-lower-rank_reg subdivision. An annulus
child is terminal. Source: 09-subdivision.tex:540–583. -/
theorem exists_terminal_or_rank_of_split_reg
    (s : ScalarBoxState_reg A) (ε : ℝ) {P : ScalarIdentityPiece A}
    (D : ScalarPieceSubdivision P)
    (h : ∀ k, (∃ E : ScalarPieceSubdivision (D.piece k), ∀ l,
        ∃ G : ScalarPieceSubdivision (E.piece l),
          ∀ i, RegAnn (G.piece i) ε) ∨
      (∃ E : ScalarPieceSubdivision (D.piece k), ∀ l,
        ∃ t : ScalarBoxState_reg A, t.piece = E.piece l ∧ t.rank_reg < s.rank_reg)) :
    ∃ R : ScalarPieceSubdivision P, ∀ j,
      terminalScalarPiece_reg (R.piece j) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = R.piece j ∧ t.rank_reg < s.rank_reg := by
  classical
  have hE : ∀ k, ∃ E : ScalarPieceSubdivision (D.piece k), ∀ l,
      terminalScalarPiece_reg (E.piece l) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = E.piece l ∧ t.rank_reg < s.rank_reg := by
    intro k
    rcases h k with ⟨E, hE⟩ | ⟨E, hE⟩
    · choose G hG using hE
      obtain ⟨R, hR⟩ := E.exists_compose_reg G
      refine ⟨R, fun j => ?_⟩
      obtain ⟨l, i, hj⟩ := hR j
      rw [hj]
      exact Or.inl (Or.inr (Or.inr (hG l i)))
    · exact ⟨E, fun l => Or.inr (hE l)⟩
  choose E hE using hE
  obtain ⟨R, hR⟩ := D.exists_compose_reg E
  refine ⟨R, fun j => ?_⟩
  obtain ⟨k, l, hj⟩ := hR j
  rw [hj]
  exact hE k l

#print axioms exists_terminal_or_rank_of_split_reg

end Hilbert16.ScalarSubdivision
