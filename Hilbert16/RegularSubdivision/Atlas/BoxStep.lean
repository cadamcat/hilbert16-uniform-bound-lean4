import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.RegularSubdivision.Atlas.Box.RankStep
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.FiniteScalarBoxInduction
import Hilbert16.ScalarSubdivision.CoverAssembly
/-! # Literal chart atlases through the box induction

One step of the regular box induction changes charts only by parameter-only
clock shifts, restrictions, state reflections and translations by constants,
and state shifts and scalings by data prepared in the current clock. Hence a
literal chart atlas of a uniform box passes to every piece of its subdivision.
Source: 09-subdivision.tex:343–595,662–666,746–764.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- One step of the regular box induction with literal chart atlases: every
uniform box with an atlas subdivides into terminal pieces or boxes of smaller
rank, each with an atlas. Source: 09-subdivision.tex:343–595,746–764. -/
theorem scalarBoxState_terminal_or_lower_rank_reg_atlas
    (s : ScalarBoxState_reg A) (ε : ℝ) (hε : 0 < ε) (hs : s.piece.HasLiteralChartAtlas) :
    ∃ D : ScalarPieceSubdivision s.piece,
      ∀ k, (D.piece k).HasLiteralChartAtlas ∧
        (terminalScalarPiece_reg (D.piece k) ε ∨
          ∃ t : ScalarBoxState_reg A, t.piece = D.piece k ∧ t.rank_reg < s.rank_reg) :=
  rankStep_selectorCover_reg_atlas s ε hε hs

/-- The regular box induction with literal chart atlases: a uniform box with an
atlas subdivides into terminal pieces with atlases.
Source: 09-subdivision.tex:343–595,746–764. -/
theorem exists_terminalSubdivision_reg_atlas (s : ScalarBoxState_reg A) (ε : ℝ) (hε : 0 < ε)
    (hs : s.piece.HasLiteralChartAtlas) :
    ∃ D : ScalarPieceSubdivision s.piece,
      ∀ k, (D.piece k).HasLiteralChartAtlas ∧ terminalScalarPiece_reg (D.piece k) ε := by
  let State := {t : ScalarBoxState_reg A // t.piece.HasLiteralChartAtlas}
  have h := exists_terminalSubdivision_of_rank_reg (State := State) (fun t => t.val.piece)
    (fun t => t.val.rank_reg)
    (fun P => P.HasLiteralChartAtlas ∧ terminalScalarPiece_reg P ε) (fun t => by
      obtain ⟨D, hD⟩ := scalarBoxState_terminal_or_lower_rank_reg_atlas t.val ε hε t.property
      refine ⟨D, fun k => ?_⟩
      obtain ⟨hat, hk | ⟨t', ht', hlt⟩⟩ := hD k
      · exact Or.inl ⟨hat, hk⟩
      · exact Or.inr ⟨⟨t', ht' ▸ hat⟩, ht', hlt⟩) ⟨s, hs⟩
  exact h

end Hilbert16.ScalarSubdivision
