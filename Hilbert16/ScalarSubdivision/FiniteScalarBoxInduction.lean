import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.ScalarSubdivision.RankStepCases
/-!
# Finite induction from uniform boxes to terminal charts

A cover in initial form is already terminal on identically zero pieces
and on annuli. Each remaining uniform box subdivides into terminal
scalar pieces or uniform boxes of strictly smaller rank. Repeating that
step produces a terminal cover. Source: 09-subdivision.tex:343–595.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Every uniform box subdivides into terminal scalar pieces or uniform
boxes of strictly smaller rank. Source: 09-subdivision.tex:343–595. -/
theorem scalarBoxState_terminal_or_lower_rank
    (s : ScalarBoxState A) (ε : ℝ) (_hε : 0 < ε) :
    ∃ D : ScalarPieceSubdivision s.piece,
      ∀ k, terminalScalarPiece (D.piece k) ε ∨
        ∃ t : ScalarBoxState A, t.piece = D.piece k ∧ t.rank < s.rank :=
  rankStep_selectorCover s ε _hε

end Hilbert16.ScalarSubdivision

namespace Hilbert16.Blueprint.Packages

open Hilbert16.ScalarSubdivision

/-- Finite jet-order induction sends an initial scalar cover to a terminal
cover. Source: 09-subdivision.tex:343–595. -/
theorem finite_scalar_box_induction_proof
    {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (ε : ℝ) (hε : 0 < ε) (hS : S.InitialForms ε) :
    ∃ T : ScalarCover A, Nonempty (ScalarCoverRefinement S T) ∧ T.TerminalForms ε :=
  finite_scalar_box_induction_of_step S ε hS
    (fun s => scalarBoxState_terminal_or_lower_rank s ε hε)

end Hilbert16.Blueprint.Packages
