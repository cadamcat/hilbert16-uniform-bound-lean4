import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCoverRefinement
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.RankStepCases
import Hilbert16.ScalarSubdivision.CoverAssembly
/-!
# Finite induction from uniform boxes to terminal charts

A cover in initial form is already terminal on identically zero pieces
and on annuli. Each remaining uniform box subdivides into terminal
scalar pieces or uniform boxes of strictly smaller rank_reg. Repeating that
step produces a terminal cover. Source: 09-subdivision.tex:343–595.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Every uniform box subdivides into terminal scalar pieces or uniform
boxes of strictly smaller rank_reg. Source: 09-subdivision.tex:343–595. -/
theorem scalarBoxState_terminal_or_lower_rank_reg
    (s : ScalarBoxState_reg A) (ε : ℝ) (_hε : 0 < ε) :
    ∃ D : ScalarPieceSubdivision s.piece,
      ∀ k, terminalScalarPiece_reg (D.piece k) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = D.piece k ∧ t.rank_reg < s.rank_reg :=
  rankStep_selectorCover_reg s ε _hε

end Hilbert16.ScalarSubdivision

namespace Hilbert16.Blueprint.Packages

open Hilbert16.ScalarSubdivision

/-- Finite jet-order induction sends a certified initial scalar cover (whose
uniform boxes carry `ScalarBoxState_reg` witnesses) to a terminal cover without
using `exists_initial_scalarBoxState_reg`. Source: 09-subdivision.tex:343–595. -/
theorem finite_scalar_box_induction_of_certified_reg
    {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (ε : ℝ) (hε : 0 < ε) (hS : CertifiedInitialForms_reg S ε) :
    ∃ T : ScalarCover A, Nonempty (ScalarCoverRefinement S T) ∧ RegularTerminalCover_reg T ε :=
  finite_scalar_box_induction_of_certified_step_reg S ε hS
    (fun s => scalarBoxState_terminal_or_lower_rank_reg s ε hε)

#print axioms finite_scalar_box_induction_of_certified_reg
#print axioms Hilbert16.ScalarSubdivision.scalarBoxState_terminal_or_lower_rank_reg

end Hilbert16.Blueprint.Packages
