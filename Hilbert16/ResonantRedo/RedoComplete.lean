import Hilbert16.Blueprint.Subdivision.Covers.Regular3
import Hilbert16.Blueprint.Subdivision.Covers.ResonanceSubdivision
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.ResonantRedo.RedoPieces
import Hilbert16.ResonantRedo.RegularLaterFrame
import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.ScalarSubdivision.CoverAssembly
/-! # A cover built in the order of the one-redo argument

The pole split and its preparations fix the exponent lists of all linear
zero-time annuli before any tolerance. The resonances of these lists, the
weighted preparations of the unrestricted weighted pieces, the small-slope
thresholds of the new exponent lists, the resonance widths and the far rate
margins are fixed next; only then is the final tolerance chosen and the
regular subdivision carried out at that tolerance, with one rational
weighting near each nonzero resonance. Every linear zero-time annulus then
has a rate margin and an amplitude bound fixed before the tolerance.
Source: 09-subdivision.tex:207–232,283–292,556–650.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set
open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The regular subdivision at a tolerance chosen after the rate margin and
the amplitude bound of all linear zero-time annuli: every piece is a
constant-state piece, a regular terminal box, or a regular annulus whose
linear zero-time branch has the margin `δ` and the amplitude bound `B`.
Source: 09-subdivision.tex:556–650. -/
theorem redo_complete_pieces (A : PolynomialFieldFamily d a) (ε : ℝ) (hε : 0 < ε) :
    ∃ η δ B : ℝ, 0 < η ∧ η ≤ ε ∧ η ≤ 1 / 4 ∧ 0 < δ ∧ 0 ≤ B ∧ 4 * η * B ≤ δ ∧
      ∃ T : ScalarCover A, ∀ k, RegularPieceForm (T.piece k) η δ B :=
  redo_complete_pieces_of_zones A ε hε

/-- A cover in regular form with uniform rate margin and amplitude bound is a
regular resonance subdivision of itself. Source: 09-subdivision.tex:617–657. -/
theorem redo_complete_cover (A : PolynomialFieldFamily d a) (ε : ℝ) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧
      ∃ S : ScalarCover A, ∃ R : ResonanceSubdivision S ε', R.Regular := by
  obtain ⟨η, δ, B, hη, hηε, hη4, hδ, _, hsmall, T, hT⟩ := redo_complete_pieces A ε hε
  obtain ⟨R, hR⟩ := regular_resonance_of_pieceForms T (fun k => identityPieceSubdivision (T.piece k))
    hδ hη4 hsmall hη.le (fun k _ => hT k)
  exact ⟨η, hη, hηε, T, R, hR⟩

end Hilbert16.ResonantRedo
