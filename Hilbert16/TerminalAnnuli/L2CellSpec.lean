import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L2Sep
/-!
# Cell specs from actual region points in the bounded-slope regime

The cell slope center is the signed amplitude at an actual region point;
its sign is chosen by the sign of the center, and its separation comes
from the frame rate margin. The caller supplies the analytic room data.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The sign of a slope center, as a rational. -/
def l2CellSign (A0c : ℝ) : ℚ := if 0 ≤ A0c then 1 else -1

/-- The cell sign signs a nonzero center. -/
theorem l2CellSign_spec (A0c : ℝ) (hA0 : A0c ≠ 0) :
    ((l2CellSign A0c : ℚ) : ℝ) * |A0c| = A0c := by
  unfold l2CellSign
  split_ifs with h
  · simp only [Rat.cast_one, one_mul]
    exact abs_of_nonneg h
  · simp only [Rat.cast_neg, Rat.cast_one]
    have habs : |A0c| = -A0c := abs_of_neg (lt_of_not_ge h)
    linarith

end Hilbert16.TerminalAnnuli
