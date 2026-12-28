import Hilbert16.Blueprint.PacketTests
/-!
# Gap thresholds for chart rooms

The comparisons `L_a - L_b ≥ g` for all pairs of nodes `a < b`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

/-- The reference-log gap `L_a - L_b` as a rate expression. -/
def gapExpression {m : ℕ} (a b : Fin m) : RateExpression m :=
  .add (.logarithm a) (.mul (.constant (-1)) (.logarithm b))

/-- The comparisons `L_a - L_b ≥ g` for all `a < b`. -/
def allGapComparisons (m : ℕ) (g : ℝ) : List (RateExpression m × ℝ) :=
  (List.finRange m).flatMap fun a => (List.finRange m).filterMap fun b =>
    if a < b then some (gapExpression a b, g) else none

end Hilbert16.OneRateLayers
