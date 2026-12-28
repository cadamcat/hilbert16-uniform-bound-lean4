import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCentralPassage.Defs
/-!
# Real points of the continued passage's parameter space
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A real point of the clocks and the coefficient point: every coordinate has zero imaginary part. -/
def mixedFastRealPoint {S : MixedSpec} (q : (ℂ × ℂ) × MixedCoefficientPoint S) : Prop :=
  q.1.1.im = 0 ∧ q.1.2.im = 0 ∧ (∀ j, (q.2.1 j).im = 0) ∧ (∀ j, (q.2.2.1 j).im = 0) ∧ q.2.2.2.1.im = 0 ∧
    ∀ j, (q.2.2.2.2 j).im = 0

end Hilbert16.MixedLayers
