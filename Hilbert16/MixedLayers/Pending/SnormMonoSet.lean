import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
/-!
# Monotonicity in the index set
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. `ENNReal.tsum_le_tsum` with `Set.indicator_le_indicator_of_subset` (terms are nonnegative). -/
/-- The norm increases with the index set. -/
theorem snorm_mono_set {T T' : Set (Fin n → ℕ)} (h : T ⊆ T') (w : ℝ≥0) (s : FastSeries n) :
    snorm T w s ≤ snorm T' w s := by
  unfold snorm
  apply ENNReal.tsum_le_tsum
  intro d
  apply Set.indicator_le_indicator_of_subset
  · intro μ hμ
    exact h hμ
  · intro μ
    positivity

end Hilbert16.MixedLayers
