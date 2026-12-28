import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.SnormMonoSet
/-!
# Monotonicity of the joint norm in the index set
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. Termwise `snorm_mono_set h`, `mul_le_mul_right'`, `ENNReal.tsum_le_tsum`. -/
/-- The joint norm is monotone in the set of fast indices. -/
theorem jnorm_mono_set {T T' : Set (Fin n → ℕ)} (h : T ⊆ T') (w r : ℝ≥0) (f : StateSeries n) :
    jnorm T w r f ≤ jnorm T' w r f := by
  unfold jnorm
  refine ENNReal.tsum_le_tsum fun m => ?_
  have hsnorm : snorm T w (PowerSeries.coeff m f) ≤
      snorm T' w (PowerSeries.coeff m f) := by
    unfold snorm
    refine ENNReal.tsum_le_tsum fun d => ?_
    by_cases hd : (⇑d : Fin n → ℕ) ∈ T
    · have hd' : (⇑d : Fin n → ℕ) ∈ T' := h hd
      simp [Set.indicator, hd, hd']
    · simp [Set.indicator, hd]
  exact mul_le_mul' hsnorm le_rfl

end Hilbert16.MixedLayers
