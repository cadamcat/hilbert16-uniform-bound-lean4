import Hilbert16.MixedLayers.FastJointNorm
import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
/-!
# The joint fiber norm of a fiber series
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. `slice_fiberSer` (FastJointSeries.lean): slice `0` is `ser φ`, slice `k + 1` is `ser (t (k + 1))`. Split the `knorm` sum at `m = 0` (`ENNReal.tsum_eq_add_tsum_ite` or `tsum_eq_zero_add'` with `ENNReal.summable`), `pow_zero`, `mul_one`. -/
/-- The joint fiber norm of `φ + Σ_{k ≥ 1} t_k u^k`. -/
theorem knorm_fiberSer (T : Set (Fin n → ℕ)) (w r : ℝ≥0) (φ : (Fin n → ℕ) → ℂ)
    (t : ℕ → (Fin n → ℕ) → ℂ) :
    knorm T w r (fiberSer φ t) =
      snorm T w (ser φ) + ∑' k : ℕ, snorm T w (ser (t (k + 1))) * (r : ℝ≥0∞) ^ (k + 1) := by
  rw [knorm, tsum_eq_zero_add' ENNReal.summable]
  simp [slice_fiberSer]

end Hilbert16.MixedLayers
