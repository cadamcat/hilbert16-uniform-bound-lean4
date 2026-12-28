import Hilbert16.MixedLayers.FastJointNorm
import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
/-!
# The joint fiber norm of a lifted fast series
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

private theorem slice_liftF (m : ℕ) (s : FastSeries n) :
    slice m (liftF s) = if m = 0 then s else 0 := by
  apply ser_ext
  intro κ
  rw [cf_slice, cf_liftF, append_last, append_castAdd]
  by_cases hm : m = 0 <;> simp [hm, cf]

/- Proof sketch. `slice m (liftF s) = if m = 0 then s else 0` (`ser_ext`, `cf_slice`, `cf_liftF`, `append_last`, `append_castAdd`; `ser_cf`). So the `knorm` sum has the single term `m = 0` (`tsum_eq_single 0`; `snorm` of `0` is `0` since every coefficient vanishes), equal to `snorm T w s * 1`. -/
/-- A fast series lifted to the joint ring has the same norm. -/
theorem knorm_liftF (T : Set (Fin n → ℕ)) (w r : ℝ≥0) (s : FastSeries n) :
    knorm T w r (liftF s) = snorm T w s := by
  rw [knorm, tsum_eq_single 0]
  · rw [slice_liftF]
    simp
  · intro m hm
    rw [slice_liftF]
    simp [hm, snorm]

end Hilbert16.MixedLayers
