import Hilbert16.MixedLayers.FastJointNorm
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.JnormMul
import Hilbert16.MixedLayers.Pending.ToStateMul
/-!
# Submultiplicativity of the joint fiber norm
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. `knorm_eq_jnorm` (FastJointNorm.lean) three times, `toState_mul` (Pending/ToStateMul.lean), `jnorm_mul_le hT`. -/
/-- On a lower set of fast indices the joint fiber norm is submultiplicative. -/
theorem knorm_mul_le {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w r : ℝ≥0) (s t : FastSeries (n + 1)) :
    knorm T w r (s * t) ≤ knorm T w r s * knorm T w r t := by
  simpa only [knorm_eq_jnorm, toState_mul] using
    (jnorm_mul_le hT w r (toState s) (toState t))

end Hilbert16.MixedLayers
