import Hilbert16.MixedLayers.FastJointNorm
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.KnormC
import Hilbert16.MixedLayers.Pending.KnormMul
/-!
# Powers in the joint fiber norm
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. Induction on `j`: `j = 0` is `knorm_C_le` with `a = 1` (`map_one`); `pow_succ` and `knorm_mul_le hT`, `mul_le_mul_right'`. -/
/-- On a lower set the joint fiber norm of a power is at most the power of the norm. -/
theorem knorm_pow_le {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w r : ℝ≥0) (s : FastSeries (n + 1))
    (j : ℕ) : knorm T w r (s ^ j) ≤ knorm T w r s ^ j := by
  induction j with
  | zero =>
      simpa using (knorm_C_le T w r (1 : ℂ))
  | succ j ih =>
      rw [pow_succ]
      calc
        knorm T w r (s ^ j * s) ≤ knorm T w r (s ^ j) * knorm T w r s :=
          knorm_mul_le hT w r (s ^ j) s
        _ ≤ (knorm T w r s ^ j) * knorm T w r s :=
          by gcongr
        _ = knorm T w r s ^ Nat.succ j := by rw [pow_succ]

end Hilbert16.MixedLayers
