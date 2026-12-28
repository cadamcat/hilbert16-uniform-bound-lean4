import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.SnormMul
import Hilbert16.MixedLayers.Pending.SnormOne
/-!
# Norm of a power
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. Induction on `j`: `pow_zero` with `snorm_one_le` (Pending/SnormOne.lean), `pow_succ` with `snorm_mul_le` (Pending/SnormMul.lean) and `mul_le_mul_right'`. -/
/-- On a lower set the norm of a power is at most the power of the norm. -/
theorem snorm_pow_le {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w : ℝ≥0) (s : FastSeries n) (j : ℕ) :
    snorm T w (s ^ j) ≤ snorm T w s ^ j := by
  induction j with
  | zero =>
      simpa using snorm_one_le T w
  | succ j ih =>
      rw [pow_succ]
      calc
        snorm T w (s ^ j * s) ≤ snorm T w (s ^ j) * snorm T w s :=
          snorm_mul_le hT w (s ^ j) s
        _ ≤ (snorm T w s ^ j) * snorm T w s := by
          exact mul_le_mul_of_nonneg_right ih (by simp)
        _ = snorm T w s ^ (j + 1) := by rw [pow_succ]

end Hilbert16.MixedLayers
