import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
/-!
# Norm of one
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. `MvPowerSeries.coeff_one`: only `d = 0` contributes, with weight `w ^ 0 = 1`; `tsum_ite_eq`/`ENNReal.tsum_le_tsum` against the single term. -/
/-- The norm of `1` is at most one. -/
theorem snorm_one_le (T : Set (Fin n → ℕ)) (w : ℝ≥0) : snorm T w (1 : FastSeries n) ≤ 1 := by
  classical
  unfold snorm
  refine (tsum_eq_single (0 : Fin n →₀ ℕ) ?_).trans_le ?_
  · intro d hd
    simp [MvPowerSeries.coeff_one, expWeight, hd]
  · by_cases h0 : (0 : Fin n → ℕ) ∈ T
    · simp [MvPowerSeries.coeff_one, expWeight, additiveFastDegree, h0]
    · simp [MvPowerSeries.coeff_one, expWeight, h0]

end Hilbert16.MixedLayers
