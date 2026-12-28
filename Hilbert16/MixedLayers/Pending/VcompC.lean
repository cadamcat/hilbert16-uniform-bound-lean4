import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.VcompTrunc
/-!
# State substitution: vcomp_C
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n : ℕ}

/- Proof sketch. only `m = 0` contributes (`PowerSeries.coeff_C`); `φ ^ 0 = 1`. -/
theorem vcomp_C (a : FastSeries n) (φ : FastSeries n) :
    vcomp (PowerSeries.C a) φ = a := by
  ext d
  change
    (∑ m ∈ Finset.range (additiveFastDegree (⇑d) + 1),
      MvPowerSeries.coeff d (PowerSeries.coeff m (PowerSeries.C a) * φ ^ m)) = a d
  rw [Finset.sum_eq_single 0]
  · simp [MvPowerSeries.coeff_apply]
  · intro m hm hm0
    simp [PowerSeries.coeff_C, hm0]
  · simp

end Hilbert16.MixedLayers
