import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.VcompTrunc
/-!
# State substitution: vcomp_add
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n : ℕ}

/- Proof sketch. coefficientwise: `MvPowerSeries.coeff_apply`, `map_add`, `add_mul`, `Finset.sum_add_distrib` (no hypothesis on φ needed). -/
theorem vcomp_add (f g : StateSeries n) (φ : FastSeries n) :
    vcomp (f + g) φ = vcomp f φ + vcomp g φ := by
  ext d
  simp [MvPowerSeries.coeff_apply, vcomp, map_add, add_mul, Finset.sum_add_distrib]

end Hilbert16.MixedLayers
