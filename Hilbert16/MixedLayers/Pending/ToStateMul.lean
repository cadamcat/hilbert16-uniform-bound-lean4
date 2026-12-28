import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.JointProductSeries
import Hilbert16.MixedLayers.Pending.ProductSeries
/-!
# Joint series multiply as state series
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem ser_ext {n : ℕ} {s t : FastSeries n} (h : ∀ μ, cf s μ = cf t μ) : s = t := by
  ext d
  have := h (⇑d)
  simpa [cf, Finsupp.equivFunOnFinite_symm_coe] using this

private theorem ser_cf {n : ℕ} (s : FastSeries n) : ser (cf s) = s := by
  apply ser_ext
  intro μ
  rw [cf_ser]

/- Proof sketch. `PowerSeries.ext`, then `MvPowerSeries.ext` via `cf` at `κ` (write the index as
`equivFunOnFinite.symm`). The left coefficient is `cf (s * t) (Fin.append κ (fun _ => m))`
(`toState`, `jser`, `PowerSeries.coeff_mk`, `cf_ser`); by `mixedCoefficientProduct_eq_cf` (in
`n + 1` variables, with `a = cf s`, `b = cf t`, `ser (cf s) = s`) it is
`mixedCoefficientProduct (cf s) (cf t) (Fin.append κ _)`, which `jointProduct_eq_cf` turns into
the right coefficient. -/
/-- Viewing joint series as state series is multiplicative. -/
theorem toState_mul {n : ℕ} (s t : FastSeries (n + 1)) :
    toState (s * t) = toState s * toState t := by
  apply PowerSeries.ext
  intro m
  apply ser_ext
  intro κ
  rw [toState, jser, PowerSeries.coeff_mk, cf_ser]
  rw [← ser_cf s, ← ser_cf t, ← mixedCoefficientProduct_eq_cf]
  exact jointProduct_eq_cf (cf s) (cf t) κ m

end Hilbert16.MixedLayers
