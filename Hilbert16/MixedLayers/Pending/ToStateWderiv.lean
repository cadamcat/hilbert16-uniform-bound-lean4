import Hilbert16.MixedLayers.FastSeries
/-!
# The fast derivation on joint series
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Coefficientwise (`PowerSeries.ext`, `MvPowerSeries.ext`, `toState`, `jser`,
`vwderiv`, `cf_wderiv`, `cf_ser`): both sides are `w κ * cf s (Fin.append κ (fun _ => m))`,
since `(fun i => Fin.append κ _ (Fin.castAdd 1 i)) = κ` (`Fin.append_left`). -/
/-- The front-weight derivation of a joint series is the coefficientwise derivation of
its state series. -/
theorem toState_wderiv {n : ℕ} (w : (Fin n → ℕ) → ℂ) (s : FastSeries (n + 1)) :
    toState (wderiv (frontWeight w) s) = vwderiv w (toState s) := by
  apply PowerSeries.ext
  intro m
  apply MvPowerSeries.ext
  intro d
  simp [toState, vwderiv, wderiv, frontWeight, jser, ser, cf,
    PowerSeries.coeff_mk, MvPowerSeries.coeff_apply, Fin.append_left]

end Hilbert16.MixedLayers
