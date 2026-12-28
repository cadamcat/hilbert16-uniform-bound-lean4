import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.MixedLayers.FastSeries
/-!
# State Taylor series of derivatives
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Coefficientwise (`PowerSeries.ext`, `coeff_mk`, `coeff_derivative`,
`MvPowerSeries.ext`): `iteratedDeriv j (deriv f) = iteratedDeriv (j + 1) f`
(`iteratedDeriv_succ'`), and `x / j! = (x / (j + 1)!) * (j + 1)`
(`Nat.factorial_succ`, `Nat.cast_mul`; `field_simp`). The scalar `(j + 1 : FastSeries n)` acts
coefficientwise (`MvPowerSeries.coeff_mul_natCast` or `map_natCast`). -/
/-- The state Taylor series of the derivatives is the derivative of the state
Taylor series. -/
theorem taylorSeries_deriv {n : ℕ} (F : (Fin n → ℕ) → ℂ → ℂ) :
    taylorSeries (fun κ v => deriv (F κ) v) = PowerSeries.derivative (taylorSeries F) := by
  apply PowerSeries.ext
  intro j
  apply MvPowerSeries.ext
  intro d
  simp only [taylorSeries, PowerSeries.coeff_mk, ser, MvPowerSeries.coeff_apply,
    PowerSeries.coeff_derivative]
  change MvPowerSeries.coeff d
      (ser fun κ => iteratedDeriv j (deriv (F κ)) 0 / (j.factorial : ℂ)) =
    MvPowerSeries.coeff d
      ((ser fun κ => iteratedDeriv (j + 1) (F κ) 0 / ((j + 1).factorial : ℂ)) *
        ((j : FastSeries n) + 1))
  rw [← Nat.cast_succ,
    ← map_natCast (MvPowerSeries.C : ℂ →+* FastSeries n) (j + 1),
    MvPowerSeries.coeff_mul_C]
  simp only [MvPowerSeries.coeff_apply, ser]
  rw [iteratedDeriv_succ']
  have hfac : ((j + 1).factorial : ℂ) = (j.factorial : ℂ) * (j + 1) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfac]
  field_simp
  push_cast
  ring

end Hilbert16.MixedLayers
