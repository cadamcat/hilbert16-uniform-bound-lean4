import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.VcompChain
/-!
# Diagonal derivations of exponentials
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `scomp c ψ = vcomp f ψ` with `f = PowerSeries.mk fun j => C (c j)`. By
`wderiv_vcomp`: `vwderiv w f = 0` (each coefficient is `wderiv w (C a)`, which is `0` because
`w 0 = 0` from `hw 0 0` and `C a` is supported at `0`), and `vcomp 0 ψ = 0`; and
`PowerSeries.derivative f = f` since `C (1 / (j + 1)!) * (j + 1) = C (1 / j!)`
(`PowerSeries.coeff_derivative`, `Nat.factorial_succ`, `map_natCast`, `field_simp`). -/
/-- `Δ exp ψ = exp ψ · Δ ψ` for a fast series without constant term. -/
theorem wderiv_expSeries {n : ℕ} {w : (Fin n → ℕ) → ℂ} (hw : IsAddWeight w) {ψ : FastSeries n}
    (hψ : MvPowerSeries.constantCoeff ψ = 0) :
    wderiv w (scomp (fun j => 1 / (j.factorial : ℂ)) ψ) =
      scomp (fun j => 1 / (j.factorial : ℂ)) ψ * wderiv w ψ := by
  let f : StateSeries n := PowerSeries.mk fun j =>
    MvPowerSeries.C (1 / (j.factorial : ℂ))
  have hw0 : w 0 = 0 := by
    have h := (hw 0 0).symm
    have h' : w 0 + w 0 = w 0 + 0 := by simpa using h
    exact add_left_cancel h'
  have hwderivC (a : ℂ) : wderiv w (MvPowerSeries.C a) = 0 := by
    apply MvPowerSeries.ext
    intro d
    have hcoeff : cf (wderiv w (MvPowerSeries.C a)) (Finsupp.equivFunOnFinite d) = 0 := by
      rw [cf_wderiv]
      by_cases hd : d = 0
      · subst d
        have hμ : Finsupp.equivFunOnFinite (0 : Fin n →₀ ℕ) = (0 : Fin n → ℕ) := by
          funext i
          simp [Finsupp.equivFunOnFinite]
        rw [hμ, hw0]
        simp [cf, MvPowerSeries.coeff_C]
      · simp [cf, MvPowerSeries.coeff_C, hd]
    simpa [cf] using hcoeff
  have hvw : vwderiv w f = 0 := by
    apply PowerSeries.ext
    intro m
    simp only [vwderiv, PowerSeries.coeff_mk]
    exact hwderivC _
  have hderiv : PowerSeries.derivative f = f := by
    apply PowerSeries.ext
    intro j
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    rw [← Nat.cast_succ]
    rw [← map_natCast (MvPowerSeries.C : ℂ →+* FastSeries n) (j + 1),
      ← map_mul (MvPowerSeries.C : ℂ →+* FastSeries n)]
    apply congrArg (MvPowerSeries.C : ℂ → FastSeries n)
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp
  have hvcomp0 : vcomp (0 : StateSeries n) ψ = 0 := by
    apply MvPowerSeries.ext
    intro d
    rw [MvPowerSeries.coeff_apply]
    change (∑ m ∈ Finset.range (additiveFastDegree (⇑d) + 1),
      MvPowerSeries.coeff d (PowerSeries.coeff m (0 : StateSeries n) * ψ ^ m)) = 0
    apply Finset.sum_eq_zero
    intro m hm
    simp
  have hchain := wderiv_vcomp hw hψ f
  rw [hvw, hderiv, hvcomp0] at hchain
  simpa [f, scomp] using hchain

end Hilbert16.MixedLayers
