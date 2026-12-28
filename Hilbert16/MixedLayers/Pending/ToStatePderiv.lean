import Hilbert16.MixedLayers.FastSeries
/-!
# The state derivative on joint series
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Coefficientwise: `MvPowerSeries.coeff_pderiv` at the joint index
`Fin.append κ (fun _ => m)` gives `cf s (Fin.append κ (fun _ => m + 1)) * (m + 1)` (the joint
index plus `single (Fin.last n) 1` is the index with state part `m + 1`: `Fin.append_left`,
`Fin.append_right`, `Finsupp.single_apply`); `PowerSeries.coeff_derivative` gives
`coeff (m + 1) (toState s) * (m + 1)`, and the scalar `(m + 1 : FastSeries n)` acts by
multiplication on coefficients (`map_natCast`, `MvPowerSeries.coeff_mul_C`). -/
/-- The last partial derivative of a joint series is the state derivative of its
state series. -/
theorem toState_pderiv {n : ℕ} (s : FastSeries (n + 1)) :
    toState (MvPowerSeries.pderiv (Fin.last n) s) = PowerSeries.derivative (toState s) := by
  ext m κ
  simp only [toState, jser, PowerSeries.coeff_mk, cf, MvPowerSeries.coeff_pderiv,
    PowerSeries.coeff_derivative]
  have hidx :
      Finsupp.equivFunOnFinite.symm (Fin.append κ (fun _ : Fin 1 => m)) +
          Finsupp.single (Fin.last n) 1 =
        Finsupp.equivFunOnFinite.symm (Fin.append κ (fun _ : Fin 1 => m + 1)) := by
    ext i
    induction i using Fin.lastCases with
    | cast i =>
        change Fin.append κ (fun _ : Fin 1 => m) (Fin.castAdd 1 i) +
            Finsupp.single (Fin.last n) 1 (Fin.castAdd 1 i) =
          Fin.append κ (fun _ : Fin 1 => m + 1) (Fin.castAdd 1 i)
        have hne : Fin.castAdd 1 i ≠ Fin.last n := by
          simpa only [Fin.castSucc] using Fin.castSucc_ne_last i
        simp [Fin.append_left, hne]
    | last =>
        have hi : Fin.natAdd n (0 : Fin 1) = Fin.last n := by ext; simp
        change Fin.append κ (fun _ : Fin 1 => m) (Fin.last n) +
            Finsupp.single (Fin.last n) 1 (Fin.last n) =
          Fin.append κ (fun _ : Fin 1 => m + 1) (Fin.last n)
        rw [← hi, Fin.append_right, Fin.append_right]
        simp
  have hlast :
      (Finsupp.equivFunOnFinite.symm (Fin.append κ (fun _ : Fin 1 => m))) (Fin.last n) = m := by
    have hi : Fin.natAdd n (0 : Fin 1) = Fin.last n := by ext; simp
    change Fin.append κ (fun _ : Fin 1 => m) (Fin.last n) = m
    rw [← hi, Fin.append_right]
  have hscalar : (↑m + 1 : FastSeries n) = MvPowerSeries.C ((m : ℂ) + 1) := by
    rw [← map_natCast (MvPowerSeries.C) m, ← map_one (MvPowerSeries.C), ← map_add]
  rw [hscalar, MvPowerSeries.coeff_mul_C]
  simp only [MvPowerSeries.coeff_apply, ser]
  rw [hidx, hlast]

end Hilbert16.MixedLayers
