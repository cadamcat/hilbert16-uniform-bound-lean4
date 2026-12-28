import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.FastInputCoeffEquation
import Hilbert16.MixedLayers.Pending.JointProductSeries
/-!
# Series form of the input coefficient equation
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. At `μ` with `B μ < N`, rewrite the left side by `cf_wderiv`,
`MvPowerSeries.coeff_C_mul`, `cf_ser`, `PowerSeries.coeff_mk` as
`(imb μ - m x.1) * fastInputCoeff S x.1 x.2.2 μ m`, and apply `fastInputCoeff_equation`. On the
right, `fastBeta` is `cf (betaSer S x) μ`; `fastTaylor S x.2.2 μ (m + 1)` is
`cf (coeff (m + 1) (fieldSer S x.2.2)) μ` (`fieldSer`, `taylorSeries`, `coeff_mk`, `cf_ser`); the
product in `fastInputRhs` is `cf (coeff m (fieldSer * derivative (inputSer))) μ` by
`jointProduct_eq_cf`, once `jser` of the two joint arrays is identified with `fieldSer S x.2.2`
and `PowerSeries.derivative (inputSer S x)` (`jointFront`/`jointLast` of `Fin.append κ (fun _ => j)`
are `κ`, `j`: `Fin.append_left`, `Fin.append_right`; `PowerSeries.coeff_derivative`,
`MvPowerSeries.ext`, commutativity of the scalar factor). -/
/-- The input coefficients solve `(Δ - m c) h_m = δ_{m0} β - (m + 1) g_{m+1} - [g ∂_v H]_m`
in the input quotient. -/
theorem fastInput_series (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (x : MixedChartParameter S) (hx : x ∈ fastBaseDomain S N ρ) (m : ℕ) :
    AgreeOn (rightSet S N)
      (wderiv (imbW S) (PowerSeries.coeff m (inputSer S x)) -
        MvPowerSeries.C ((m : ℂ) * x.1) * PowerSeries.coeff m (inputSer S x))
      ((if m = 0 then betaSer S x else 0) -
        MvPowerSeries.C ((m : ℂ) + 1) * PowerSeries.coeff (m + 1) (fieldSer S x.2.2) -
        PowerSeries.coeff m (fieldSer S x.2.2 * PowerSeries.derivative (inputSer S x))) := by
  intro μ hμ
  have hB : mixedChartRightCharge S μ < N := by
    simpa [rightSet] using hμ
  have hInputCoeff :
      cf (PowerSeries.coeff m (inputSer S x)) μ =
        fastInputCoeff S x.1 x.2.2 μ m := by
    simp [inputSer, PowerSeries.coeff_mk, cf_ser]
  have hFieldCoeff (j : ℕ) :
      cf (PowerSeries.coeff j (fieldSer S x.2.2)) μ = fastTaylor S x.2.2 μ j := by
    simp [fieldSer, taylorSeries, PowerSeries.coeff_mk, cf_ser, fastTaylor]
  have hBetaCoeff :
      cf (if m = 0 then betaSer S x else 0) μ =
        (if m = 0 then fastBeta S μ x else 0) := by
    by_cases hm : m = 0
    · subst m
      simp [betaSer, cf_ser]
    · simp [hm, cf]
  have hFrontAppend (κ : MixedFastIndex S) (j : ℕ) :
      jointFront S (Fin.append κ (fun _ : Fin 1 => j)) = κ := by
    funext i
    exact Fin.append_left κ (fun _ : Fin 1 => j) i
  have hLastAppend (κ : MixedFastIndex S) (j : ℕ) :
      jointLast S (Fin.append κ (fun _ : Fin 1 => j)) = j := by
    have hindex : Fin.last (S.left.count + S.right.count) =
        Fin.natAdd (S.left.count + S.right.count) (0 : Fin 1) := by
      apply Fin.ext
      rfl
    rw [jointLast, hindex, Fin.append_right]
  let a : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℂ := fun ν =>
    fastTaylor S x.2.2 (jointFront S ν) (jointLast S ν)
  have hA : jser a = fieldSer S x.2.2 := by
    apply PowerSeries.ext
    intro j
    apply MvPowerSeries.ext
    intro d
    simp [a, jser, fieldSer, taylorSeries, fastTaylor, hFrontAppend, hLastAppend]
  let b : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℂ := fun ν =>
    ((jointLast S ν : ℂ) + 1) *
      fastInputCoeff S x.1 x.2.2 (jointFront S ν) (jointLast S ν + 1)
  have hBser : jser b = PowerSeries.derivative (inputSer S x) := by
    apply PowerSeries.ext
    intro j
    apply MvPowerSeries.ext
    intro d
    rw [PowerSeries.coeff_derivative]
    simp only [jser, PowerSeries.coeff_mk, b, hFrontAppend, hLastAppend,
      inputSer, PowerSeries.coeff_mk]
    have hcast :
        (↑(j + 1) : FastSeries (S.left.count + S.right.count)) =
          MvPowerSeries.C (↑(j + 1) : ℂ) := by
      exact (map_natCast (MvPowerSeries.C) (j + 1)).symm
    conv_rhs => rw [← Nat.cast_add_one]
    rw [hcast, MvPowerSeries.coeff_mul_C]
    simp only [MvPowerSeries.coeff_apply, ser]
    push_cast
    ring
  have hProduct :
      mixedCoefficientProduct a b (jointIndex S μ m) =
        cf (PowerSeries.coeff m
          (fieldSer S x.2.2 * PowerSeries.derivative (inputSer S x))) μ := by
    calc
      mixedCoefficientProduct a b (jointIndex S μ m) =
          mixedCoefficientProduct a b (Fin.append μ (fun _ : Fin 1 => m)) := rfl
      _ = cf (PowerSeries.coeff m (jser a * jser b)) μ :=
        jointProduct_eq_cf a b μ m
      _ = cf (PowerSeries.coeff m
          (fieldSer S x.2.2 * PowerSeries.derivative (inputSer S x))) μ := by
        rw [hA, hBser]
  have hC (c : ℂ) (s : FastSeries (S.left.count + S.right.count)) :
      cf (MvPowerSeries.C c * s) μ = c * cf s μ := by
    simp only [cf, MvPowerSeries.coeff_C_mul]
  have hLeft :
      cf (wderiv (imbW S) (PowerSeries.coeff m (inputSer S x)) -
        MvPowerSeries.C ((m : ℂ) * x.1) * PowerSeries.coeff m (inputSer S x)) μ =
      ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1) *
        fastInputCoeff S x.1 x.2.2 μ m := by
    calc
      _ = cf (wderiv (imbW S) (PowerSeries.coeff m (inputSer S x))) μ -
          cf (MvPowerSeries.C ((m : ℂ) * x.1) *
            PowerSeries.coeff m (inputSer S x)) μ := by
        simp only [cf, map_sub]
      _ = imbW S μ * cf (PowerSeries.coeff m (inputSer S x)) μ -
          ((m : ℂ) * x.1) * cf (PowerSeries.coeff m (inputSer S x)) μ := by
        rw [cf_wderiv, hC]
      _ = _ := by
        rw [hInputCoeff]
        simp [imbW]
        ring
  have hTaylorScalar :
      cf (MvPowerSeries.C ((m : ℂ) + 1) *
        PowerSeries.coeff (m + 1) (fieldSer S x.2.2)) μ =
          ((m : ℂ) + 1) * fastTaylor S x.2.2 μ (m + 1) := by
    calc
      _ = ((m : ℂ) + 1) *
          cf (PowerSeries.coeff (m + 1) (fieldSer S x.2.2)) μ := by
        exact hC _ _
      _ = _ := by rw [hFieldCoeff]
  have hRight :
      cf ((if m = 0 then betaSer S x else 0) -
        MvPowerSeries.C ((m : ℂ) + 1) *
          PowerSeries.coeff (m + 1) (fieldSer S x.2.2) -
        PowerSeries.coeff m (fieldSer S x.2.2 * PowerSeries.derivative (inputSer S x))) μ =
      (if m = 0 then fastBeta S μ x else 0) +
        fastInputRhs S x.2.2 (fastInputCoeff S x.1 x.2.2) μ m := by
    calc
      _ = cf (if m = 0 then betaSer S x else 0) μ -
          cf (MvPowerSeries.C ((m : ℂ) + 1) *
            PowerSeries.coeff (m + 1) (fieldSer S x.2.2)) μ -
          cf (PowerSeries.coeff m
            (fieldSer S x.2.2 * PowerSeries.derivative (inputSer S x))) μ := by
        simp only [cf, map_sub]
      _ = _ := by
        rw [hBetaCoeff, hTaylorScalar]
        simp only [fastInputRhs]
        rw [hProduct]
        ring
  exact hLeft.trans ((fastInputCoeff_equation S h μ x hx hB m).trans hRight.symm)

end Hilbert16.MixedLayers
