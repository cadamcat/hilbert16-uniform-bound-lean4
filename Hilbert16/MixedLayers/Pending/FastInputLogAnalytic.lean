import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.FastBaseOpen
import Hilbert16.MixedLayers.Pending.FastInputCoeffAnalytic
import Hilbert16.MixedLayers.Pending.StateSeriesAnalytic
/-!
# Analytic dependence of the input logarithm
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Apply `analyticOnNhd_tsum_mul_pow` with `U = fastBaseDomain S N (4 ϱ)`
(open, `fastBaseDomain_isOpen`), `h m x = fastInputCoeff S x.1 x.2.2 μ m` (analytic by
`fastInputCoeff_analytic`, `4 ϱ ≤ S.parameterRadius` from `R.parameter_inside` and
`R.parameter_positive`), `ρ = 8 R.stateRadius`, `K = R.inputMajorant μ`
(`R.input_coeff_bound`). The function `fastInputLog S μ` is literally the series
(`fastInputLog`, `y = (y.1, y.2)`). -/
/-- Below the input cutoff the input logarithm is jointly analytic on the
room times the doubled state disk. -/
theorem fastInputLog_analytic (S : MixedSpec) (h : S.damped = true) (R : FastChartRoom S)
    {N : ℕ} (μ : MixedFastIndex S) (hB : mixedChartRightCharge S μ < N) :
    AnalyticOnNhd ℂ (fastInputLog S μ)
      {y | y.1 ∈ fastBaseDomain S N (4 * R.parameterRadius) ∧ ‖y.2‖ < 8 * R.stateRadius} := by
  let U := fastBaseDomain S N (4 * R.parameterRadius)
  have hU : IsOpen U := by
    dsimp [U]
    exact fastBaseDomain_isOpen S N (4 * R.parameterRadius)
  have hρ : 0 < 8 * R.stateRadius := by
    exact mul_pos (by norm_num) R.state_positive
  have hparam : 4 * R.parameterRadius ≤ S.parameterRadius := by
    have hp := R.parameter_inside
    have hp' := R.parameter_positive
    linarith
  have hh : ∀ m, AnalyticOnNhd ℂ
      (fun x : MixedChartParameter S => fastInputCoeff S x.1 x.2.2 μ m) U := by
    intro m
    apply fastInputCoeff_analytic S h hparam μ m hB
  have hb : ∀ m, ∀ x ∈ U,
      ‖(fun x : MixedChartParameter S => fastInputCoeff S x.1 x.2.2 μ m) x‖ *
        (8 * R.stateRadius) ^ m ≤ R.inputMajorant μ := by
    intro m x hx
    exact R.input_coeff_bound N μ x m (by simpa [U] using hx) hB
  have hseries := analyticOnNhd_tsum_mul_pow hU hh hρ hb
  change AnalyticOnNhd ℂ
    (fun y : MixedChartParameter S × ℂ =>
      ∑' m, fastInputCoeff S y.1.1 y.1.2.2 μ m * y.2 ^ m)
    {y | y.1 ∈ fastBaseDomain S N (4 * R.parameterRadius) ∧
      ‖y.2‖ < 8 * R.stateRadius}
  simpa [U] using hseries

end Hilbert16.MixedLayers
