import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.CompositionAnalytic
import Hilbert16.MixedLayers.Pending.FastBaseOpen
import Hilbert16.MixedLayers.Pending.FastGraphAnalytic
import Hilbert16.MixedLayers.Pending.FastInputLogAnalytic
import Hilbert16.MixedLayers.Pending.IteratedDerivSndAnalytic
import Hilbert16.MixedLayers.Pending.OperationAnalytic
/-!
# Analytic dependence of the input unit along the graph
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Apply `analyticOnNhd_mixedStateComposition` with
`F x κ v = mixedInputUnit (fastInputLog S) x v κ` and the graph coefficients (analytic for
`ν ≤ μ` by `fastGraph_analytic`, `A ν < N`). For `κ ≤ μ` (so `B κ < N`), the map
`(x, v) ↦ mixedInputUnit (fastInputLog S) x v κ = mixedCoefficientAnalytic exp
(fun ν => fastInputLog S ν (x, v)) κ` is analytic on the open set
`W = {y | y.1 ∈ fastBaseDomain S N (4 ϱ) ∧ ‖y.2‖ < 8 r}` (`fastInputLog_analytic` for `ν ≤ κ`,
`analyticOnNhd_mixedCoefficientAnalytic` after zeroing coefficients above `κ`), so
`analyticOnNhd_iteratedDeriv_snd` gives analyticity of its state Taylor coefficients on
`{x | (x, 0) ∈ W} ⊇ fastBaseDomain S N (4 ϱ)`. For `κ ≤ μ` not used, zero the rows first with
`mixedStateComposition_congr`. -/
/-- In the joint ring the input unit along the graph is analytic on the room. -/
theorem fastInputGraph_analytic (S : MixedSpec) (h : S.damped = true) (R : FastChartRoom S)
    {N : ℕ} (μ : MixedFastIndex S) (hA : mixedChartLeftCharge S μ < N)
    (hB : mixedChartRightCharge S μ < N) :
    AnalyticOnNhd ℂ (fun x => fastInputGraph S x μ)
      (fastBaseDomain S N (4 * R.parameterRadius)) := by
  let U := fastBaseDomain S N (4 * R.parameterRadius)
  let W : Set (MixedChartParameter S × ℂ) :=
    {y | y.1 ∈ U ∧ ‖y.2‖ < 8 * R.stateRadius}
  let F : MixedChartParameter S → MixedFastIndex S → ℂ → ℂ :=
    fun x κ v => mixedInputUnit (fastInputLog S) x v κ
  let φ : MixedChartParameter S → MixedFastIndex S → ℂ :=
    fun x ν => fastGraph S ν x
  have hρ : 4 * R.parameterRadius ≤ S.parameterRadius := by
    linarith [R.parameter_inside, R.parameter_positive]
  have hU : IsOpen U := fastBaseDomain_isOpen S N (4 * R.parameterRadius)
  have hW : IsOpen W := by
    change IsOpen (U ×ˢ {v : ℂ | ‖v‖ < 8 * R.stateRadius})
    exact hU.prod (isOpen_lt continuous_norm continuous_const)
  have hGraph : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (φ · ν) U := by
    intro ν hν
    have hνA : mixedChartLeftCharge S ν < N := by
      exact lt_of_le_of_lt (mixedChartCharge_mono S h hν).1 hA
    simpa [φ] using fastGraph_analytic S h hρ ν hνA
  have hInput : ∀ κ, κ ≤ μ → ∀ j,
      AnalyticOnNhd ℂ (fun x => iteratedDeriv j (F x κ) 0) U := by
    intro κ hκ j
    have hκB : mixedChartRightCharge S κ < N := by
      exact lt_of_le_of_lt (mixedChartCharge_mono S h hκ).2 hB
    have hJoint : AnalyticOnNhd ℂ (fun y : MixedChartParameter S × ℂ => F y.1 κ y.2) W := by
      change AnalyticOnNhd ℂ
        (fun y : MixedChartParameter S × ℂ => mixedInputUnit (fastInputLog S) y.1 y.2 κ) W
      unfold mixedInputUnit
      apply analyticOnNhd_mixedCoefficientAnalytic
      · intro ν hν
        exact fastInputLog_analytic S h R ν (lt_of_le_of_lt
          (mixedChartCharge_mono S h hν).2 hκB)
      · intro m
        have hexp : iteratedDeriv m Complex.exp = Complex.exp := by
          simpa using (iteratedDeriv_cexp_const_mul m (1 : ℂ))
        rw [hexp]
        have h0B : mixedChartRightCharge S 0 < N := by
          exact lt_of_le_of_lt (mixedChartCharge_mono S h
            (bot_le : (0 : MixedFastIndex S) ≤ κ)).2 hκB
        have ha0 : AnalyticOnNhd ℂ (fun y : MixedChartParameter S × ℂ => fastInputLog S 0 y) W := by
          exact fastInputLog_analytic S h R 0 h0B
        exact (analyticOnNhd_cexp (u := Set.univ)).comp ha0 (Set.mapsTo_univ _ _)
    have hTaylor := analyticOnNhd_iteratedDeriv_snd hW hJoint j
    apply hTaylor.mono
    intro x hx
    change x ∈ U ∧ ‖(0 : ℂ)‖ < 8 * R.stateRadius
    exact ⟨hx, by
      simpa using (mul_pos (by norm_num : (0 : ℝ) < 8) R.state_positive)⟩
  change AnalyticOnNhd ℂ
    (fun x => mixedStateComposition S (F x) (φ x) μ) U
  exact analyticOnNhd_mixedStateComposition S hInput hGraph

end Hilbert16.MixedLayers
