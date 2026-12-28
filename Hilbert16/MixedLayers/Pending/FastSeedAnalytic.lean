import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.CompositionAnalytic
import Hilbert16.MixedLayers.Pending.FastBetaAnalytic
import Hilbert16.MixedLayers.Pending.FastGraphAnalytic
import Hilbert16.MixedLayers.Pending.FieldTaylorAnalytic
import Hilbert16.MixedLayers.Pending.OperationAnalytic
/-!
# Analytic dependence of the unnormalized linear fiber
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. For `ν ≤ μ` (so `A ν < N`, `mixedChartCharge_mono`): `fastLinearLog S x ν` is
`0` on balance and `(fastDerivComposition S x ν - fastBeta S ν x) / imb` otherwise. The
composition is analytic by `analyticOnNhd_mixedStateComposition`: the Taylor rows of
`deriv (mixedChartField S η κ)` are `iteratedDeriv (j + 1) (mixedChartField S η κ) 0`
(`iteratedDeriv_succ'`), analytic by `mixedChartField_taylor_analytic`, and the graph
coefficients at `κ ≤ ν` are analytic (`fastGraph_analytic`). `fastBeta` is analytic
(`fastBeta_analytic`). Then `fastLinearSeed = mixedCoefficientAnalytic exp …` is analytic by
`analyticOnNhd_mixedCoefficientAnalytic` (replace coefficients above `μ` by `0` with
`mixedCoefficientAnalytic_congr`; derivatives of `exp` are `exp`). -/
/-- Below the output cutoff the unnormalized linear fiber is analytic on the room. -/
theorem fastLinearSeed_analytic (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (hρ : ρ ≤ S.parameterRadius) (μ : MixedFastIndex S) (hA : mixedChartLeftCharge S μ < N) :
    AnalyticOnNhd ℂ (fun x => fastLinearSeed S x μ) (fastBaseDomain S N ρ) := by
  let U := fastBaseDomain S N ρ
  have hη : AnalyticOnNhd ℂ (fun x : MixedChartParameter S => x.2.2) U := by
    have h₁ : AnalyticOnNhd ℂ
        (fun y : ℂ × ComplexSpace S.ordinaryDimension => y.2) Set.univ :=
      analyticOnNhd_snd
    have h₂ : AnalyticOnNhd ℂ
        (fun x : MixedChartParameter S => x.2) U := analyticOnNhd_snd
    simpa only [Function.comp_def] using
      (h₁.comp h₂ (fun _ _ => Set.mem_univ _))
  have hηmap (x : MixedChartParameter S) (hx : x ∈ U) :
      ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius := by
    exact lt_of_lt_of_le hx.2.2.2 hρ
  have hTaylor (κ : MixedFastIndex S) (j : ℕ) :
      AnalyticOnNhd ℂ
        (fun x : MixedChartParameter S =>
          iteratedDeriv (j + 1) (mixedChartField S x.2.2 κ) 0) U := by
    simpa only [Function.comp_def] using
      (mixedChartField_taylor_analytic S h κ (j + 1)).comp hη hηmap
  have hlog : ∀ ν, ν ≤ μ →
      AnalyticOnNhd ℂ (fun x => fastLinearLog S x ν) U := by
    intro ν hνμ
    by_cases hbal : mixedChartImbalance S ν = 0
    · simpa [fastLinearLog, hbal] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : MixedChartParameter S => (0 : ℂ)) U)
    · have hνA : mixedChartLeftCharge S ν < N :=
          lt_of_le_of_lt (mixedChartCharge_mono S h hνμ).1 hA
      have hderiv : AnalyticOnNhd ℂ
          (fun x => fastDerivComposition S x ν) U := by
        have hF : ∀ κ, κ ≤ ν → ∀ j,
            AnalyticOnNhd ℂ
              (fun x => iteratedDeriv j
                (fun v => deriv (mixedChartField S x.2.2 κ) v) 0) U := by
          intro κ hκν j
          simpa only [iteratedDeriv_succ'] using hTaylor κ j
        have hφ : ∀ κ, κ ≤ ν → AnalyticOnNhd ℂ
            (fun x => fastGraph S κ x) U := by
          intro κ hκν
          have hκA : mixedChartLeftCharge S κ < N :=
            lt_of_le_of_lt (mixedChartCharge_mono S h hκν).1 hνA
          exact fastGraph_analytic S h hρ κ hκA
        simpa [fastDerivComposition] using
          (analyticOnNhd_mixedStateComposition S hF hφ)
      have hbeta : AnalyticOnNhd ℂ (fun x => fastBeta S ν x) U :=
        fastBeta_analytic S h hρ ν hνA
      have hnum := hderiv.sub hbeta
      have hdiv : AnalyticOnNhd ℂ
          (fun x => (fastDerivComposition S x ν - fastBeta S ν x) /
            (mixedChartImbalance S ν : ℂ)) U := hnum.div_const
      simpa [fastLinearLog, hbal] using hdiv
  have hlog_zero : ∀ x : MixedChartParameter S,
      fastLinearLog S x (0 : MixedFastIndex S) = 0 := by
    intro x
    simp [fastLinearLog, mixedChartImbalance, mixedChartLeftCharge,
      mixedChartRightCharge, mixedLeftCost, mixedRightCost]
  have hexp : ∀ j, AnalyticOnNhd ℂ
      (fun x => iteratedDeriv j Complex.exp (fastLinearLog S x 0)) U := by
    intro j
    have hconst : (fun x : MixedChartParameter S =>
        iteratedDeriv j Complex.exp (fastLinearLog S x 0)) =
        fun _ => iteratedDeriv j Complex.exp 0 := by
      funext x
      rw [hlog_zero]
    rw [hconst]
    exact analyticOnNhd_const
  change AnalyticOnNhd ℂ
    (fun x => mixedCoefficientAnalytic Complex.exp
      (fun ν => fastLinearLog S x ν) μ) U
  exact analyticOnNhd_mixedCoefficientAnalytic Complex.exp hlog hexp

end Hilbert16.MixedLayers
