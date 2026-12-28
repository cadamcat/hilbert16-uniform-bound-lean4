import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.AnalyticCongr
import Hilbert16.MixedLayers.Pending.FastConstantEquation
import Hilbert16.MixedLayers.Pending.ProductCongr
import Hilbert16.MixedLayers.Weighted.Pending.FastChartUniversalInput
/-!
# The input constant of a fast chart library is universal

On the chart domain of a cutoff pair, the input constant of any compatible fast chart library is the
input-truncated universal input constant: the constant equation determines it, since its divisor
`Δ + c - β` is one of the pole-free values of the domain.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : MixedSpec}

/-- On the chart domain of a cutoff pair, the input constant of a fast chart library is the input-truncated
universal input constant. Source: `08-mixed.tex:857–864,1391–1400`. -/
theorem mixedFastChart_constant_eq_rightTrunc (h : S.damped = true) (Φ : MixedFastChartLibrary S)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) (μ : MixedFastIndex S) :
    (Φ.chart N M hN hM).inputConstant μ x = rightTrunc S N (fastConstant S) μ x := by
  by_cases hB : mixedChartRightCharge S μ < N
  · have hdivisor : (mixedChartImbalance S μ : ℂ) + x.1 - x.2.1 ≠ 0 := by
      have hpole := hx.2.2.2.2.1 μ (1 : ℤ) (by norm_num) (by simpa using hM)
      have hpole' : (mixedChartImbalance S μ : ℂ) + (x.1 - x.2.1) ≠ 0 := by
        simpa using hpole
      intro hz
      apply hpole'
      calc
        (mixedChartImbalance S μ : ℂ) + (x.1 - x.2.1) =
            (mixedChartImbalance S μ : ℂ) + x.1 - x.2.1 := by ring
        _ = 0 := hz
    have hv0 : ‖(0 : ℂ)‖ < 4 * Φ.stateRadius := by
      rw [norm_zero]
      linarith [Φ.state_positive]
    have hunit : ∀ ν : MixedFastIndex S, ν ≤ μ →
        mixedInputUnit (Φ.chart N M hN hM).inputLog x 0 ν =
          mixedInputUnit (rightTruncState S N (fastInputLog S)) x 0 ν := by
      intro ν _hνμ
      unfold mixedInputUnit
      exact mixedCoefficientAnalytic_congr _ (fun κ _ =>
        (mixedFastChart_input_eq_trunc h Φ hN hM x hx κ).1 0 hv0)
    have hproduct :
        mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν 0)
            (mixedInputUnit (Φ.chart N M hN hM).inputLog x 0) μ =
          mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν 0)
            (mixedInputUnit (rightTruncState S N (fastInputLog S)) x 0) μ :=
      mixedCoefficientProduct_congr (fun _ _ => rfl) hunit
    have hchart := (Φ.chart N M hN hM).constant_equation μ x hx hB
    have hfast := fastConstant_equation S h hM μ x hx hB
    have hmul : ((mixedChartImbalance S μ : ℂ) + x.1 - x.2.1) *
        (Φ.chart N M hN hM).inputConstant μ x =
          ((mixedChartImbalance S μ : ℂ) + x.1 - x.2.1) * rightTrunc S N (fastConstant S) μ x := by
      rw [hchart, hfast, hproduct]
    exact mul_left_cancel₀ hdivisor hmul
  · rw [(Φ.chart N M hN hM).constant_support μ x hB]
    simp [rightTrunc, hB]

end Hilbert16.MixedLayers
