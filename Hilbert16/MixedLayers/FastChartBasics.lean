import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartStateArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
/-!
# Elementary facts about the universal chart arrays
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : MixedSpec}

theorem FastChartRoom.four_parameter_le (R : FastChartRoom S) :
    4 * R.parameterRadius ≤ S.parameterRadius := by
  have := R.parameter_inside
  have := R.parameter_positive
  linarith

theorem leftTrunc_of_lt {N : ℕ} {F : MixedChartArray S} {μ : MixedFastIndex S}
    (hA : mixedChartLeftCharge S μ < N) : leftTrunc S N F μ = F μ := by
  funext x
  simp [leftTrunc, hA]

theorem leftTrunc_of_not_lt {N : ℕ} {F : MixedChartArray S} {μ : MixedFastIndex S}
    (hA : ¬ mixedChartLeftCharge S μ < N) : leftTrunc S N F μ = fun _ => 0 := by
  funext x
  simp [leftTrunc, hA]

theorem rightTrunc_of_lt {N : ℕ} {F : MixedChartArray S} {μ : MixedFastIndex S}
    (hB : mixedChartRightCharge S μ < N) : rightTrunc S N F μ = F μ := by
  funext x
  simp [rightTrunc, hB]

theorem rightTrunc_of_not_lt {N : ℕ} {F : MixedChartArray S} {μ : MixedFastIndex S}
    (hB : ¬ mixedChartRightCharge S μ < N) : rightTrunc S N F μ = fun _ => 0 := by
  funext x
  simp [rightTrunc, hB]

theorem rightTruncState_of_lt {N : ℕ} {H : MixedChartStateArray S} {μ : MixedFastIndex S}
    (hB : mixedChartRightCharge S μ < N) : rightTruncState S N H μ = H μ := by
  funext y
  simp [rightTruncState, hB]

theorem rightTruncState_of_not_lt {N : ℕ} {H : MixedChartStateArray S} {μ : MixedFastIndex S}
    (hB : ¬ mixedChartRightCharge S μ < N) : rightTruncState S N H μ = fun _ => 0 := by
  funext y
  simp [rightTruncState, hB]

theorem fastGraph_zero (x : MixedChartParameter S) : fastGraph S 0 x = 0 := by
  simp [fastGraph, fastGraphCoeff, triangularFix, Function.iterate_succ_apply', fastGraphStep]

theorem fastInputCoeff_zero (c : ℂ) (η : ComplexSpace S.ordinaryDimension) (m : ℕ) :
    fastInputCoeff S c η 0 m = 0 := by
  simp [fastInputCoeff, triangularFix, Function.iterate_succ_apply', fastInputStep]

theorem fastInputCoeff_balanced_zero (c : ℂ) (η : ComplexSpace S.ordinaryDimension)
    {μ : MixedFastIndex S} (hbal : mixedChartImbalance S μ = 0) :
    fastInputCoeff S c η μ 0 = 0 := by
  simp [fastInputCoeff, triangularFix, Function.iterate_succ_apply', fastInputStep, hbal]

theorem fastInputLog_at_zero (μ : MixedFastIndex S) (x : MixedChartParameter S) :
    fastInputLog S μ (x, 0) = fastInputCoeff S x.1 x.2.2 μ 0 := by
  unfold fastInputLog
  rw [tsum_eq_single 0]
  · simp
  · intro m hm
    simp [zero_pow hm]

theorem fastFiber_one : fastFiber S 1 = fastFiberOne S := by
  simp [fastFiber, fastFiberStage]

theorem mixedChartImbalance_zero : mixedChartImbalance S 0 = 0 := by
  simp [mixedChartImbalance, mixedChartRightCharge, mixedChartLeftCharge, mixedRightCost,
    mixedLeftCost]

end Hilbert16.MixedLayers
