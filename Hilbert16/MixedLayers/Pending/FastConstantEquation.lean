import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartStateArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.AnalyticCongr
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.ProductCongr
/-!
# The restricted input constant solves its equation
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. The divisor `imb + c - β` is nonzero: it is the pole-free condition
`hx.2.2.2.2.1` with `l = 1` (`1 ≤ M`; `((1 : ℤ) : ℂ) = 1`, `one_mul`). With `hB`, `rightTrunc`
is the universal constant at `μ`, and `mul_div_cancel₀` reduces to equality of the two
products. Apply `mixedCoefficientProduct_congr` (first factors equal) and, for `ν ≤ μ`,
`mixedCoefficientAnalytic_congr` inside `mixedInputUnit`: for `κ ≤ ν ≤ μ`,
`B κ ≤ B μ < N` (`mixedChartCharge_mono`), so `rightTruncState` is the identity there. -/
/-- The restricted input constant solves
`(Δ + c - β_s) f = -g(X, Y, 0) Ψ(X, Y, 0)` below the input cutoff. -/
theorem fastConstant_equation (S : MixedSpec) (h : S.damped = true) {N M : ℕ} {ρ : ℝ}
    (hM : 1 ≤ M) (μ : MixedFastIndex S) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M ρ) (hB : mixedChartRightCharge S μ < N) :
    ((mixedChartImbalance S μ : ℂ) + x.1 - x.2.1) * rightTrunc S N (fastConstant S) μ x =
      -mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν 0)
        (mixedInputUnit (rightTruncState S N (fastInputLog S)) x 0) μ := by
  have hdivisor : (mixedChartImbalance S μ : ℂ) + x.1 - x.2.1 ≠ 0 := by
    have hpole := hx.2.2.2.2.1 μ (1 : ℤ) (by norm_num) (by simpa using hM)
    have hpole' : (mixedChartImbalance S μ : ℂ) + (x.1 - x.2.1) ≠ 0 := by
      simpa using hpole
    intro hz
    apply hpole'
    calc
      (mixedChartImbalance S μ : ℂ) + (x.1 - x.2.1) =
          (mixedChartImbalance S μ : ℂ) + x.1 - x.2.1 := by ring
      _ = 0 := hz
  have hunit (ν : MixedFastIndex S) (hνμ : ν ≤ μ) :
      mixedInputUnit (rightTruncState S N (fastInputLog S)) x 0 ν =
        mixedInputUnit (fastInputLog S) x 0 ν := by
    unfold mixedInputUnit
    apply mixedCoefficientAnalytic_congr
    intro κ hκν
    have hκμ : κ ≤ μ := le_trans hκν hνμ
    have hcharge := (mixedChartCharge_mono S h hκμ).2
    have hcutoff : mixedChartRightCharge S κ < N := lt_of_le_of_lt hcharge hB
    simp [rightTruncState, hcutoff]
  have hproduct :
      mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν 0)
        (fun ν => mixedInputUnit (rightTruncState S N (fastInputLog S)) x 0 ν) μ =
      mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν 0)
        (fun ν => mixedInputUnit (fastInputLog S) x 0 ν) μ := by
    apply mixedCoefficientProduct_congr
    · intro ν hνμ
      rfl
    · exact hunit
  simp only [rightTrunc, if_pos hB, fastConstant]
  rw [hproduct]
  exact mul_div_cancel₀ _ hdivisor

end Hilbert16.MixedLayers
