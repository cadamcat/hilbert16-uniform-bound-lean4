import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.AnalyticCongr
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.FastFiberStage
import Hilbert16.MixedLayers.Pending.FiberCompositionCongr
import Hilbert16.MixedLayers.Pending.ProductCongr
/-!
# The reduced fibers as quotients
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Unfold `leftTrunc` (`hA`), `fastReducedFiber`, `fastReducedStep`. The numerator
only reads indices `κ ≤ ν`, all below the output cutoff (`mixedChartCharge_mono`), so the
truncations can be inserted: `mixedCoefficientProduct_congr`, `mixedCoefficientAnalytic_congr`
(with `fastFiber_one` and `leftTrunc_of_lt`), and `mixedFiberComposition_congr` (graph:
`leftTrunc_of_lt`; fibers of order `1 ≤ l ≤ m`: for `l < m`, `fastFiberStage S (m - 1) l =
fastFiber S l` by `fastFiberStage_eq`, then `leftTrunc_of_lt`; for `l = m` both are `0`). No
domain hypothesis is needed: the quotient is the literal definition. -/
/-- Below the output cutoff a reduced fiber is its numerator divided by its divisor. -/
theorem fastReducedFiber_eq_div (S : MixedSpec) (h : S.damped = true) {N m : ℕ} (hm : 2 ≤ m)
    (ν : MixedFastIndex S) (y : MixedChartParameter S) (hA : mixedChartLeftCharge S ν < N) :
    leftTrunc S N (fastReducedFiber S m) ν y =
      mixedCoefficientProduct (fun ν' => mixedCoefficientAnalytic (fun z => z⁻¹)
          (fun κ => leftTrunc S N (fastFiber S 1) κ y) ν')
        (fun ν' => mixedFiberComposition S (mixedChartField S y.2.2)
          (fun κ => leftTrunc S N (fastGraph S) κ y)
          (fun l κ => if l < m then leftTrunc S N (fastFiber S l) κ y else 0) m ν') ν /
    ((mixedChartImbalance S ν : ℂ) - ((m : ℂ) - 1) * (y.1 - y.2.1)) := by
  have hidx : ∀ κ : MixedFastIndex S, κ ≤ ν → mixedChartLeftCharge S κ < N := by
    intro κ hκ
    exact lt_of_le_of_lt (mixedChartCharge_mono S h hκ).1 hA
  rw [leftTrunc_of_lt hA]
  unfold fastReducedFiber fastReducedStep
  apply congrArg (fun z : ℂ => z /
    ((mixedChartImbalance S ν : ℂ) - ((m : ℂ) - 1) * (y.1 - y.2.1)))
  apply mixedCoefficientProduct_congr
  · intro ν' hν'
    apply mixedCoefficientAnalytic_congr
    intro κ hκ
    rw [← fastFiber_one]
    exact (congrFun (leftTrunc_of_lt (hidx κ (le_trans hκ hν'))) y).symm
  · intro ν' hν'
    apply mixedFiberComposition_congr
    · intro κ hκ j
      rfl
    · intro κ hκ
      exact (congrFun (leftTrunc_of_lt (hidx κ (le_trans hκ hν'))) y).symm
    · intro k hk1 hkm κ hκ
      by_cases hk : k < m
      · simp only [if_pos hk]
        rw [fastFiberStage_eq S (by omega)]
        exact (congrFun (leftTrunc_of_lt (hidx κ (le_trans hκ hν'))) y).symm
      · simp [hk]

end Hilbert16.MixedLayers
