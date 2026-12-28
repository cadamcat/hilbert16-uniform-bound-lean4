import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastSeries
/-!
# The imbalance is an additive weight
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Unfold `IsAddWeight`, `mixedChartImbalance`, `mixedChartRightCharge`,
`mixedChartLeftCharge`, `mixedRightCost`, `mixedLeftCost`: sums of rational multiples of the
coordinates; `Pi.add_apply`, `Nat.cast_add`, `mul_add`, `Finset.sum_add_distrib`; then push the
cast to `ℂ` (`Rat.cast_add`, `Rat.cast_sub`) and `ring`. -/
/-- The imbalance `B - A` is additive in the fast index. -/
theorem mixedChartImbalance_isAddWeight (S : MixedSpec) :
    IsAddWeight (fun μ : MixedFastIndex S => (mixedChartImbalance S μ : ℂ)) := by
  intro μ ν
  change (mixedChartImbalance S (μ + ν) : ℂ) =
    (mixedChartImbalance S μ : ℂ) + (mixedChartImbalance S ν : ℂ)
  have hq : mixedChartImbalance S (μ + ν) =
      mixedChartImbalance S μ + mixedChartImbalance S ν := by
    simp only [mixedChartImbalance, mixedChartRightCharge, mixedChartLeftCharge,
      mixedRightCost, mixedLeftCost]
    simp only [Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
    ring
  exact_mod_cast hq

end Hilbert16.MixedLayers
