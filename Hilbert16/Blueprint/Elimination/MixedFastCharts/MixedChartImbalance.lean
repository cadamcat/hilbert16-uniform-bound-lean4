import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge

/-!
# `mixedChartImbalance`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def mixedChartImbalance (S : MixedSpec) (μ : MixedFastIndex S) : ℚ :=
  mixedChartRightCharge S μ - mixedChartLeftCharge S μ
