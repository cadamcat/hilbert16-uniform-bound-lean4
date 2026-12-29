import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost

/-!
# `mixedChartLeftCharge`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def mixedChartLeftCharge (S : MixedSpec) (μ : MixedFastIndex S) : ℚ := mixedLeftCost S false μ
