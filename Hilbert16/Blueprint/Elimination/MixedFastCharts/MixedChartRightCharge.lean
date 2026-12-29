import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost

/-!
# `mixedChartRightCharge`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def mixedChartRightCharge (S : MixedSpec) (μ : MixedFastIndex S) : ℚ := mixedRightCost S false μ
