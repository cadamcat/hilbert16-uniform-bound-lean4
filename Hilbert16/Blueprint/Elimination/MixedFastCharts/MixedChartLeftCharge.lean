import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedChartLeftCharge`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def mixedChartLeftCharge (S : MixedSpec) (μ : MixedFastIndex S) : ℚ := mixedLeftCost S false μ
