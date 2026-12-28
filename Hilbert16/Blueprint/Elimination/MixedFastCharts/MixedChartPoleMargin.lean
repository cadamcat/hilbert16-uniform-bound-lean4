import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedChartPoleMargin`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def mixedChartPoleMargin (S : MixedSpec) (M : ℕ) (x : MixedChartParameter S) (δ : ℝ) : Prop :=
  ∀ μ : MixedFastIndex S, ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ M →
    δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (x.1 - x.2.1)‖
