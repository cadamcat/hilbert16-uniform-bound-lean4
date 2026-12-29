import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance

/-!
# `mixedChartPoleFree`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def mixedChartPoleFree (S : MixedSpec) (M : ℕ) (c β : ℂ) : Prop :=
  ∀ μ : MixedFastIndex S, ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ M →
    (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - β) ≠ 0
