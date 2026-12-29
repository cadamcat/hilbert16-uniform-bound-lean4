import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition

/-!
# `mixedDetuningSubstitution`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Finite Taylor substitution of the balanced series for the external
scalar. Numerical endpoint values are not used in this coefficient rule. -/
def mixedDetuningSubstitution (S : MixedSpec) (A β : MixedChartArray S)
    (x : MixedChartParameter S) (μ : MixedFastIndex S) : ℂ :=
  mixedStateComposition S (fun ν z => A ν (x.1, z, x.2.2)) (fun ν => β ν x) μ
