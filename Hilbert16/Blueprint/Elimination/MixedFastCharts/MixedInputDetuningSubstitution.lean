import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartStateArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputCoordinate
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedInputDetuningSubstitution`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def mixedInputDetuningSubstitution (S : MixedSpec) (H : MixedChartStateArray S)
    (f β : MixedChartArray S) (x : MixedChartParameter S) (v : ℂ)
    (μ : MixedFastIndex S) : ℂ :=
  mixedStateComposition S (fun ν z => mixedInputCoordinate H f (x.1, z, x.2.2) v ν)
    (fun ν => β ν x) μ
