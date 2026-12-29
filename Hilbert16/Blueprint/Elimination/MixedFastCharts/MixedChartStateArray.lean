import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex

/-!
# `MixedChartStateArray`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

abbrev MixedChartStateArray (S : MixedSpec) :=
  MixedFastIndex S → MixedChartParameter S × ℂ → ℂ
