import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartStateArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedInputCoordinate`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- The input coordinate uses the external scalar in its constant equation,
then the actual integral of the constructed input derivative.
Source: `08-mixed.tex:857–864`. -/
def mixedInputCoordinate {S : MixedSpec} (H : MixedChartStateArray S) (f : MixedChartArray S)
    (x : MixedChartParameter S) (v : ℂ) (μ : MixedFastIndex S) : ℂ :=
  f μ x + v * ∫ s in (0 : ℝ)..1, mixedInputUnit H x (v * (s : ℂ)) μ
