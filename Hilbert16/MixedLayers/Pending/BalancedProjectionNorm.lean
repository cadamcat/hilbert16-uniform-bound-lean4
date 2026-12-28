import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.SnormLeCoeff
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators ENNReal NNReal

/-- Source: `08-mixed.tex:825–850,1084–1118`.

Apply snorm_le_of_coeff_le with constant1. The balanced coefficient is unchanged and every other coefficient is zero. Simplify the resulting factor1.
Constants: norm contraction constant1; arbitrary index set and nonnegative fast radius. -/
theorem snorm_fastBalancedPart_le (S : MixedSpec)
    (T : Set (MixedFastIndex S)) (w : ℝ≥0) (f : FastSeries (S.left.count + S.right.count)) :
    snorm T w (fastBalancedPart S f) ≤ snorm T w f := by
  have h := snorm_le_of_coeff_le (T := T) (w := w) (K := 1)
    (s := fastBalancedPart S f) (t := f) ?_
  · simpa using h
  · intro μ hμ
    by_cases hbal : mixedChartImbalance S μ = 0
    · simp [fastBalancedPart, cf_ser, hbal]
    · simp [fastBalancedPart, cf_ser, hbal]

end Hilbert16.MixedLayers
