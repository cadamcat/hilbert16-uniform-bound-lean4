import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastRoomGap
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.ImbalanceGap
import Hilbert16.MixedLayers.Pending.SnormLeCoeff
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators ENNReal NNReal

/-- Source: `08-mixed.tex:825–850,1084–1118`.

Use snorm_le_of_coeff_le. On balance the primitive coefficient is zero; off balance, cf_ser and the already proved imbalanceGap_le bound division by the nonzero rational weight. imbalanceGap_pos converts the real reciprocal to its NNReal expression. No new lattice argument is needed.
Constants: exact existing lattice-gap reciprocal; arbitrary index set and nonnegative fast radius. -/
theorem snorm_fastOffPrimitive_le (S : MixedSpec)
    (T : Set (MixedFastIndex S)) (w : ℝ≥0) (f : FastSeries (S.left.count + S.right.count)) :
    snorm T w (fastOffPrimitive S f) ≤
      (((imbalanceGap (mixedRoomData S)).toNNReal)⁻¹ : ℝ≥0) * snorm T w f := by
  have hγ := imbalanceGap_pos (mixedRoomData S)
  apply snorm_le_of_coeff_le
  intro μ hμ
  by_cases hbal : mixedChartImbalance S μ = 0
  · rw [fastOffPrimitive, cf_ser, if_pos hbal]
    rw [norm_zero]
    positivity
  · have hgap := imbalanceGap_le S hbal
    have hrecip :
        |(mixedChartImbalance S μ : ℝ)|⁻¹ ≤ (imbalanceGap (mixedRoomData S))⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hγ hgap
    calc
      ‖cf (fastOffPrimitive S f) μ‖ =
          ‖cf f μ‖ / |(mixedChartImbalance S μ : ℝ)| := by
            rw [fastOffPrimitive, cf_ser]
            simp only [if_neg hbal]
            rw [norm_div, imbW, Complex.norm_ratCast]
      _ = |(mixedChartImbalance S μ : ℝ)|⁻¹ * ‖cf f μ‖ := by ring
      _ ≤ (imbalanceGap (mixedRoomData S))⁻¹ * ‖cf f μ‖ :=
        mul_le_mul_of_nonneg_right hrecip (norm_nonneg _)
      _ = (((imbalanceGap (mixedRoomData S)).toNNReal)⁻¹ : ℝ≥0) * ‖cf f μ‖ := by
        rw [NNReal.coe_inv, Real.coe_toNNReal _ hγ.le]

end Hilbert16.MixedLayers
