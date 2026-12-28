import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallNormalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:737–746`.

The numerator min(1,1/D) is at most1. The denominator32*(1+K) is at least32 because K=1+sum absolute slopes is nonnegative. Divide by this positive denominator. Constants: the already-fixed rho; no shrinking of the coefficient room. -/
theorem mixedSmall_ratioRadius_le_one (S : MixedSpec) : mixedSmallRatioRadius S ≤ 1 := by
  unfold mixedSmallRatioRadius
  have hK : 0 ≤ mixedMassSlopeConstant S := by
    unfold mixedMassSlopeConstant
    positivity
  have hden : 0 < 32 * (1 + mixedMassSlopeConstant S) := by
    positivity
  apply (div_le_iff₀ hden).2
  have hnum : min 1 (1 / (mixedRateDenominator S : ℝ)) ≤ 1 := min_le_left _ _
  nlinarith

end Hilbert16.MixedLayers
