import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.Weighted.Pending.GeometricMoments
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:306–325,562–565,742–753,1426–1491`.

The event base is2*max(1,8/fastLower), bounded by4*(1+4/fastLower) by the two max cases and fastLower_positive. For prefactor positivity every max is>=1, every factorial is positive, and the chosen moment scale is positive by geometric_moment_factorial_bound.choose_spec. Constants: the base is numerically explicit and directly comparable with the original G.majorizes factor; no room-size change. -/
theorem mixedSmall_coefficient_constants (S : MixedSpec) :
    1 ≤ mixedSmallResidueBase S ∧ mixedSmallResidueBase S ≤ 4 * (1 + 4 / S.fastLower) ∧
      ∀ ν, 0 < mixedSmallComponentPrefactor S ν := by
  constructor
  · unfold mixedSmallResidueBase mixedSmallProductBase pairProductBase
    have hmax : 1 ≤ max 1 (2 * 4 / S.fastLower) := le_max_left _ _
    nlinarith
  constructor
  · have hfast : 0 < S.fastLower := S.fastLower_positive
    unfold mixedSmallResidueBase mixedSmallProductBase pairProductBase
    have hdiv : 0 ≤ (4 : ℝ) / S.fastLower := div_nonneg (by norm_num) hfast.le
    have hleft : (1 : ℝ) ≤ 2 * (1 + 4 / S.fastLower) := by nlinarith
    have hright : 2 * 4 / S.fastLower ≤ 2 * (1 + 4 / S.fastLower) := by
      calc
        2 * 4 / S.fastLower = 2 * (4 / S.fastLower) := by ring
        _ ≤ 2 * (1 + 4 / S.fastLower) := by nlinarith
    have hmax : max 1 (2 * 4 / S.fastLower) ≤ 2 * (1 + 4 / S.fastLower) :=
      max_le hleft hright
    calc
      2 * max 1 (2 * 4 / S.fastLower) ≤
          2 * (2 * (1 + 4 / S.fastLower)) := by nlinarith
      _ = 4 * (1 + 4 / S.fastLower) := by ring
  · have hscale : 0 < mixedPolynomialMomentScale := by
      unfold mixedPolynomialMomentScale
      exact (geometric_moment_factorial_bound (1 / 2 : ℝ) (by norm_num) (by norm_num)).choose_spec.1
    intro ν
    unfold mixedSmallComponentPrefactor mixedSmallInnerPrefactor mixedSmallOuterPrefactor
      pairProductPrefactor mixedPolynomialLoss
    positivity

end Hilbert16.MixedLayers
