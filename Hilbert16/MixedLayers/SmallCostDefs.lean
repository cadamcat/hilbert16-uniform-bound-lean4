import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallResidueDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
/-! # Cost geometry at zero limiting slope -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- A common denominator for the original rational rate lists, including their slopes.
The homogeneous generator has integral slope and needs no extra factor.
Source: `08-mixed.tex:349–358,536–553`. -/
def mixedRateDenominator (S : MixedSpec) : ℕ :=
  (∏ j, (S.left.intercept j).den * (S.left.slope j).den) *
    ∏ j, (S.right.intercept j).den * (S.right.slope j).den

/-- A uniform absolute slope bound per unit of tree mass.
Source: `08-mixed.tex:306–325,349–358`. -/
def mixedMassSlopeConstant (S : MixedSpec) : ℝ :=
  1 + (∑ j, |(S.left.slope j : ℝ)|) + ∑ j, |(S.right.slope j : ℝ)|

/-- Negative slopes are paid by generators with positive intercept; generators of zero intercept
have positive slope. Source: `08-mixed.tex:349–358,544–548`. -/
def mixedNegativeSlopeConstant (S : MixedSpec) : ℝ :=
  1 + (∑ j, if 0 < S.left.intercept j then max 0 (-(S.left.slope j : ℝ) / (S.left.intercept j : ℝ)) else 0) +
    ∑ j, if 0 < S.right.intercept j then max 0 (-(S.right.slope j : ℝ) / (S.right.intercept j : ℝ)) else 0

/-- A ratio radius before its division by one plus the tree mass.
Source: `08-mixed.tex:737–746`. -/
def mixedSmallRatioRadius (S : MixedSpec) : ℝ :=
  min 1 (1 / (mixedRateDenominator S : ℝ)) / (32 * (1 + mixedMassSlopeConstant S))

/-- Limiting-rate facts for small slopes, allowing genuine slow generators.
Source: `08-mixed.tex:3–65,349–358`. -/
structure MixedSmallRateData (S : MixedSpec) : Prop where
  /-- Source: `08-mixed.tex:349–358`. -/
  left_nonnegative : ∀ j, 0 ≤ (S.left.intercept j : ℝ)
  /-- Source: `08-mixed.tex:349–358`. -/
  right_nonnegative : ∀ j, 0 ≤ (S.right.intercept j : ℝ)
  /-- Source: `08-mixed.tex:3–39,349–358`. -/
  left_zero_slope : ∀ j, S.left.intercept j = 0 → 0 < S.left.slope j
  /-- Source: `08-mixed.tex:3–39,349–358`. -/
  right_zero_slope : ∀ j, S.right.intercept j = 0 → 0 < S.right.slope j
  /-- Source: `08-mixed.tex:54–64,306–325`. -/
  left_fast : ∀ j ∈ S.left.fast, S.fastLower ≤ (S.left.intercept j : ℝ)
  /-- Source: `08-mixed.tex:54–64,306–325`. -/
  right_fast : ∀ j ∈ S.right.fast, S.fastLower ≤ (S.right.intercept j : ℝ)

/-- Fixed lattice and size control of the original gap costs.
Source: `08-mixed.tex:349–358,529–565,737–746`. -/
structure MixedSmallCostControl (S : MixedSpec) : Prop where
  /-- Source: `08-mixed.tex:349–358`. -/
  denominator_positive : 0 < mixedRateDenominator S
  /-- Source: `08-mixed.tex:349–358,536–553`. -/
  lattice : ∀ (T : OrderedMixedTree S) g,
    (∃ z : ℤ, (T.cost g).1 = (z : ℚ) / (mixedRateDenominator S : ℚ)) ∧
    (∃ z : ℤ, (T.cost g).2 = (z : ℚ) / (mixedRateDenominator S : ℚ))
  /-- Source: `08-mixed.tex:349–358`. -/
  mass_slope : ∀ (T : OrderedMixedTree S) g,
    |((T.cost g).2 : ℝ)| ≤ mixedMassSlopeConstant S * (T.mass : ℝ)
  /-- Source: `08-mixed.tex:349–358,544–548`. -/
  negative_slope : ∀ (T : OrderedMixedTree S) g,
    -(mixedNegativeSlopeConstant S * ((T.cost g).1 : ℝ)) ≤ ((T.cost g).2 : ℝ)
  /-- Source: `08-mixed.tex:349–358`. -/
  main_nonnegative : ∀ (T : OrderedMixedTree S) g, 0 ≤ mixedMainCost T.cost 0 g
  /-- Source: `08-mixed.tex:349–358,529–531`. -/
  main_pair : ∀ (T : OrderedMixedTree S) (g g' : Fin (T.eventCount + 1)),
    S.fastLower * |(g : ℝ) - (g' : ℝ)| ≤ mixedMainCost T.cost 0 g + mixedMainCost T.cost 0 g'
  /-- Source: `08-mixed.tex:349–358,536–553`. -/
  main_gap : ∀ (T : OrderedMixedTree S) (g g' : Fin (T.eventCount + 1)),
    (T.cost g).1 ≠ (T.cost g').1 →
    1 / (mixedRateDenominator S : ℝ) ≤ |((T.cost g).1 : ℝ) - ((T.cost g').1 : ℝ)|
  /-- Source: `08-mixed.tex:536–553`. -/
  slope_gap : ∀ (T : OrderedMixedTree S) (g g' : Fin (T.eventCount + 1)),
    (T.cost g).2 ≠ (T.cost g').2 →
    1 / (mixedRateDenominator S : ℝ) ≤ |((T.cost g).2 : ℝ) - ((T.cost g').2 : ℝ)|

/-- Holomorphic retained components on disks shrinking with tree mass. The product bound remains
explicit, ready for the sorted-cost factorial estimate.
Source: `08-mixed.tex:546–565,737–746`. -/
structure MixedSmallDiskControl (S : MixedSpec) : Prop where
  /-- Source: `08-mixed.tex:737–746`. -/
  radius_positive : 0 < mixedSmallRatioRadius S
  /-- Source: `08-mixed.tex:737–746`. -/
  denominator_margin : ∀ (T : OrderedMixedTree S) ν B,
    (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ h : ℂ,
    ‖h‖ ≤ 2 * mixedSmallRatioRadius S / (1 + (T.mass : ℝ)) →
    ∀ j ∉ mixedCollisionCluster T.cost 0 ν,
      1 / (2 * (mixedRateDenominator S : ℝ)) ≤
        ‖((mixedMainCost T.cost 0 j - ν : ℝ) : ℂ) + (((T.cost j).2 - B : ℚ) : ℂ) * h‖ ∧
      |mixedMainCost T.cost 0 j - ν| / 2 ≤
        ‖((mixedMainCost T.cost 0 j - ν : ℝ) : ℂ) + (((T.cost j).2 - B : ℚ) : ℂ) * h‖
  /-- Source: `08-mixed.tex:737–746`. -/
  disk_inside : ∀ (T : OrderedMixedTree S) ν B,
    (mixedSlopeGroup T.cost 0 ν B).Nonempty →
    Metric.closedBall (0 : ℂ) (2 * mixedSmallRatioRadius S / (1 + (T.mass : ℝ))) ⊆
      mixedSmallPoleRoom T.cost 0 ν B
  /-- Source: `08-mixed.tex:546–565`. -/
  outerJet_bound : ∀ (T : OrderedMixedTree S) ν B,
    (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ (u : ℕ) (h : ℂ),
    ‖h‖ ≤ 2 * mixedSmallRatioRadius S / (1 + (T.mass : ℝ)) →
    ‖mixedSmallOuterJet T.cost 0 ν B u h‖ ≤ ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ *
      (((T.eventCount + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ))) ^ u
  /-- Source: `08-mixed.tex:737–746`. -/
  component_analytic : ∀ (T : OrderedMixedTree S) ν B,
    (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ l k,
    AnalyticOnNhd ℂ (mixedSmallResidueComponent T.cost 0 ν B l k)
      (Metric.closedBall (0 : ℂ) (2 * mixedSmallRatioRadius S / (1 + (T.mass : ℝ))))

end Hilbert16.MixedLayers
