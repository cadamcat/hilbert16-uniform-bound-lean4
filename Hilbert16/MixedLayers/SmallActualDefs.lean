import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallResidueDefs
/-! # Regularized residue components on disks and transverse sectors -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Uniform finite residue orders at a fixed nonnegative main charge.
Source: `08-mixed.tex:529–538,691–705,737–753`. -/
structure MixedSmallResidueOrders (S : MixedSpec) : Prop where
  /-- Source: `08-mixed.tex:529–531`. -/
  cluster_card : ∀ ν : ℝ, 0 ≤ ν → ∀ T : OrderedMixedTree S,
    (mixedCollisionCluster T.cost 0 ν).card ≤ mixedSmallClusterBound S ν
  /-- Source: `08-mixed.tex:529–538,737–753`. -/
  power_le : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B l k,
    k < (mixedSlopeGroup T.cost 0 ν B).card - l →
    (mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k ≤
      mixedSmallInverseShift S ν
  /-- Source: `08-mixed.tex:529–538,737–753`. -/
  laurent_zero : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B l e,
    e < -(mixedSmallInverseShift S ν : ℤ) → mixedSeparatedCoefficient T.cost 0 ν B l e = 0
  /-- Source: `08-mixed.tex:529–538`. -/
  clock_zero : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B l,
    mixedSmallClusterBound S ν ≤ l →
    (∀ e, mixedSeparatedCoefficient T.cost 0 ν B l e = 0) ∧
      ∀ h, mixedSmallRetainedCoefficient T.cost 0 ν B l h = 0

/-- The finite negative ratio power is extracted before forming a regular Taylor polynomial.
Source: `08-mixed.tex:529–553,737–768`. -/
def mixedSmallRegularized (S : MixedSpec) (ν : ℝ) (T : OrderedMixedTree S) (B : ℚ)
    (l : ℕ) (h : ℂ) : ℂ :=
  ∑ k ∈ Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l),
    h ^ (mixedSmallInverseShift S ν -
      ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
      mixedSmallResidueComponent T.cost 0 ν B l k h

/-- An open transverse sector with bounded inverse ratio.
Source: `08-mixed.tex:724–746`. -/
def mixedSmallTransverse : Set ℂ := {h | ‖h‖ < 1 ∧ ‖h‖ / 2 < |h.im|}

/-- The half-main-gap lower bound, separated from any choice of ratio disk or sector.
Source: `08-mixed.tex:536–553,724–746`. -/
def MixedSmallHalfGap {S : MixedSpec} (T : OrderedMixedTree S) (ν : ℝ) (B : ℚ) (h : ℂ) : Prop :=
  ∀ j ∉ mixedCollisionCluster T.cost 0 ν,
    1 / (2 * (mixedRateDenominator S : ℝ)) ≤
      ‖((mixedMainCost T.cost 0 j - ν : ℝ) : ℂ) + (((T.cost j).2 - B : ℚ) : ℂ) * h‖ ∧
    |mixedMainCost T.cost 0 j - ν| / 2 ≤
      ‖((mixedMainCost T.cost 0 j - ν : ℝ) : ℂ) + (((T.cost j).2 - B : ℚ) : ℂ) * h‖

/-- A scalar bound before multiplication by the original analytic tree weight.
Source: `08-mixed.tex:529–565,737–753`. -/
def mixedSmallRegularizedBound (S : MixedSpec) (ν : ℝ) (T : OrderedMixedTree S) : ℝ :=
  (mixedSmallClusterBound S ν : ℝ) * (mixedSmallComponentPrefactor S ν *
    (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)))

/-- Actual scalar components, their shrinking disks and their unchanged formal coefficients.
Source: `08-mixed.tex:529–565,724–768`. -/
structure MixedSmallRegularComponents (S : MixedSpec) : Prop where
  /-- Source: `08-mixed.tex:529–538`. -/
  orders : MixedSmallResidueOrders S
  /-- Source: `08-mixed.tex:529–553`. -/
  retained : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B l h, h ≠ 0 →
    mixedSmallRegularized S ν T B l h = h ^ mixedSmallInverseShift S ν *
      mixedSmallRetainedCoefficient T.cost 0 ν B l h
  /-- Source: `08-mixed.tex:737–753`. -/
  coefficient : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B l q,
    iteratedDeriv q (mixedSmallRegularized S ν T B l) 0 / (q.factorial : ℂ) =
      mixedSeparatedCoefficient T.cost 0 ν B l ((q : ℤ) - (mixedSmallInverseShift S ν : ℤ))
  /-- Source: `08-mixed.tex:536–553,737–746`. -/
  analytic : ∀ ν (T : OrderedMixedTree S) B l,
    AnalyticOnNhd ℂ (mixedSmallRegularized S ν T B l) (mixedSmallPoleRoom T.cost 0 ν B)
  /-- Source: `08-mixed.tex:737–746`. -/
  disk_bound : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B l h,
    ‖h‖ ≤ mixedSmallRatioRadius S / (1 + (T.mass : ℝ)) →
    ‖mixedSmallRegularized S ν T B l h‖ ≤ mixedSmallRegularizedBound S ν T
  /-- Source: `08-mixed.tex:724–746`. -/
  cone_open : IsOpen mixedSmallTransverse
  /-- Source: `08-mixed.tex:724–746`. -/
  cone_margin : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B,
    (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ h ∈ mixedSmallTransverse,
    h ∈ mixedSmallPoleRoom T.cost 0 ν B ∧ MixedSmallHalfGap T ν B h
  /-- Source: `08-mixed.tex:724–746`. -/
  cone_bound : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B l h,
    h ∈ mixedSmallTransverse →
    ‖mixedSmallRegularized S ν T B l h‖ ≤ mixedSmallRegularizedBound S ν T

end Hilbert16.MixedLayers
