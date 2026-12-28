import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:529–553`.

Expand the two finite sums. O.power_le justifies each exponent difference. For nonzero h, h^(s-p)=h^s*(h inverse)^p follows by multiplying by h^p, then distribute the common factor over the finite sum.
Constants: same actual retained coefficient, no ratio-domain assumption besides h nonzero. -/
theorem mixedSmall_regularized_eq_retained {S : MixedSpec} (O : MixedSmallResidueOrders S) :
    ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B l h, h ≠ 0 →
    mixedSmallRegularized S ν T B l h = h ^ mixedSmallInverseShift S ν *
      mixedSmallRetainedCoefficient T.cost 0 ν B l h := by
  intro ν hν T B l h hh
  unfold mixedSmallRegularized mixedSmallRetainedCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < (mixedSlopeGroup T.cost 0 ν B).card - l := Finset.mem_range.mp hk
  have hpower := O.power_le ν hν T B l k hk'
  rw [pow_sub₀ h hh hpower, inv_pow]
  exact mul_assoc _ _ _

end Hilbert16.MixedLayers
