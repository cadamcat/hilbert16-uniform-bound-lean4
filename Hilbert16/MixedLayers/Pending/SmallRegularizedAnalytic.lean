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

/-- Source: `08-mixed.tex:536–553,737–746`.

Each summand is a nonnegative integral power of h times a regular residue component, analytic on R.room_open by R.component_analytic. Analyticity is preserved by the finite sum; empty slope groups give the zero function.
Constants: no support or sector hypothesis needed for this local analyticity. -/
theorem mixedSmall_regularized_analytic {S : MixedSpec} (R : MixedSmallResidueCalculus) : ∀ ν (T : OrderedMixedTree S) B l,
    AnalyticOnNhd ℂ (mixedSmallRegularized S ν T B l) (mixedSmallPoleRoom T.cost 0 ν B) := by
  intro ν T B l
  unfold mixedSmallRegularized
  have hsum : AnalyticOnNhd ℂ
      (∑ k ∈ Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l),
        fun h => h ^ (mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
          mixedSmallResidueComponent T.cost 0 ν B l k h)
      (mixedSmallPoleRoom T.cost 0 ν B) := by
    apply Finset.analyticOnNhd_sum
    intro k hk
    exact (analyticOnNhd_id.pow _).mul
      (R.component_analytic T.cost 0 ν B l k)
  simpa only [Finset.sum_fn] using hsum

end Hilbert16.MixedLayers
