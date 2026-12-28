import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.NormalizedPowerShift
import Hilbert16.MixedLayers.Pending.PolynomialGeometricLoss
import Hilbert16.MixedLayers.Pending.ReciprocalJetDerivative
import Hilbert16.MixedLayers.Pending.ReciprocalJetNorm
import Hilbert16.MixedLayers.Pending.SmallInnerJetBound
import Hilbert16.MixedLayers.Pending.SmallMarginComponent
import Hilbert16.MixedLayers.Pending.SmallMarginProduct
import Hilbert16.MixedLayers.Pending.SmallRatioRadiusOne
import Hilbert16.MixedLayers.Pending.SmallRegularizedAnalytic
import Hilbert16.MixedLayers.Pending.SmallRegularizedCoefficient
import Hilbert16.MixedLayers.Pending.SmallRegularizedNorm
import Hilbert16.MixedLayers.Pending.SmallRegularizedRetained
import Hilbert16.MixedLayers.Pending.SmallResidueOrders
import Hilbert16.MixedLayers.Pending.SmallTransverseMargin
import Hilbert16.MixedLayers.Pending.TransverseAffine
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallCoefficientBounds
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallResidueDefs
/-! # Actual regularized components and their formal coefficients -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- The same regularized residues have shrinking analytic disks and uniform transverse-sector bounds.
Source: `08-mixed.tex:529–565,724–768`. -/
theorem mixedSmallRegularComponents {S : MixedSpec} (R : MixedSmallResidueCalculus)
    (J : MixedSmallCostControl S) (P : MixedSmallDiskControl S) (Z : MixedSmallCoefficientBounds S) :
    MixedSmallRegularComponents S := by
  have O := mixedSmall_residue_orders J
  have htrans := mixedSmall_transverse_spec
  have hmargin := mixedSmall_transverse_margin J htrans.2
  have houter : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B h,
      MixedSmallHalfGap T ν B h →
      ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ ≤ mixedSmallOuterPrefactor S ν *
        (mixedSmallProductBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) :=
    fun ν hν T B h hh => mixedSmall_outer_product_of_halfGap explicitSortedProductCalculus J ν hν T B h hh
  have hinner : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B,
      (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ k : ℕ, k ≤ mixedSmallClusterBound S ν →
      ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 / (k.factorial : ℂ)‖ ≤
        mixedSmallInnerPrefactor S ν := by
    intro ν hν T B hg k hk
    exact mixedSmall_inner_jet_bound J
      (fun r U d hd q => reciprocalProductJet_eq_iteratedDeriv U d hd q)
      (fun r U d q => norm_reciprocalProductJet_le U d q) ν hν T B hg k hk
  have hcomponent := mixedSmall_component_of_halfGap R J houter hinner polynomial_loss_le_geometric
  refine
    { orders := O
      retained := mixedSmall_regularized_eq_retained O
      coefficient := mixedSmall_regularized_coefficient R O normalized_iteratedDeriv_mul_pow_zero
      analytic := mixedSmall_regularized_analytic R
      disk_bound := ?_
      cone_open := htrans.1
      cone_margin := hmargin
      cone_bound := ?_ }
  · intro ν hν T B l h hh
    have hfrac : mixedSmallRatioRadius S / (1 + (T.mass : ℝ)) ≤ mixedSmallRatioRadius S :=
      div_le_self P.radius_positive.le (by have := Nat.cast_nonneg (α := ℝ) T.mass; linarith)
    have hh1 : ‖h‖ ≤ 1 := hh.trans (hfrac.trans (mixedSmall_ratioRadius_le_one S))
    apply mixedSmall_regularized_norm_bound O ν hν T B l h hh1 (Z.prefactor_positive ν).le
    intro k hk
    have hg : (mixedSlopeGroup T.cost 0 ν B).Nonempty := Finset.card_pos.mp (by omega)
    apply Z.component_bound ν hν T B l k hg hk h
    exact hh.trans (div_le_div_of_nonneg_right (by linarith [P.radius_positive]) (by positivity))
  · intro ν hν T B l h hh
    apply mixedSmall_regularized_norm_bound O ν hν T B l h hh.1.le (Z.prefactor_positive ν).le
    intro k hk
    have hg : (mixedSlopeGroup T.cost 0 ν B).Nonempty := Finset.card_pos.mp (by omega)
    exact hcomponent ν hν T B l k hg hk h (hmargin ν hν T B hg h hh).2

end Hilbert16.MixedLayers
