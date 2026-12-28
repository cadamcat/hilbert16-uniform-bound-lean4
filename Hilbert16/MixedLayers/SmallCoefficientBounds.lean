import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.FactorialProductCut
import Hilbert16.MixedLayers.Pending.PairSublevelCount
import Hilbert16.MixedLayers.Pending.PolynomialGeometricLoss
import Hilbert16.MixedLayers.Pending.ReciprocalJetDerivative
import Hilbert16.MixedLayers.Pending.ReciprocalJetNorm
import Hilbert16.MixedLayers.Pending.SmallBoundConstants
import Hilbert16.MixedLayers.Pending.SmallComponentCauchy
import Hilbert16.MixedLayers.Pending.SmallComponentFactorial
import Hilbert16.MixedLayers.Pending.SmallInnerJetBound
import Hilbert16.MixedLayers.Pending.SmallOuterProductBound
import Hilbert16.MixedLayers.Pending.SortedCostRank
import Hilbert16.MixedLayers.Pending.SortedFactorEnvelope
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallResidueDefs
/-! # Factorial bounds for retained scalar coefficients -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- The sorted-product estimate with the exact base `max(1,2 decay/lam)`.
Source: `08-mixed.tex:345–358,546–565`. -/
theorem explicitSortedProductCalculus : ExplicitSortedProductCalculus where
  bound := by
    intro lam decay N B hlam hdecay hN r ν f hν hpair hf hhigh hlow
    have hrank := pairLower_sorted_rank lam hlam ν hν
      (fun t ht => pairLower_sublevel_card lam hlam ν hpair t ht)
    obtain ⟨hglobal, hfactor⟩ := sorted_factor_envelope lam decay N B hlam hdecay hN
      r ν f (Tuple.sort ν) hrank hhigh hlow
    have hp := factorial_product_of_rank_bounds (pairProductLowCount lam N)
      (by unfold pairProductLowCount; omega) (max 1 (max B (decay / N)))
      (pairProductBase lam decay) (le_max_left _ _) (le_max_left _ _) r
      (fun j => f (Tuple.sort ν j)) (fun j => hf _) hglobal hfactor
    rw [Equiv.prod_comp (Tuple.sort ν) f] at hp
    simpa only [pairProductPrefactor] using hp

/-- Factorial and normalized inverse-ratio coefficient bounds on the shrinking tree disks.
Source: `08-mixed.tex:529–565,737–753`. -/
theorem mixedSmallCoefficientBounds {S : MixedSpec} (J : MixedSmallCostControl S)
    (P : MixedSmallDiskControl S) : MixedSmallCoefficientBounds S := by
  have houter : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B,
      (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ h : ℂ,
      ‖h‖ ≤ 2 * mixedSmallRatioRadius S / (1 + (T.mass : ℝ)) →
      ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ ≤ mixedSmallOuterPrefactor S ν *
        (mixedSmallProductBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) :=
    fun ν hν T B hg h hh => mixedSmall_outer_product_factorial_bound explicitSortedProductCalculus
      J P ν hν T B hg h hh
  have hinner : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B,
      (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ k : ℕ, k ≤ mixedSmallClusterBound S ν →
      ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 / (k.factorial : ℂ)‖ ≤
        mixedSmallInnerPrefactor S ν := by
    intro ν hν T B hg k hk
    exact mixedSmall_inner_jet_bound J
      (fun r U d hd q => reciprocalProductJet_eq_iteratedDeriv U d hd q)
      (fun r U d q => norm_reciprocalProductJet_le U d q) ν hν T B hg k hk
  have hc := mixedSmall_component_factorial_bound J P houter hinner polynomial_loss_le_geometric
  exact
    { base_one := (mixedSmall_coefficient_constants S).1
      base_paid := (mixedSmall_coefficient_constants S).2.1
      prefactor_positive := (mixedSmall_coefficient_constants S).2.2
      component_bound := hc
      coefficient_bound := mixedSmall_component_coefficient_bound P
        (mixedSmall_coefficient_constants S).2.2 hc }

end Hilbert16.MixedLayers
