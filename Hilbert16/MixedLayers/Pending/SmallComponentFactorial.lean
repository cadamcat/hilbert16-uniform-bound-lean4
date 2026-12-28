import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedEstimate
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:529–565,737–746`.

The original cluster has at most c=floor(2ν/fastLower)+1 gaps. The allowed k and outer derivative order u are <=c. Combine hinner, P.outerJet_bound and houter;1/l!<=1. Bound the fixed (2D)^u factor by max(1,2D)^c and the event polynomial by hpoly at c. Absorb2^r into (2*productBase)^(r+1). Constants: the exact prefactor in SmallFactorialDefs, common event base2*max(1,8/fastLower); no charge-dependent exponential per event. -/
theorem mixedSmall_component_factorial_bound {S : MixedSpec}
    (J : MixedSmallCostControl S) (P : MixedSmallDiskControl S)
    (houter : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B,
      (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ h : ℂ,
      ‖h‖ ≤ 2 * mixedSmallRatioRadius S / (1 + (T.mass : ℝ)) →
      ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ ≤ mixedSmallOuterPrefactor S ν *
        (mixedSmallProductBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)))
    (hinner : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B,
      (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ k : ℕ, k ≤ mixedSmallClusterBound S ν →
      ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 / (k.factorial : ℂ)‖ ≤ mixedSmallInnerPrefactor S ν)
    (hpoly : ∀ q r : ℕ, (1 + (r : ℝ)) ^ q ≤ mixedPolynomialLoss q * (2 : ℝ) ^ r) :
    ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B l k,
      (mixedSlopeGroup T.cost 0 ν B).Nonempty → k < (mixedSlopeGroup T.cost 0 ν B).card - l →
      ∀ h : ℂ, ‖h‖ ≤ 2 * mixedSmallRatioRadius S / (1 + (T.mass : ℝ)) →
      ‖mixedSmallResidueComponent T.cost 0 ν B l k h‖ ≤ mixedSmallComponentPrefactor S ν *
        (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by
  intro ν hν T B l k hg hk h hh
  let c := mixedSmallClusterBound S ν
  let r := T.eventCount
  let u := (mixedSlopeGroup T.cost 0 ν B).card - 1 - l - k
  have hcluster : (mixedCollisionCluster T.cost 0 ν).card ≤ c := by
    simpa [c, mixedSmallClusterBound] using
      (mixedCollisionCluster_card_le S.fastLower_positive T (J.main_pair T))
  have hgroup : (mixedSlopeGroup T.cost 0 ν B).card ≤ c :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hcluster
  have hklt : k < (mixedSlopeGroup T.cost 0 ν B).card :=
    lt_of_lt_of_le hk (Nat.sub_le _ _)
  have hkc : k ≤ c := (Nat.le_of_lt hklt).trans hgroup
  have huc : u ≤ c := by dsimp [u]; omega
  have hout := houter ν hν T B hg h hh
  have hin := hinner ν hν T B hg k hkc
  have hjet := P.outerJet_bound T ν B hg u h hh
  have hD : 0 ≤ 2 * (mixedRateDenominator S : ℝ) := by positivity
  have hplus : ((r + 1 : ℕ) : ℝ) = 1 + (r : ℝ) := by
    push_cast
    ring
  have hbase : 0 ≤ mixedSmallProductBase S := by
    unfold mixedSmallProductBase pairProductBase
    exact (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hfactor :
      (((r + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ))) ^ u ≤
        mixedPolynomialLoss c * (2 : ℝ) ^ r *
          (max 1 (2 * (mixedRateDenominator S : ℝ))) ^ c := by
    have hmul :
        ((r + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ)) ≤
          (1 + (r : ℝ)) * max 1 (2 * (mixedRateDenominator S : ℝ)) := by
      rw [hplus]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have hpow :
        (((r + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ))) ^ u ≤
          ((1 + (r : ℝ)) * max 1 (2 * (mixedRateDenominator S : ℝ))) ^ c := by
      calc
        _ ≤ ((1 + (r : ℝ)) * max 1 (2 * (mixedRateDenominator S : ℝ))) ^ u :=
          pow_le_pow_left₀ (by positivity) hmul _
        _ ≤ _ := pow_le_pow_right₀ (by
          have hr : 1 ≤ 1 + (r : ℝ) := by
            have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
            linarith
          have hm : 1 ≤ max 1 (2 * (mixedRateDenominator S : ℝ)) := le_max_left _ _
          calc
            1 = 1 * 1 := by ring
            _ ≤ (1 + (r : ℝ)) * max 1 (2 * (mixedRateDenominator S : ℝ)) :=
              mul_le_mul hr hm (by norm_num) (by positivity)) huc
    calc
      _ ≤ ((1 + (r : ℝ)) * max 1 (2 * (mixedRateDenominator S : ℝ))) ^ c := hpow
      _ = (1 + (r : ℝ)) ^ c *
          (max 1 (2 * (mixedRateDenominator S : ℝ))) ^ c := by rw [mul_pow]
      _ ≤ mixedPolynomialLoss c * (2 : ℝ) ^ r *
          (max 1 (2 * (mixedRateDenominator S : ℝ))) ^ c :=
        mul_le_mul_of_nonneg_right (hpoly c r) (by positivity)
  have hloss : 0 ≤ mixedPolynomialLoss c := by
    have hh0 : 1 ≤ mixedPolynomialLoss c := by simpa using hpoly c 0
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1) hh0
  have htwo : (2 : ℝ) ^ r ≤ 2 ^ (r + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hresidue :
      mixedSmallProductBase S ^ (r + 1) * (2 : ℝ) ^ r ≤
        mixedSmallResidueBase S ^ (r + 1) := by
    calc
      _ ≤ mixedSmallProductBase S ^ (r + 1) * 2 ^ (r + 1) :=
        mul_le_mul_of_nonneg_left htwo (pow_nonneg hbase _)
      _ = (2 * mixedSmallProductBase S) ^ (r + 1) := by rw [mul_pow]; ring
      _ = _ := rfl
  have hfactorial_pos : 0 < (r.factorial : ℝ) := by positivity
  have hfactorial_nonneg : 0 ≤ (r.factorial : ℝ) := hfactorial_pos.le
  have hq_nonneg :
      0 ≤ mixedSmallProductBase S ^ (r + 1) / (r.factorial : ℝ) :=
    div_nonneg (pow_nonneg hbase _) hfactorial_nonneg
  have hcoef_nonneg :
      0 ≤ (max 1 (2 * (mixedRateDenominator S : ℝ))) ^ c * mixedPolynomialLoss c :=
    mul_nonneg (by positivity) hloss
  have hmultiplier :
      (mixedSmallProductBase S ^ (r + 1) / (r.factorial : ℝ)) *
          (((r + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ))) ^ u ≤
        (max 1 (2 * (mixedRateDenominator S : ℝ))) ^ c * mixedPolynomialLoss c *
          (mixedSmallResidueBase S ^ (r + 1) / (r.factorial : ℝ)) := by
    calc
      _ ≤ (mixedSmallProductBase S ^ (r + 1) / (r.factorial : ℝ)) *
          (mixedPolynomialLoss c * (2 : ℝ) ^ r *
            (max 1 (2 * (mixedRateDenominator S : ℝ))) ^ c) :=
        mul_le_mul_of_nonneg_left hfactor hq_nonneg
      _ = ((max 1 (2 * (mixedRateDenominator S : ℝ))) ^ c * mixedPolynomialLoss c) *
          (mixedSmallProductBase S ^ (r + 1) * (2 : ℝ) ^ r) /
            (r.factorial : ℝ) := by
        field_simp [ne_of_gt hfactorial_pos]
      _ ≤ ((max 1 (2 * (mixedRateDenominator S : ℝ))) ^ c * mixedPolynomialLoss c) *
          mixedSmallResidueBase S ^ (r + 1) / (r.factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ hfactorial_nonneg
        exact mul_le_mul_of_nonneg_left hresidue hcoef_nonneg
      _ = _ := by ring
  have hcomp :
      ‖mixedSmallResidueComponent T.cost 0 ν B l k h‖ =
        ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 / (k.factorial : ℂ)‖ *
          ‖mixedSmallOuterJet T.cost 0 ν B u h‖ / (l.factorial : ℝ) := by
    simp [mixedSmallResidueComponent, u]
  have hlf : 1 ≤ (l.factorial : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero l))
  have hinner_nonneg :
      0 ≤ ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 / (k.factorial : ℂ)‖ :=
    norm_nonneg _
  have houter_nonneg : 0 ≤ ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ := norm_nonneg _
  have hfactor_nonneg :
      0 ≤ (((r + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ))) ^ u := by
    positivity
  have houter_factorial :
      ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ ≤
        mixedSmallOuterPrefactor S ν *
          (mixedSmallProductBase S ^ (r + 1) / (r.factorial : ℝ)) := by
    simpa [r] using hout
  calc
    _ = ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 / (k.factorial : ℂ)‖ *
        ‖mixedSmallOuterJet T.cost 0 ν B u h‖ / (l.factorial : ℝ) := hcomp
    _ ≤ ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 / (k.factorial : ℂ)‖ *
        (‖mixedOuterFactor T.cost 0 ν B (0, h)‖ *
          (((r + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ))) ^ u) /
          (l.factorial : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hjet (norm_nonneg _)
    _ ≤ ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 / (k.factorial : ℂ)‖ *
        (‖mixedOuterFactor T.cost 0 ν B (0, h)‖ *
          (((r + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ))) ^ u) :=
      div_le_self (by positivity) hlf
    _ ≤ mixedSmallInnerPrefactor S ν *
        (mixedSmallOuterPrefactor S ν *
          (mixedSmallProductBase S ^ (r + 1) / (r.factorial : ℝ)) *
            (((r + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ))) ^ u) := by
      calc
        _ ≤ mixedSmallInnerPrefactor S ν *
            (‖mixedOuterFactor T.cost 0 ν B (0, h)‖ *
              (((r + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ))) ^ u) :=
          mul_le_mul_of_nonneg_right hin (by positivity)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by unfold mixedSmallInnerPrefactor; positivity)
          exact mul_le_mul_of_nonneg_right houter_factorial hfactor_nonneg
    _ ≤ mixedSmallComponentPrefactor S ν *
        (mixedSmallResidueBase S ^ (r + 1) / (r.factorial : ℝ)) := by
      rw [mixedSmallComponentPrefactor]
      calc
        _ = mixedSmallInnerPrefactor S ν * mixedSmallOuterPrefactor S ν *
            ((mixedSmallProductBase S ^ (r + 1) / (r.factorial : ℝ)) *
              (((r + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ))) ^ u) := by ring
        _ ≤ _ := by
          have hpref : 0 ≤
              mixedSmallInnerPrefactor S ν * mixedSmallOuterPrefactor S ν := by
            apply mul_nonneg
            · unfold mixedSmallInnerPrefactor
              positivity
            · unfold mixedSmallOuterPrefactor pairProductPrefactor
              positivity
          calc
            _ = (mixedSmallInnerPrefactor S ν * mixedSmallOuterPrefactor S ν) *
                ((mixedSmallProductBase S ^ (r + 1) / (r.factorial : ℝ)) *
                  (((r + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ))) ^ u) := by ring
            _ ≤ (mixedSmallInnerPrefactor S ν * mixedSmallOuterPrefactor S ν) *
                ((max 1 (2 * (mixedRateDenominator S : ℝ))) ^ c * mixedPolynomialLoss c *
                  (mixedSmallResidueBase S ^ (r + 1) / (r.factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left hmultiplier hpref
            _ = _ := by simp [c]; ring

end Hilbert16.MixedLayers
