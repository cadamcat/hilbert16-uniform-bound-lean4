import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedEstimate
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:546–565,724–746`.

The positive hmargin implies the outer denominators are nonzero. R.outerJet_bound and the margin give outerJet<=outerProduct*((r+1)*2D)^u. The allowed u,k are at most c, so use hinner, houter and hpoly(c,r) to recover exactly the old component prefactor and event base. Divide by l!>=1.
Constants: no shrinking-disk assumption; the half-main-gap premise is the entire geometric input. -/
theorem mixedSmall_component_of_halfGap {S : MixedSpec} (R : MixedSmallResidueCalculus) (J : MixedSmallCostControl S)
    (houter : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B h,
      MixedSmallHalfGap T ν B h →
      ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ ≤ mixedSmallOuterPrefactor S ν *
        (mixedSmallProductBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)))
    (hinner : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B,
      (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ k : ℕ, k ≤ mixedSmallClusterBound S ν →
      ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 / (k.factorial : ℂ)‖ ≤
        mixedSmallInnerPrefactor S ν)
    (hpoly : ∀ q r : ℕ, (1 + (r : ℝ)) ^ q ≤ mixedPolynomialLoss q * (2 : ℝ) ^ r) :
    ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B l k,
    (mixedSlopeGroup T.cost 0 ν B).Nonempty → k < (mixedSlopeGroup T.cost 0 ν B).card - l →
    ∀ h : ℂ, MixedSmallHalfGap T ν B h →
    ‖mixedSmallResidueComponent T.cost 0 ν B l k h‖ ≤ mixedSmallComponentPrefactor S ν *
      (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by
  intro ν hν T B l k hg hk h hh
  let c : ℕ := mixedSmallClusterBound S ν
  let u : ℕ := (mixedSlopeGroup T.cost 0 ν B).card - 1 - l - k
  have hcluster : (mixedCollisionCluster T.cost 0 ν).card ≤ c := by
    simpa [c, mixedSmallClusterBound] using
      mixedCollisionCluster_card_le S.fastLower_positive T (J.main_pair T)
  have hgroup : (mixedSlopeGroup T.cost 0 ν B).card ≤ c := by
    have hsub : mixedSlopeGroup T.cost 0 ν B ⊆ mixedCollisionCluster T.cost 0 ν := by
      simp [mixedSlopeGroup]
    exact (Finset.card_le_card hsub).trans hcluster
  have hkbound : k ≤ c := by omega
  have hubound : u ≤ c := by dsimp [u]; omega
  have hinner' := hinner ν hν T B hg k hkbound

  let Jout : Finset (Fin (T.eventCount + 1)) :=
    Finset.univ \ mixedCollisionCluster T.cost 0 ν
  let d : Fin (T.eventCount + 1) → ℂ := fun j =>
    ((mixedMainCost T.cost 0 j - ν : ℝ) : ℂ) + (((T.cost j).2 - B : ℚ) : ℂ) * h
  have hden : ∀ j ∈ Jout, 1 / (2 * (mixedRateDenominator S : ℝ)) ≤ ‖d j‖ := by
    intro j hj
    exact (hh j (Finset.mem_sdiff.mp hj).2).1
  have hDpos : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast J.denominator_positive
  have hdenom_pos : (0 : ℝ) < 1 / (2 * (mixedRateDenominator S : ℝ)) := by
    positivity
  have hinv : ∀ j ∈ Jout, ‖(d j)⁻¹‖ ≤ 2 * (mixedRateDenominator S : ℝ) := by
    intro j hj
    have hi := norm_inv_le_of_le hdenom_pos (hden j hj)
    have heq : 1 / (1 / (2 * (mixedRateDenominator S : ℝ))) =
        2 * (mixedRateDenominator S : ℝ) := by
      field_simp [hDpos.ne']
    rw [heq] at hi
    exact hi
  have hJcard : (Jout.card : ℝ) ≤ (T.eventCount + 1 : ℕ) := by
    have hJcardNat : Jout.card ≤ T.eventCount + 1 := by
      calc
        Jout.card ≤ Finset.univ.card := Finset.card_le_card (by simp [Jout])
        _ = T.eventCount + 1 := by simp
    exact_mod_cast hJcardNat
  have hsum : (∑ j ∈ Jout, ‖(d j)⁻¹‖) ≤
      ((T.eventCount + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ)) := by
    calc
      (∑ j ∈ Jout, ‖(d j)⁻¹‖) ≤ ∑ j ∈ Jout, 2 * (mixedRateDenominator S : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hinv j hj
      _ = (Jout.card : ℝ) * (2 * (mixedRateDenominator S : ℝ)) := by simp
      _ ≤ ((T.eventCount + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ)) :=
        mul_le_mul_of_nonneg_right hJcard (by positivity)
  have hprod : (∏ j ∈ Jout, ‖(d j)⁻¹‖) =
      ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ := by
    simp [Jout, d, mixedOuterFactor, norm_prod]
  have hjet : ‖mixedSmallOuterJet T.cost 0 ν B u h‖ ≤
      ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ *
        (((T.eventCount + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ))) ^ u := by
    have hsum0 : 0 ≤ ∑ j ∈ Jout, ‖(d j)⁻¹‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc
      ‖mixedSmallOuterJet T.cost 0 ν B u h‖ ≤
          (∏ j ∈ Jout, ‖(d j)⁻¹‖) * (∑ j ∈ Jout, ‖(d j)⁻¹‖) ^ u := by
        simpa [mixedSmallOuterJet, Jout, d] using R.outerJet_bound T.cost 0 ν B u h
      _ ≤ ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ *
          (((T.eventCount + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ))) ^ u := by
        rw [hprod]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hsum0 hsum u) (norm_nonneg _)

  let A : ℝ := ((T.eventCount + 1 : ℕ) : ℝ) *
    (2 * (mixedRateDenominator S : ℝ))
  have honeN : 1 ≤ ((T.eventCount + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ T.eventCount + 1 by omega)
  have honeD : 1 ≤ (2 * (mixedRateDenominator S : ℝ)) := by
    have hD : (1 : ℝ) ≤ (mixedRateDenominator S : ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.mpr J.denominator_positive)
    nlinarith
  have honeA : 1 ≤ A := by
    dsimp [A]
    calc
      1 = 1 * 1 := by norm_num
      _ ≤ ((T.eventCount + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ)) :=
        mul_le_mul honeN honeD (by norm_num) (by linarith)
  have hpolycr : ((T.eventCount + 1 : ℕ) : ℝ) ^ c ≤
      mixedPolynomialLoss c * (2 : ℝ) ^ T.eventCount := by
    have ht := hpoly c T.eventCount
    rw [show 1 + (T.eventCount : ℝ) = (T.eventCount : ℝ) + 1 by ring] at ht
    simpa [Nat.cast_add, Nat.cast_one] using ht
  have hDpow : (2 * (mixedRateDenominator S : ℝ)) ^ c ≤
      (max 1 (2 * (mixedRateDenominator S : ℝ))) ^ c := by
    exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) c
  have hpolyR : 0 ≤ mixedPolynomialLoss c * (2 : ℝ) ^ T.eventCount := by
    exact le_trans (pow_nonneg (by positivity) c) hpolycr
  have hpow : A ^ u ≤ mixedPolynomialLoss c *
      (max 1 (2 * (mixedRateDenominator S : ℝ))) ^ c * (2 : ℝ) ^ T.eventCount := by
    calc
      A ^ u ≤ A ^ c := pow_le_pow_right₀ honeA hubound
      _ = ((T.eventCount + 1 : ℕ) : ℝ) ^ c *
          (2 * (mixedRateDenominator S : ℝ)) ^ c := by
        simp [A, mul_pow]
      _ ≤ (mixedPolynomialLoss c * (2 : ℝ) ^ T.eventCount) *
          (max 1 (2 * (mixedRateDenominator S : ℝ))) ^ c :=
        mul_le_mul hpolycr hDpow (by positivity) hpolyR
      _ = mixedPolynomialLoss c *
          (max 1 (2 * (mixedRateDenominator S : ℝ))) ^ c * (2 : ℝ) ^ T.eventCount := by
        ring

  have houter' : ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ ≤
      mixedSmallOuterPrefactor S ν *
        (mixedSmallProductBase S ^ (T.eventCount + 1) /
          (T.eventCount.factorial : ℝ)) := houter ν hν T B h hh
  have hjetOuter : ‖mixedSmallOuterJet T.cost 0 ν B u h‖ ≤
      (mixedSmallOuterPrefactor S ν *
        (mixedSmallProductBase S ^ (T.eventCount + 1) /
          (T.eventCount.factorial : ℝ))) * A ^ u := by
    calc
      ‖mixedSmallOuterJet T.cost 0 ν B u h‖ ≤
          ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ * A ^ u := by
        simpa [A] using hjet
      _ ≤ (mixedSmallOuterPrefactor S ν *
          (mixedSmallProductBase S ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ))) * A ^ u :=
        mul_le_mul_of_nonneg_right houter' (pow_nonneg (by positivity) u)

  have hfacpos : (0 : ℝ) < (l.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos l
  have hfacone : 1 ≤ (l.factorial : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero l))
  have hnorm : ‖mixedSmallResidueComponent T.cost 0 ν B l k h‖ =
      ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 /
          (k.factorial : ℂ)‖ *
        ‖mixedSmallOuterJet T.cost 0 ν B u h‖ / (l.factorial : ℝ) := by
    simp [mixedSmallResidueComponent, u, norm_div, norm_mul, Complex.norm_natCast]
  have hpref0 : 0 ≤ mixedSmallInnerPrefactor S ν :=
    le_trans (norm_nonneg _) hinner'
  have hnumer :
      ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 /
          (k.factorial : ℂ)‖ * ‖mixedSmallOuterJet T.cost 0 ν B u h‖ ≤
        mixedSmallInnerPrefactor S ν *
          ((mixedSmallOuterPrefactor S ν *
            (mixedSmallProductBase S ^ (T.eventCount + 1) /
              (T.eventCount.factorial : ℝ))) * A ^ u) := by
    exact mul_le_mul hinner' hjetOuter (norm_nonneg _) hpref0
  have hfacrpos : (0 : ℝ) < (T.eventCount.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos T.eventCount
  have hPnonneg : 0 ≤ mixedSmallProductBase S := by
    unfold mixedSmallProductBase pairProductBase
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)
  have hbase : (2 : ℝ) ^ T.eventCount * mixedSmallProductBase S ^
      (T.eventCount + 1) ≤ mixedSmallResidueBase S ^ (T.eventCount + 1) := by
    have h2 : (2 : ℝ) ^ T.eventCount ≤ (2 : ℝ) ^ (T.eventCount + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      (2 : ℝ) ^ T.eventCount * mixedSmallProductBase S ^ (T.eventCount + 1) ≤
          (2 : ℝ) ^ (T.eventCount + 1) * mixedSmallProductBase S ^ (T.eventCount + 1) :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg hPnonneg _)
      _ = mixedSmallResidueBase S ^ (T.eventCount + 1) := by
        simp [mixedSmallResidueBase, mul_pow]
  have hmain :
      mixedSmallInnerPrefactor S ν *
          ((mixedSmallOuterPrefactor S ν *
            (mixedSmallProductBase S ^ (T.eventCount + 1) /
              (T.eventCount.factorial : ℝ))) * A ^ u) ≤
        mixedSmallComponentPrefactor S ν *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ)) := by
    have hLossOne : 1 ≤ mixedPolynomialLoss c := by
      simpa using hpoly c 0
    have houterpref0 : 0 ≤ mixedSmallOuterPrefactor S ν := by
      unfold mixedSmallOuterPrefactor pairProductPrefactor
      positivity
    have hcomp0 : 0 ≤ mixedSmallComponentPrefactor S ν := by
      change 0 ≤ mixedSmallInnerPrefactor S ν * mixedSmallOuterPrefactor S ν *
        (max 1 (2 * (mixedRateDenominator S : ℝ))) ^ c * mixedPolynomialLoss c
      positivity [houterpref0, hpref0, hLossOne]
    calc
      mixedSmallInnerPrefactor S ν *
          ((mixedSmallOuterPrefactor S ν *
            (mixedSmallProductBase S ^ (T.eventCount + 1) /
              (T.eventCount.factorial : ℝ))) * A ^ u) ≤
          mixedSmallInnerPrefactor S ν *
            ((mixedSmallOuterPrefactor S ν *
              (mixedSmallProductBase S ^ (T.eventCount + 1) /
                (T.eventCount.factorial : ℝ))) *
              (mixedPolynomialLoss c *
                (max 1 (2 * (mixedRateDenominator S : ℝ))) ^ c *
                (2 : ℝ) ^ T.eventCount)) := by
        apply mul_le_mul_of_nonneg_left
        · apply mul_le_mul_of_nonneg_left hpow
          exact le_trans (norm_nonneg _) houter'
        · exact hpref0
      _ = (mixedSmallInnerPrefactor S ν * mixedSmallOuterPrefactor S ν *
            (max 1 (2 * (mixedRateDenominator S : ℝ))) ^ c *
            mixedPolynomialLoss c) *
          ((2 : ℝ) ^ T.eventCount * mixedSmallProductBase S ^
            (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by
        ring
      _ ≤ (mixedSmallInnerPrefactor S ν * mixedSmallOuterPrefactor S ν *
            (max 1 (2 * (mixedRateDenominator S : ℝ))) ^ c *
            mixedPolynomialLoss c) *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ)) := by
        apply mul_le_mul_of_nonneg_left
        · exact div_le_div_of_nonneg_right hbase hfacrpos.le
        · exact hcomp0
      _ = mixedSmallComponentPrefactor S ν *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ)) := by
        simp [mixedSmallComponentPrefactor, c]
  calc
    ‖mixedSmallResidueComponent T.cost 0 ν B l k h‖ =
        ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 /
            (k.factorial : ℂ)‖ *
          ‖mixedSmallOuterJet T.cost 0 ν B u h‖ / (l.factorial : ℝ) := hnorm
    _ ≤ (mixedSmallInnerPrefactor S ν *
          ((mixedSmallOuterPrefactor S ν *
            (mixedSmallProductBase S ^ (T.eventCount + 1) /
              (T.eventCount.factorial : ℝ))) * A ^ u)) /
        (l.factorial : ℝ) :=
      div_le_div_of_nonneg_right hnumer hfacpos.le
    _ ≤ (mixedSmallInnerPrefactor S ν *
          ((mixedSmallOuterPrefactor S ν *
            (mixedSmallProductBase S ^ (T.eventCount + 1) /
              (T.eventCount.factorial : ℝ))) * A ^ u)) := by
      apply div_le_self
      · exact mul_nonneg hpref0 (le_trans (norm_nonneg _) hjetOuter)
      · exact hfacone
    _ ≤ mixedSmallComponentPrefactor S ν *
        (mixedSmallResidueBase S ^ (T.eventCount + 1) /
          (T.eventCount.factorial : ℝ)) := hmain

end Hilbert16.MixedLayers
