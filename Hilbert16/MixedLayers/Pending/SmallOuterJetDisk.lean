import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:546–565`.

Apply R.outerJet_bound. Each inverse norm is <=2D by hmargin and J.denominator_positive, so their sum is <=(r+1)2D. The product of inverse norms is exactly the norm of mixedOuterFactor at (0,h). Monotonicity of nonnegative powers finishes. Constants: only a degree-u polynomial loss in eventCount; the product itself is retained for the later factorial estimate. -/
theorem mixedSmall_outerJet_disk_bound {S : MixedSpec} (R : MixedSmallResidueCalculus)
    (J : MixedSmallCostControl S) (T : OrderedMixedTree S) (ν : ℝ) (B : ℚ) (u : ℕ) (h : ℂ)
    (hmargin : ∀ j ∉ mixedCollisionCluster T.cost 0 ν,
      1 / (2 * (mixedRateDenominator S : ℝ)) ≤
        ‖((mixedMainCost T.cost 0 j - ν : ℝ) : ℂ) + (((T.cost j).2 - B : ℚ) : ℂ) * h‖) :
    ‖mixedSmallOuterJet T.cost 0 ν B u h‖ ≤ ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ *
      (((T.eventCount + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ))) ^ u := by
  classical
  let K : Finset (Fin (T.eventCount + 1)) := Finset.univ \ mixedCollisionCluster T.cost 0 ν
  let d : Fin (T.eventCount + 1) → ℂ := fun j =>
    ((mixedMainCost T.cost 0 j - ν : ℝ) : ℂ) + (((T.cost j).2 - B : ℚ) : ℂ) * h
  have hD : 0 < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast J.denominator_positive
  have hq : 0 < 2 * (mixedRateDenominator S : ℝ) := by positivity
  have hterm : ∀ j ∈ K, ‖(d j)⁻¹‖ ≤ 2 * (mixedRateDenominator S : ℝ) := by
    intro j hj
    have hj' : j ∉ mixedCollisionCluster T.cost 0 ν := (Finset.mem_sdiff.mp hj).2
    have hm := hmargin j hj'
    have hdpos : 0 < ‖d j‖ := lt_of_lt_of_le (by positivity) hm
    rw [norm_inv]
    rw [inv_eq_one_div, div_le_iff₀ hdpos]
    have hprod : 1 ≤ (2 * (mixedRateDenominator S : ℝ)) * ‖d j‖ := by
      calc
        1 = (2 * (mixedRateDenominator S : ℝ)) *
            (1 / (2 * (mixedRateDenominator S : ℝ))) := by
              field_simp
        _ ≤ (2 * (mixedRateDenominator S : ℝ)) * ‖d j‖ :=
          mul_le_mul_of_nonneg_left hm hq.le
    nlinarith [hprod]
  have hsum : (∑ j ∈ K, ‖(d j)⁻¹‖) ≤
      (((T.eventCount + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ))) := by
    have hcard : K.card ≤ T.eventCount + 1 := by
      calc
        K.card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ K)
        _ = T.eventCount + 1 := by simp
    calc
      (∑ j ∈ K, ‖(d j)⁻¹‖) ≤ ∑ j ∈ K, 2 * (mixedRateDenominator S : ℝ) :=
        Finset.sum_le_sum fun j hj => hterm j hj
      _ = (K.card : ℝ) * (2 * (mixedRateDenominator S : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((T.eventCount + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hq.le
  have hsum_nonneg : 0 ≤ ∑ j ∈ K, ‖(d j)⁻¹‖ :=
    Finset.sum_nonneg fun j _ => norm_nonneg _
  have hpow : (∑ j ∈ K, ‖(d j)⁻¹‖) ^ u ≤
      (((T.eventCount + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ))) ^ u :=
    pow_le_pow_left₀ hsum_nonneg hsum u
  have hfactor : (∏ j ∈ K, ‖(d j)⁻¹‖) =
      ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ := by
    simp [mixedOuterFactor, K, d, norm_prod]
  have hjet := R.outerJet_bound T.cost 0 ν B u h
  change ‖mixedSmallOuterJet T.cost 0 ν B u h‖ ≤
    (∏ j ∈ K, ‖(d j)⁻¹‖) * (∑ j ∈ K, ‖(d j)⁻¹‖) ^ u at hjet
  calc
    ‖mixedSmallOuterJet T.cost 0 ν B u h‖ ≤
        (∏ j ∈ K, ‖(d j)⁻¹‖) * (∑ j ∈ K, ‖(d j)⁻¹‖) ^ u := hjet
    _ ≤ ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ *
        (((T.eventCount + 1 : ℕ) : ℝ) * (2 * (mixedRateDenominator S : ℝ))) ^ u :=
      mul_le_mul hfactor.le hpow (by positivity) (norm_nonneg _)

end Hilbert16.MixedLayers
