import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedOutsideCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.NormalizedCircleIntegral
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.CircleExpInvPow
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.NormalizedCircle
import Hilbert16.MixedLayers.SeparatedEstimate
import Hilbert16.MixedLayers.SeparatedRecipe
/-! # The constant coefficient of a reduced collision cluster -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Hilbert16.Blueprint.Elimination Complex

/-- At zero detuning the constant coefficient is the outside product divided by the
factorial of one less than the cluster size. -/
theorem clusterCoefficient_zero {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ)
    (hν : ν ∈ mixedMainCharges cost c₀) :
    mixedClusterCoefficient cost c₀ ν 0 0 =
      mixedOutsideCluster cost c₀ ν 0 0 /
        (((mixedCollisionCluster cost c₀ ν).card - 1).factorial : ℂ) := by
  classical
  have hm : 1 ≤ (mixedCollisionCluster cost c₀ ν).card := by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hν
    exact Finset.card_pos.mpr ⟨j, by simpa [mixedCollisionCluster] using hj⟩
  have hi := circleIntegral_exp_mul_inv_pow (1 : ℂ) 0 0
    (ρ := 1) (mixedCollisionCluster cost c₀ ν).card hm (by norm_num)
  simp only [mul_one, add_zero, neg_zero, zero_mul, exp_zero, one_pow, one_mul] at hi
  simp only [mixedClusterCoefficient, iteratedDeriv_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, mixedReducedCluster, mul_zero, norm_zero, zero_add,
    Finset.sum_const_zero, add_zero]
  rw [normalizedCircleIntegral_eq]
  have heq : (fun z : ℂ => exp z * mixedOutsideCluster cost c₀ ν 0 0 /
      ∏ j ∈ mixedCollisionCluster cost c₀ ν, z) =
      (fun z : ℂ => mixedOutsideCluster cost c₀ ν 0 0 *
        (exp z * (z ^ (mixedCollisionCluster cost c₀ ν).card)⁻¹)) := by
    funext z
    simp only [Finset.prod_const, div_eq_mul_inv]
    ring
  rw [heq, circleIntegral.integral_const_mul, hi]
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  field_simp

/-- A relative perturbation by at most one half costs at most a factor two per outside pole. -/
theorem outside_norm_le {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ) (s H : ℂ)
    (hpert : ∀ j ∉ mixedCollisionCluster cost c₀ ν,
      ‖s + ((cost j).2 : ℂ) * H‖ ≤ |mixedMainCost cost c₀ j - ν| / 2) :
    ‖mixedOutsideCluster cost c₀ ν s H‖ ≤
      2 ^ (r + 1) * ‖mixedOutsideCluster cost c₀ ν 0 0‖ := by
  classical
  have hfac : ∀ j ∉ mixedCollisionCluster cost c₀ ν,
      ‖(s + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + ((cost j).2 : ℂ) * H)⁻¹‖ ≤
      2 * ‖(((mixedMainCost cost c₀ j - ν : ℝ) : ℂ))⁻¹‖ := by
    intro j hj
    have hne : mixedMainCost cost c₀ j - ν ≠ 0 := by
      intro hz
      exact hj (by simp [mixedCollisionCluster, sub_eq_zero.mp hz])
    have hp : 0 < |mixedMainCost cost c₀ j - ν| := abs_pos.mpr hne
    have hdist : |mixedMainCost cost c₀ j - ν| / 2 ≤
        ‖s + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + ((cost j).2 : ℂ) * H‖ := by
      have ht := norm_sub_norm_le (((mixedMainCost cost c₀ j - ν : ℝ) : ℂ))
        (-(s + ((cost j).2 : ℂ) * H))
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, sub_neg_eq_add] at ht
      have he : ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + (s + ((cost j).2 : ℂ) * H) =
          s + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + ((cost j).2 : ℂ) * H := by ring
      rw [he] at ht
      linarith [hpert j hj]
    rw [norm_inv, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    calc ‖s + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + ((cost j).2 : ℂ) * H‖⁻¹ ≤
        (|mixedMainCost cost c₀ j - ν| / 2)⁻¹ :=
          inv_anti₀ (by positivity) hdist
      _ = 2 * |mixedMainCost cost c₀ j - ν|⁻¹ := by field_simp
  unfold mixedOutsideCluster
  simp only [add_zero, zero_add, mul_zero, norm_prod]
  calc
    (∏ j ∈ Finset.univ \ mixedCollisionCluster cost c₀ ν,
        ‖(s + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + ((cost j).2 : ℂ) * H)⁻¹‖) ≤
      ∏ j ∈ Finset.univ \ mixedCollisionCluster cost c₀ ν,
        (2 * ‖(((mixedMainCost cost c₀ j - ν : ℝ) : ℂ))⁻¹‖) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun j hj => hfac j (Finset.mem_sdiff.mp hj).2)
    _ = 2 ^ (Finset.univ \ mixedCollisionCluster cost c₀ ν).card *
      ∏ j ∈ Finset.univ \ mixedCollisionCluster cost c₀ ν,
        ‖(((mixedMainCost cost c₀ j - ν : ℝ) : ℂ))⁻¹‖ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ 2 ^ (r + 1) *
      ∏ j ∈ Finset.univ \ mixedCollisionCluster cost c₀ ν,
        ‖(((mixedMainCost cost c₀ j - ν : ℝ) : ℂ))⁻¹‖ := by
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      apply pow_le_pow_right₀ (by norm_num)
      have hh := Finset.card_le_card (Finset.sdiff_subset (s := Finset.univ)
        (t := mixedCollisionCluster cost c₀ ν))
      simpa only [Finset.card_univ, Fintype.card_fin] using hh

/-- The chosen contour base also controls the outside product at the origin, uniformly
in the tree. -/
theorem exists_outside_zero_bound {S : Hilbert16.Blueprint.MixedSpec} {c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ →
      ‖mixedOutsideCluster T.cost c₀ ν 0 0‖ ≤
        A * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
          (T.eventCount.factorial : ℝ)) := by
  obtain ⟨ρ, A, hρ, hA, hbound⟩ :=
    (mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast).2.1 ν hν 1 one_pos
  let cJ : ℕ := ⌊2 * ν / S.fastLower⌋₊ + 1
  refine ⟨A * (cJ.factorial : ℝ), by positivity, fun T hT => ?_⟩
  have hb := (hbound T hT 0).2 0 (by simp)
  simp only [pow_zero, div_one] at hb
  rw [clusterCoefficient_zero T.cost c₀ ν hT, norm_div, Complex.norm_natCast] at hb
  have hm : (mixedCollisionCluster T.cost c₀ ν).card ≤ cJ :=
    mixedCollisionCluster_card_le S.fastLower_positive T
      (mixedMainCost_pair_lower hrates hfast hc₀.le T)
  have hfm : (((mixedCollisionCluster T.cost c₀ ν).card - 1).factorial : ℝ) ≤
      (cJ.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_trans (Nat.sub_le _ _) hm)
  have hp : (0 : ℝ) < ((mixedCollisionCluster T.cost c₀ ν).card - 1).factorial := by positivity
  have hK : 0 ≤ mixedContourBase (mixedRoomData S) :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_mixedContourBase _)
  have hn : 0 ≤ A * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
      (T.eventCount.factorial : ℝ)) := by positivity
  rw [div_le_iff₀ hp] at hb
  calc ‖mixedOutsideCluster T.cost c₀ ν 0 0‖ ≤
        (A * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
          (T.eventCount.factorial : ℝ))) *
          (((mixedCollisionCluster T.cost c₀ ν).card - 1).factorial : ℝ) := hb
    _ ≤ (A * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
        (T.eventCount.factorial : ℝ))) * (cJ.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hfm hn
    _ = _ := by ring

end Hilbert16.MixedLayers.MixedChargeExpansion
