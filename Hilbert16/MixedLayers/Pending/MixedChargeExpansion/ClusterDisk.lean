import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedOutsideCluster
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ConstantCoefficient
import Hilbert16.MixedLayers.Pending.SeparatedEstimatePieces
import Hilbert16.MixedLayers.SeparatedEstimate
/-! # A cluster disk with radius proportional to the inverse detuning bound -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem exists_cluster_disk {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ τ B A : ℝ, 0 < τ ∧ 1 ≤ B ∧ 0 ≤ A ∧
      ∀ Hb : ℝ, 1 ≤ Hb → ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ →
        (∀ H : ℂ, ‖H‖ ≤ Hb →
          1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ ν, ‖((T.cost j).2 : ℂ)‖ * ‖H‖ ≤ B * Hb) ∧
        ∀ s H z : ℂ, ‖s‖ ≤ 2 * (τ / Hb) → ‖H‖ ≤ Hb → ‖z‖ ≤ B * Hb →
          (∀ j ∉ mixedCollisionCluster T.cost c₀ ν,
            z * s + ((mixedMainCost T.cost c₀ j - ν : ℝ) : ℂ) + ((T.cost j).2 : ℂ) * (H * s) ≠ 0) ∧
          ‖mixedOutsideCluster T.cost c₀ ν (z * s) (H * s)‖ ≤
            A * ((2 * mixedContourBase (mixedRoomData S)) ^ (T.eventCount + 1) /
              (T.eventCount.factorial : ℝ)) := by
  obtain ⟨K₀, hK₀, hslope⟩ := exists_mixedSlopeCost_bound hc₀ hrates
  obtain ⟨A, hA, hbase⟩ := exists_outside_zero_bound hc₀ hrates hfast ν hν
  have hPfin := mixedCost_finite hc₀ hrates (2 * ν + 1)
  obtain ⟨g, hg, hgap⟩ := exists_pos_le_of_finite
    ((hPfin.image fun p : ℚ × ℚ => |((p.1 : ℝ) + c₀ * (p.2 : ℝ)) - ν|).inter_of_left (Ioi 0))
    (fun x hx => hx.2)
  have gap : ∀ (T : OrderedMixedTree S) (j : Fin (T.eventCount + 1)),
      mixedMainCost T.cost c₀ j ≤ 2 * ν + 1 →
      mixedMainCost T.cost c₀ j ≠ ν → g ≤ |mixedMainCost T.cost c₀ j - ν| := by
    intro T j hj hne
    refine hgap _ ⟨⟨T.cost j, ⟨T, j, rfl, hj⟩, rfl⟩, ?_⟩
    exact abs_pos.mpr (sub_ne_zero.mpr hne)
  let cJ : ℕ := ⌊2 * ν / S.fastLower⌋₊ + 1
  let B : ℝ := 1 + (cJ : ℝ) * (K₀ * ν)
  have hB : 1 ≤ B := by
    dsimp [B]
    exact le_add_of_nonneg_right (by positivity)
  let τ : ℝ := min (1 / (16 * (B + K₀ + 1)))
    (g / (16 * (B + K₀ * (2 * ν + 1) + 1)))
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτhi : 2 * τ * (B + K₀) ≤ 1 / 4 := by
    have h := min_le_left (1 / (16 * (B + K₀ + 1)))
      (g / (16 * (B + K₀ * (2 * ν + 1) + 1)))
    change τ ≤ _ at h
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hτlo : 2 * τ * (B + K₀ * (2 * ν + 1)) ≤ g / 2 := by
    have h := min_le_right (1 / (16 * (B + K₀ + 1)))
      (g / (16 * (B + K₀ * (2 * ν + 1) + 1)))
    change τ ≤ _ at h
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  refine ⟨τ, B, A, hτ, hB, hA, fun Hb hHb T hT => ?_⟩
  have hHbpos : 0 < Hb := by linarith
  have hJcard : (mixedCollisionCluster T.cost c₀ ν).card ≤ cJ :=
    mixedCollisionCluster_card_le S.fastLower_positive T
      (mixedMainCost_pair_lower hrates hfast hc₀.le T)
  have hBcost : ∀ j, ‖((T.cost j).2 : ℂ)‖ ≤ K₀ * mixedMainCost T.cost c₀ j := by
    intro j
    rw [Complex.norm_ratCast]
    exact hslope T j
  refine ⟨?_, fun s H z hs hH hz => ?_⟩
  · intro H hH
    have hh : ∑ j ∈ mixedCollisionCluster T.cost c₀ ν, ‖((T.cost j).2 : ℂ)‖ * ‖H‖ ≤
        (mixedCollisionCluster T.cost c₀ ν).card * (K₀ * ν * Hb) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro j hj
      have hjν : mixedMainCost T.cost c₀ j = ν := by simpa [mixedCollisionCluster] using hj
      have hb := hBcost j
      rw [hjν] at hb
      exact mul_le_mul hb hH (norm_nonneg _) (by positivity)
    have hcard : ((mixedCollisionCluster T.cost c₀ ν).card : ℝ) ≤ cJ := by exact_mod_cast hJcard
    have hmul := mul_le_mul_of_nonneg_right hcard (show 0 ≤ K₀ * ν * Hb by positivity)
    dsimp [B]
    nlinarith
  · have hpert : ∀ j ∉ mixedCollisionCluster T.cost c₀ ν,
        ‖z * s + ((T.cost j).2 : ℂ) * (H * s)‖ ≤ |mixedMainCost T.cost c₀ j - ν| / 2 := by
      intro j hj
      let u : ℝ := mixedMainCost T.cost c₀ j
      have hu : 0 ≤ u := mixedMainCharge_nonneg hrates hc₀.le T
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hne : u ≠ ν := by
        intro he
        exact hj (by simp [mixedCollisionCluster, ← he, u])
      have he : (B * Hb) * (2 * (τ / Hb)) + (K₀ * u) * (Hb * (2 * (τ / Hb))) =
          2 * τ * (B + K₀ * u) := by field_simp
      have hle : ‖z * s + ((T.cost j).2 : ℂ) * (H * s)‖ ≤ 2 * τ * (B + K₀ * u) := by
        calc _ ≤ ‖z‖ * ‖s‖ + ‖((T.cost j).2 : ℂ)‖ * (‖H‖ * ‖s‖) := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul, norm_mul]
          _ ≤ (B * Hb) * (2 * (τ / Hb)) + (K₀ * u) * (Hb * (2 * (τ / Hb))) := by
              gcongr
              exact hBcost j
          _ = _ := he
      apply hle.trans
      by_cases hlow : u ≤ 2 * ν + 1
      · have hg' := gap T j hlow hne
        have hh : 2 * τ * (B + K₀ * u) ≤ 2 * τ * (B + K₀ * (2 * ν + 1)) := by gcongr
        exact hh.trans (hτlo.trans (by linarith))
      · have hu1 : 1 ≤ u := by linarith
        have hnu : 0 ≤ u - ν := by linarith
        rw [abs_of_nonneg hnu]
        have hb : B + K₀ * u ≤ (B + K₀) * u := by nlinarith
        have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * τ by positivity)
        have hh' := mul_le_mul_of_nonneg_right hτhi hu
        dsimp [u] at *
        nlinarith
    refine ⟨?_, ?_⟩
    · intro j hj hzero
      have hne : mixedMainCost T.cost c₀ j - ν ≠ 0 := by
        intro he
        exact hj (by simp [mixedCollisionCluster, sub_eq_zero.mp he])
      have hp := abs_pos.mpr hne
      have he : z * s + ((T.cost j).2 : ℂ) * (H * s) =
          -((mixedMainCost T.cost c₀ j - ν : ℝ) : ℂ) := by linear_combination hzero
      have ht := hpert j hj
      rw [he, norm_neg, Complex.norm_real, Real.norm_eq_abs] at ht
      linarith
    · have hout := outside_norm_le T.cost c₀ ν (z * s) (H * s) hpert
      have hbaseT := hbase T hT
      have hmul := mul_le_mul_of_nonneg_left hbaseT
        (show (0 : ℝ) ≤ 2 ^ (T.eventCount + 1) by positivity)
      apply hout.trans (hmul.trans_eq ?_)
      rw [mul_pow]
      ring

end Hilbert16.MixedLayers.MixedChargeExpansion
