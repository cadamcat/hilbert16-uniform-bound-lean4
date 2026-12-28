import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.FastImbalanceOmega
import Hilbert16.MixedLayers.Weighted.PoleDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

private def fastOmegaDenominator (S : MixedSpec) : ℕ :=
  (∏ j, (S.left.intercept j).den) * ∏ j, (S.right.intercept j).den

private def fastOmegaIntScale (D : ℕ) (r : ℚ) : ℤ :=
  r.num * ((D / r.den : ℕ) : ℤ)

private theorem fastOmegaIntScale_cast {D : ℕ} {r : ℚ} (h : r.den ∣ D) :
    ((fastOmegaIntScale D r : ℤ) : ℚ) = (D : ℚ) * r := by
  obtain ⟨c, hc⟩ := h
  have hpos : 0 < r.den := r.den_pos
  unfold fastOmegaIntScale
  rw [hc, Nat.mul_div_cancel_left c hpos]
  push_cast
  rw [show (r.den : ℚ) * c * r = c * (r * r.den) by ring, Rat.mul_den_eq_num]
  ring

private theorem fastOmegaDenominator_pos (S : MixedSpec) : 0 < fastOmegaDenominator S := by
  unfold fastOmegaDenominator
  exact Nat.mul_pos
    (Finset.prod_pos fun j _ => (S.left.intercept j).den_pos)
    (Finset.prod_pos fun j _ => (S.right.intercept j).den_pos)

private theorem fastOmegaDenominator_left_dvd (S : MixedSpec) (j : Fin S.left.count) :
    (S.left.intercept j).den ∣ fastOmegaDenominator S := by
  unfold fastOmegaDenominator
  exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _

private theorem fastOmegaDenominator_right_dvd (S : MixedSpec) (j : Fin S.right.count) :
    (S.right.intercept j).den ∣ fastOmegaDenominator S := by
  unfold fastOmegaDenominator
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _

private theorem fastOmegaIntScale_right_sum (S : MixedSpec) (μ : MixedFastIndex S) :
    (((∑ j : Fin S.right.count,
      fastOmegaIntScale (fastOmegaDenominator S) (S.right.intercept j) *
        (μ (Fin.natAdd S.left.count j) : ℤ)) : ℤ) : ℚ) =
      (fastOmegaDenominator S : ℚ) * mixedRightCost S false μ := by
  calc
    _ = ∑ j : Fin S.right.count,
        ((fastOmegaIntScale (fastOmegaDenominator S) (S.right.intercept j) : ℤ) : ℚ) *
          (μ (Fin.natAdd S.left.count j) : ℚ) := by simp
    _ = ∑ j : Fin S.right.count,
        ((fastOmegaDenominator S : ℚ) * S.right.intercept j) *
          (μ (Fin.natAdd S.left.count j) : ℚ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [fastOmegaIntScale_cast (fastOmegaDenominator_right_dvd S j)]
    _ = (fastOmegaDenominator S : ℚ) *
        ∑ j : Fin S.right.count, S.right.intercept j * (μ (Fin.natAdd S.left.count j) : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = (fastOmegaDenominator S : ℚ) * mixedRightCost S false μ := by
      simp [mixedRightCost]

private theorem fastOmegaIntScale_left_sum (S : MixedSpec) (μ : MixedFastIndex S) :
    (((∑ j : Fin S.left.count,
      fastOmegaIntScale (fastOmegaDenominator S) (S.left.intercept j) *
        (μ (Fin.castAdd S.right.count j) : ℤ)) : ℤ) : ℚ) =
      (fastOmegaDenominator S : ℚ) * mixedLeftCost S false μ := by
  calc
    _ = ∑ j : Fin S.left.count,
        ((fastOmegaIntScale (fastOmegaDenominator S) (S.left.intercept j) : ℤ) : ℚ) *
          (μ (Fin.castAdd S.right.count j) : ℚ) := by simp
    _ = ∑ j : Fin S.left.count,
        ((fastOmegaDenominator S : ℚ) * S.left.intercept j) *
          (μ (Fin.castAdd S.right.count j) : ℚ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [fastOmegaIntScale_cast (fastOmegaDenominator_left_dvd S j)]
    _ = (fastOmegaDenominator S : ℚ) *
        ∑ j : Fin S.left.count, S.left.intercept j * (μ (Fin.castAdd S.right.count j) : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = (fastOmegaDenominator S : ℚ) * mixedLeftCost S false μ := by
      simp [mixedLeftCost]

private theorem fastOmega_eq_inv_denominator (S : MixedSpec) :
    fastOmega S = 1 / (fastOmegaDenominator S : ℚ) := by
  simp [fastOmega, fastOmegaDenominator, Nat.cast_mul, Nat.cast_prod]

private theorem fastOmega_imbalance_multiple (S : MixedSpec) (μ : MixedFastIndex S) :
    ∃ q : ℤ, mixedChartImbalance S μ = fastOmega S * q := by
  let q : ℤ :=
    (∑ j : Fin S.right.count,
      fastOmegaIntScale (fastOmegaDenominator S) (S.right.intercept j) *
        (μ (Fin.natAdd S.left.count j) : ℤ)) -
    ∑ j : Fin S.left.count,
      fastOmegaIntScale (fastOmegaDenominator S) (S.left.intercept j) *
        (μ (Fin.castAdd S.right.count j) : ℤ)
  have hq : (q : ℚ) = (fastOmegaDenominator S : ℚ) * mixedChartImbalance S μ := by
    dsimp [q]
    rw [Int.cast_sub]
    rw [fastOmegaIntScale_right_sum, fastOmegaIntScale_left_sum]
    rw [mixedChartImbalance, mixedChartRightCharge, mixedChartLeftCharge]
    ring
  have hω := fastOmega_eq_inv_denominator S
  have hD : (fastOmegaDenominator S : ℚ) ≠ 0 := by
    exact_mod_cast (fastOmegaDenominator_pos S).ne'
  refine ⟨q, ?_⟩
  rw [hω, hq]
  field_simp [hD]


/-- A ratio separated from the charge lattices of all multiples up to the fiber order is pole-free for the charts of
that fiber order (at scalar zero). Source: `08-mixed.tex:546–570,815–820`. -/
theorem fastPoleFree_of_admissible (S : MixedSpec) (ν : ℝ) (c : ℂ) (hadm : (fastPoleLattices S ν).Admissible c) :
    mixedChartPoleFree S (fastFiberOrder ν) c 0 := by
  obtain ⟨δ, hδ, hsep⟩ := hadm
  intro μ l hl hlM heq
  obtain ⟨q, hq⟩ := fastOmega_imbalance_multiple S μ
  have hqC : (mixedChartImbalance S μ : ℂ) = ((fastOmega S : ℝ) : ℂ) * (q : ℂ) := by
    exact_mod_cast hq
  have hrel : (l : ℂ) * c + (mixedChartImbalance S μ : ℂ) = 0 := by
    linear_combination heq
  have hnat : 0 < l.natAbs := Int.natAbs_pos.mpr hl
  let i : Fin (fastFiberOrder ν) := ⟨l.natAbs - 1, by omega⟩
  have hmultiple : (fastPoleLattices S ν).multiple i = (l.natAbs : ℝ) := by
    simp only [fastPoleLattices]
    change ((l.natAbs - 1 : ℕ) : ℝ) + 1 = (l.natAbs : ℝ)
    rw [Nat.cast_sub (by omega : 1 ≤ l.natAbs)]
    simp
  have hperiod : (fastPoleLattices S ν).period i = (fastOmega S : ℝ) := rfl
  have hoffset : (fastPoleLattices S ν).offset i = 0 := rfl
  by_cases hpos : 0 ≤ l
  · have habs : ((l.natAbs : ℕ) : ℂ) = (l : ℂ) := by
      simp [abs_of_nonneg hpos]
    have hlat : ((fastPoleLattices S ν).multiple i : ℂ) * c -
        (((fastPoleLattices S ν).offset i + (fastPoleLattices S ν).period i * (-q) : ℝ) : ℂ) = 0 := by
      calc
        _ = (l : ℂ) * c + ((fastOmega S : ℝ) : ℂ) * (q : ℂ) := by
          rw [hmultiple, hperiod, hoffset]
          simp only [zero_add]
          push_cast
          rw [habs]
          ring
        _ = (l : ℂ) * c + (mixedChartImbalance S μ : ℂ) := by rw [← hqC]
        _ = 0 := hrel
    have hdist := hsep i (-q)
    simp only [Int.cast_neg] at hdist
    rw [hlat] at hdist
    simp at hdist
    linarith
  · have hnonpos : l ≤ 0 := le_of_not_ge hpos
    have habs : ((l.natAbs : ℕ) : ℂ) = -(l : ℂ) := by
      simp [abs_of_nonpos hnonpos]
    have hlat : ((fastPoleLattices S ν).multiple i : ℂ) * c -
        (((fastPoleLattices S ν).offset i + (fastPoleLattices S ν).period i * q : ℝ) : ℂ) = 0 := by
      calc
        _ = -((l : ℂ) * c) - ((fastOmega S : ℝ) : ℂ) * (q : ℂ) := by
          rw [hmultiple, hperiod, hoffset]
          simp only [zero_add]
          push_cast
          rw [habs]
          ring
        _ = -((l : ℂ) * c + (mixedChartImbalance S μ : ℂ)) := by rw [← hqC]; ring
        _ = 0 := by rw [hrel]; simp
    have hdist := hsep i q
    rw [hlat] at hdist
    simp at hdist
    linarith

end Hilbert16.MixedLayers
