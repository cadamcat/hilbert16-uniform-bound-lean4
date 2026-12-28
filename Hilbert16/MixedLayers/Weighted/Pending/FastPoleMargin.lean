import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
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

private theorem fastPoleMargin_scale_cast {D : ℕ} {r : ℚ} (h : r.den ∣ D) :
    ((r.num * ((D / r.den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * r := by
  obtain ⟨c, hc⟩ := h
  have hpos : 0 < r.den := r.den_pos
  rw [hc, Nat.mul_div_cancel_left c hpos]
  push_cast
  rw [show (r.den : ℚ) * c * r = c * (r * r.den) by ring, Rat.mul_den_eq_num]
  ring

private theorem fastPoleMargin_imbalance_multiple (S : MixedSpec) (μ : MixedFastIndex S) :
    ∃ q : ℤ, mixedChartImbalance S μ = fastOmega S * q := by
  let D : ℕ := (∏ j, (S.left.intercept j).den) * ∏ j, (S.right.intercept j).den
  let scale : ℚ → ℤ := fun r => r.num * ((D / r.den : ℕ) : ℤ)
  have hDpos : 0 < D := by
    dsimp [D]
    exact Nat.mul_pos
      (Finset.prod_pos fun j _ => (S.left.intercept j).den_pos)
      (Finset.prod_pos fun j _ => (S.right.intercept j).den_pos)
  have hleft_dvd (j : Fin S.left.count) : (S.left.intercept j).den ∣ D := by
    dsimp [D]
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  have hright_dvd (j : Fin S.right.count) : (S.right.intercept j).den ∣ D := by
    dsimp [D]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  have hright_sum :
      (((∑ j : Fin S.right.count,
        scale (S.right.intercept j) * (μ (Fin.natAdd S.left.count j) : ℤ)) : ℤ) : ℚ) =
        (D : ℚ) * mixedRightCost S false μ := by
    calc
      _ = ∑ j : Fin S.right.count,
          ((scale (S.right.intercept j) : ℤ) : ℚ) *
            (μ (Fin.natAdd S.left.count j) : ℚ) := by simp
      _ = ∑ j : Fin S.right.count,
          ((D : ℚ) * S.right.intercept j) *
            (μ (Fin.natAdd S.left.count j) : ℚ) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [fastPoleMargin_scale_cast (hright_dvd j)]
      _ = (D : ℚ) *
          ∑ j : Fin S.right.count, S.right.intercept j *
            (μ (Fin.natAdd S.left.count j) : ℚ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = (D : ℚ) * mixedRightCost S false μ := by simp [mixedRightCost]
  have hleft_sum :
      (((∑ j : Fin S.left.count,
        scale (S.left.intercept j) * (μ (Fin.castAdd S.right.count j) : ℤ)) : ℤ) : ℚ) =
        (D : ℚ) * mixedLeftCost S false μ := by
    calc
      _ = ∑ j : Fin S.left.count,
          ((scale (S.left.intercept j) : ℤ) : ℚ) *
            (μ (Fin.castAdd S.right.count j) : ℚ) := by simp
      _ = ∑ j : Fin S.left.count,
          ((D : ℚ) * S.left.intercept j) *
            (μ (Fin.castAdd S.right.count j) : ℚ) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [fastPoleMargin_scale_cast (hleft_dvd j)]
      _ = (D : ℚ) *
          ∑ j : Fin S.left.count, S.left.intercept j *
            (μ (Fin.castAdd S.right.count j) : ℚ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = (D : ℚ) * mixedLeftCost S false μ := by simp [mixedLeftCost]
  have hω : fastOmega S = 1 / (D : ℚ) := by
    simp [fastOmega, D, Nat.cast_mul, Nat.cast_prod]
  let q : ℤ :=
    (∑ j : Fin S.right.count,
      scale (S.right.intercept j) * (μ (Fin.natAdd S.left.count j) : ℤ)) -
    ∑ j : Fin S.left.count,
      scale (S.left.intercept j) * (μ (Fin.castAdd S.right.count j) : ℤ)
  have hq : (q : ℚ) = (D : ℚ) * mixedChartImbalance S μ := by
    dsimp [q]
    rw [Int.cast_sub]
    rw [hright_sum, hleft_sum]
    rw [mixedChartImbalance, mixedChartRightCharge, mixedChartLeftCharge]
    ring
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  refine ⟨q, ?_⟩
  rw [hω, hq]
  field_simp [hD]

/-- A ratio separated by `δ` from the charge lattices of all multiples up to the fiber order has chart pole margin
`δ` (at scalar zero). Source: `08-mixed.tex:546–570,815–820`. -/
theorem fastPoleMargin_of_separated (S : MixedSpec) (ν : ℝ) (c : ℂ) (δ : ℝ)
    (hsep : (fastPoleLattices S ν).Separated c δ) :
    ∀ (μ : MixedFastIndex S) (l : ℤ), l ≠ 0 → l.natAbs ≤ fastFiberOrder ν →
      δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - 0)‖ := by
  intro μ l hl hlM
  obtain ⟨q, hq⟩ := fastPoleMargin_imbalance_multiple S μ
  have hqC : (mixedChartImbalance S μ : ℂ) = ((fastOmega S : ℝ) : ℂ) * (q : ℂ) := by
    exact_mod_cast hq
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
        (((fastPoleLattices S ν).offset i + (fastPoleLattices S ν).period i * (-q) : ℝ) : ℂ) =
          (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - 0) := by
      calc
        _ = (l : ℂ) * c + ((fastOmega S : ℝ) : ℂ) * (q : ℂ) := by
          rw [hmultiple, hperiod, hoffset]
          simp only [zero_add]
          push_cast
          rw [habs]
          ring
        _ = (l : ℂ) * c + (mixedChartImbalance S μ : ℂ) := by rw [hqC]
        _ = (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - 0) := by simp; ring
    have hdist := hsep i (-q)
    simp only [Int.cast_neg] at hdist
    rw [hlat] at hdist
    exact hdist
  · have hnonpos : l ≤ 0 := le_of_not_ge hpos
    have habs : ((l.natAbs : ℕ) : ℂ) = -(l : ℂ) := by
      simp [abs_of_nonpos hnonpos]
    have hlat : ((fastPoleLattices S ν).multiple i : ℂ) * c -
        (((fastPoleLattices S ν).offset i + (fastPoleLattices S ν).period i * q : ℝ) : ℂ) =
          -((mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - 0)) := by
      calc
        _ = -((l : ℂ) * c) - ((fastOmega S : ℝ) : ℂ) * (q : ℂ) := by
          rw [hmultiple, hperiod, hoffset]
          simp only [zero_add]
          push_cast
          rw [habs]
          ring
        _ = -((l : ℂ) * c + (mixedChartImbalance S μ : ℂ)) := by rw [hqC]; ring
        _ = -((mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - 0)) := by simp; ring
    have hdist := hsep i q
    rw [hlat, norm_neg] at hdist
    exact hdist

end Hilbert16.MixedLayers
