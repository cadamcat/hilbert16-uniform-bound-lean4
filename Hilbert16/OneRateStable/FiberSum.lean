import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateStable.Arrays
import Hilbert16.OneRateStable.Majorant
/-!
# Fiber sums of the weighted majorants

Summing the fiber degree of the weighted coefficient majorants against the
fiber radius turns the two-index recursion into a one-index recursion.
-/

noncomputable section

namespace Hilbert16.OneRateStable

open Set Finset
open scoped ENNReal
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Fiber sum of the weighted coefficient majorants at the radius `t`. -/
def fiberSum (S : StableSpec) (t : ℝ≥0∞) (j : ℕ) : ℝ≥0∞ := fiberEval t (coeffMajorant S) j

theorem fiberSum_zero_le (S : StableSpec) (t : ℝ≥0∞) : fiberSum S t 0 ≤ t := by
  unfold fiberSum fiberEval
  calc ∑' m, coeffMajorant S 0 m * t ^ m ≤ ∑' m, (if m = 1 then (1 : ℝ≥0∞) else 0) * t ^ m :=
        ENNReal.tsum_le_tsum fun m => mul_le_mul_left (coeffMajorant_zero_le S m) _
    _ = t := by
        rw [tsum_eq_single 1]
        · simp
        · intro m hm
          simp [hm]

theorem coeffMajorant_le_fiberSum (S : StableSpec) (t : ℝ≥0∞) (n : ℕ) :
    coeffMajorant S n 0 ≤ fiberSum S t n := by
  unfold fiberSum fiberEval
  calc coeffMajorant S n 0 = coeffMajorant S n 0 * t ^ 0 := by simp
    _ ≤ _ := ENNReal.le_tsum (f := fun m => coeffMajorant S n m * t ^ m) 0

theorem slopeMajorant_le_fiberSum (S : StableSpec) (t : ℝ≥0∞) (r : ℕ) :
    slopeMajorant S r ≤ ∑' k : ℕ, ENNReal.ofReal ((k + 1) * S.field.bound /
      (S.stateRadius / 2) ^ (k + 1)) * pow1 (fiberSum S t) k r := by
  refine (slopeMajorant_le S r).trans (le_trans ?_ (ENNReal.sum_le_tsum (range (r + 1))))
  gcongr with k _
  rw [pow2_fiber_zero]
  exact pow1_mono (fun n _ => coeffMajorant_le_fiberSum S t n) k

theorem fiberSum_succ_le (S : StableSpec) (t : ℝ≥0∞) (j : ℕ) :
    fiberSum S t (j + 1) ≤ ENNReal.ofReal (3 * (j + 2)) * fiberSum S t j +
      2 * ENNReal.ofReal S.timeSlack * ∑ r ∈ range (j + 1),
        slopeMajorant S r * fiberSum S t (j - r) +
      ENNReal.ofReal S.timeSlack * ∑' r : ℕ, ENNReal.ofReal
        (S.field.bound / (S.stateRadius / 2) ^ r) * pow1 (fiberSum S t) r j := by
  set c := ENNReal.ofReal (3 * ((j : ℝ) + 2)) with hc
  set D := ENNReal.ofReal S.timeSlack with hD
  set g : ℕ → ℝ≥0∞ := fun r => ENNReal.ofReal (S.field.bound / (S.stateRadius / 2) ^ r)
    with hg
  have hpt : ∀ m, coeffMajorant S (j + 1) m * t ^ m ≤
      c * (coeffMajorant S j m * t ^ m) +
      2 * D * ∑ r ∈ range (j + 1), slopeMajorant S r * (coeffMajorant S (j - r) m * t ^ m) +
      D * ∑' r, g r * (pow2 (coeffMajorant S) r j m * t ^ m) := by
    intro m
    by_cases hm : m = 1
    · subst hm
      rw [coeffMajorant_succ_one, zero_mul]
      exact bot_le
    · have h := coeffMajorant_succ_le S j hm
      have h2 : ∑ r ∈ range (j + m + 1), g r * pow2 (coeffMajorant S) r j m ≤
          ∑' r, g r * pow2 (coeffMajorant S) r j m := ENNReal.sum_le_tsum _
      calc coeffMajorant S (j + 1) m * t ^ m ≤ (c * coeffMajorant S j m +
            2 * D * ∑ r ∈ range (j + 1), slopeMajorant S r * coeffMajorant S (j - r) m +
            D * ∑' r, g r * pow2 (coeffMajorant S) r j m) * t ^ m := by
            gcongr
            exact h.trans (by gcongr)
        _ = _ := by
            simp only [add_mul, mul_assoc, sum_mul, ← ENNReal.tsum_mul_right]
  have hpow : ∀ r, ∑' m, pow2 (coeffMajorant S) r j m * t ^ m = pow1 (fiberSum S t) r j :=
    fun r => fiberEval_pow2 t (coeffMajorant S) r j
  calc fiberSum S t (j + 1) = ∑' m, coeffMajorant S (j + 1) m * t ^ m := rfl
    _ ≤ ∑' m, (c * (coeffMajorant S j m * t ^ m) +
        2 * D * ∑ r ∈ range (j + 1), slopeMajorant S r * (coeffMajorant S (j - r) m * t ^ m) +
        D * ∑' r, g r * (pow2 (coeffMajorant S) r j m * t ^ m)) := ENNReal.tsum_le_tsum hpt
    _ = c * fiberSum S t j + 2 * D * ∑ r ∈ range (j + 1),
        slopeMajorant S r * fiberSum S t (j - r) +
        D * ∑' r, g r * pow1 (fiberSum S t) r j := by
        rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
          ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
          ENNReal.tsum_comm]
        simp only [ENNReal.tsum_mul_left, hpow]
        rfl

end Hilbert16.OneRateStable
