import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.FringeDeterminationClose
/-! # Scaling the descending budget preserves its small factor -/

noncomputable section

open Classical
open scoped BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

/-- Multiplying a nonnegative background budget by a number in [0,1]
shrinks every descending gap budget by at least the same factor. -/
theorem rateGapBudget_mul_le {m k : ℕ} (F : FlagSignature m k)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (scaleNorm : Fin m → ℝ) (hscale : ∀ l, 0 ≤ scaleNorm l) (i : Fin m) :
    rateGapBudget F (δ * M) scaleNorm i ≤ δ * rateGapBudget F M scaleNorm i := by
  apply (measure fun l : Fin m => m - l.val).wf.induction i
  intro i ih
  by_cases hfree : i ∈ Set.range F.freeNode
  · rw [rateGapBudget_free F (δ * M) scaleNorm hfree,
      rateGapBudget_free F M scaleNorm hfree, mul_zero]
  · rw [rateGapBudget_dependent F (δ * M) scaleNorm hfree,
      rateGapBudget_dependent F M scaleNorm hfree]
    let a := (∑ l ∈ Finset.univ.filter (i < ·),
      ‖(F.coefficient i l : ℂ)‖ * rateGapBudget F (δ * M) scaleNorm l) + δ * M
    let b := (∑ l ∈ Finset.univ.filter (i < ·),
      ‖(F.coefficient i l : ℂ)‖ * rateGapBudget F M scaleNorm l) + M
    have hb : 0 ≤ b := add_nonneg
      (Finset.sum_nonneg fun l _ => mul_nonneg (norm_nonneg _)
        (rateGapBudget_nonneg F scaleNorm hM hscale l)) hM
    have ha : 0 ≤ a := add_nonneg
      (Finset.sum_nonneg fun l _ => mul_nonneg (norm_nonneg _)
        (rateGapBudget_nonneg F scaleNorm (mul_nonneg hδ hM) hscale l)) (mul_nonneg hδ hM)
    have hab : a ≤ δ * b := by
      dsimp [a, b]
      rw [mul_add, Finset.mul_sum]
      refine add_le_add ?_ le_rfl
      apply Finset.sum_le_sum
      intro l hl
      have hil := (Finset.mem_filter.mp hl).2
      have hrel : (measure fun l : Fin m => m - l.val).rel l i :=
        Nat.sub_lt_sub_left i.isLt hil
      exact (mul_le_mul_of_nonneg_left (ih l hrel) (norm_nonneg _)).trans_eq (by ring)
    have hab' : a ≤ b := hab.trans (mul_le_of_le_one_left hb hδ1)
    change scaleNorm i * (a * Real.exp a) ≤ δ * (scaleNorm i * (b * Real.exp b))
    calc
      _ ≤ scaleNorm i * ((δ * b) * Real.exp b) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hab (Real.exp_le_exp.mpr hab')
          (Real.exp_nonneg _) (mul_nonneg hδ hb)) (hscale i)
      _ = _ := by ring

end Hilbert16.ExponentialMonomial
