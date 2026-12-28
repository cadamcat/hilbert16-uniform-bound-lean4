import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Hilbert16.Preparation.Statements
/-!
# Quantitative divided differences of homogeneous polynomials

The difference of two diagonal values of a multilinear map factors through
the difference of the points. Telescoping over the slots gives a factor
whose operator norm grows at most linearly with the degree.
-/

namespace Hilbert16.Preparation

open scoped BigOperators

/-- A homogeneous polynomial has a multilinear divided difference with a linear degree bound. -/
theorem exists_homogeneousDividedDifference {n d : ℕ}
    (p : Space n [×(d + 1)]→L[ℝ] ℝ) :
    ∃ q : (Space n × Space n) [×d]→L[ℝ] (Space n →L[ℝ] ℝ),
      ‖q‖ ≤ ((d + 1 : ℕ) : ℝ) * ‖p‖ ∧
      ∀ x y : Space n,
        p (fun _ => y) - p (fun _ => x) =
          q (fun _ => (x, y)) (y - x) := by
  let C (i : Fin (d + 1)) (j : Fin d) :
      (Space n × Space n) →L[ℝ] Space n :=
    if i.succAbove j < i then ContinuousLinearMap.snd ℝ (Space n) (Space n)
    else ContinuousLinearMap.fst ℝ (Space n) (Space n)
  let q (i : Fin (d + 1)) :
      (Space n × Space n) [×d]→L[ℝ] (Space n →L[ℝ] ℝ) :=
    (p.curryMid i).flipMultilinear.compContinuousLinearMap (C i)
  have hC (i : Fin (d + 1)) (j : Fin d) : ‖C i j‖ ≤ 1 := by
    dsimp only [C]
    split_ifs
    · exact ContinuousLinearMap.norm_snd_le ..
    · exact ContinuousLinearMap.norm_fst_le ..
  have hq (i : Fin (d + 1)) : ‖q i‖ ≤ ‖p‖ := by
    have hflip : ‖(p.curryMid i).flipMultilinear‖ ≤ ‖p.curryMid i‖ := by
      apply MultilinearMap.mkContinuous_norm_le
      exact norm_nonneg _
    calc
      ‖q i‖ ≤ ‖(p.curryMid i).flipMultilinear‖ * ∏ j, ‖C i j‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ ‖(p.curryMid i).flipMultilinear‖ * 1 :=
        mul_le_mul_of_nonneg_left
          (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hC i j))
          (norm_nonneg ((p.curryMid i).flipMultilinear))
      _ ≤ ‖p‖ := by
        simpa only [mul_one, ContinuousMultilinearMap.norm_curryMid] using hflip
  refine ⟨∑ i, q i, ?_, ?_⟩
  · calc
      ‖∑ i, q i‖ ≤ ∑ i, ‖q i‖ := norm_sum_le Finset.univ q
      _ ≤ ∑ _ : Fin (d + 1), ‖p‖ := Finset.sum_le_sum fun i _ => hq i
      _ = ((d + 1 : ℕ) : ℝ) * ‖p‖ := by simp
  · intro x y
    calc
      p (fun _ => y) - p (fun _ => x) =
          ∑ i : Fin (d + 1), p (fun j => if j < i then y else if i = j then y - x else x) := by
        simpa only [Finset.piecewise_univ, Finset.mem_univ, true_implies,
          ContinuousMultilinearMap.coe_coe] using
          p.toMultilinearMap.map_sub_map_piecewise (fun _ => y) (fun _ => x) Finset.univ
      _ = (∑ i, q i) (fun _ => (x, y)) (y - x) := by
        simp only [sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        change p (fun j => if j < i then y else if i = j then y - x else x) =
          p (i.insertNth (y - x) (fun j => C i j (x, y)))
        apply congrArg p
        funext j
        refine Fin.succAboveCases i ?_ (fun k => ?_) j
        · simp
        · by_cases hlt : i.succAbove k < i <;>
            simp only [C, hlt, if_true, if_false, Fin.ne_succAbove,
              Fin.insertNth_apply_succAbove] <;> rfl

end Hilbert16.Preparation
