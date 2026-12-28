import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ForestCosts
import Hilbert16.MixedLayers.Forests
/-!
# Fast decay of the event rates
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private theorem mixedLeftAction_rate_sum (S : MixedSpec) {L W : ℝ} (hL : L ≠ 0)
    (μ : MixedFastIndex S) :
    mixedLeftAction S L W μ =
      ∑ j : Fin S.left.count,
        (S.left.rate (W / L) j * (μ (Fin.castAdd S.right.count j) : ℝ)) * L := by
  unfold mixedLeftAction mixedLeftCost MixedRateList.rate
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  field_simp [hL]
  simp only [ite_true]
  ring_nf

private theorem mixedRightAction_rate_sum (S : MixedSpec) {L W : ℝ} (hL : L ≠ 0)
    (μ : MixedFastIndex S) :
    mixedRightAction S L W μ =
      ∑ j : Fin S.right.count,
        (S.right.rate (W / L) j * (μ (Fin.natAdd S.left.count j) : ℝ)) * L := by
  unfold mixedRightAction mixedRightCost MixedRateList.rate
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  field_simp [hL]
  simp only [ite_true]
  ring_nf

private theorem norm_mixedFastMonomial_le (S : MixedSpec) (x : MixedCoefficientPoint S)
    {a : ℝ} (ha₁ : ‖x.1‖ ≤ a) (ha₂ : ‖x.2.1‖ ≤ a)
    (μ : MixedFastIndex S) :
    ‖fastMonomial (Fin.append x.1 x.2.1) μ‖ ≤ a ^ additiveFastDegree μ := by
  have ha : 0 ≤ a := le_trans (norm_nonneg _) ha₁
  have hcoord : ∀ i, ‖Fin.append x.1 x.2.1 i‖ ≤ a := by
    intro i
    refine Fin.addCases (motive := fun i => ‖Fin.append x.1 x.2.1 i‖ ≤ a) ?_ ?_ i
    · intro j
      simpa only [Fin.append_left] using (norm_le_pi_norm x.1 j).trans ha₁
    · intro j
      simpa only [Fin.append_right] using (norm_le_pi_norm x.2.1 j).trans ha₂
  calc
    ‖fastMonomial (Fin.append x.1 x.2.1) μ‖ =
        ∏ i : Fin (S.left.count + S.right.count),
          ‖Fin.append x.1 x.2.1 i‖ ^ μ i := by
            simp [fastMonomial, norm_prod, norm_pow]
    _ ≤ ∏ i : Fin (S.left.count + S.right.count), a ^ μ i := by
          apply Finset.prod_le_prod₀
          · intro i hi
            exact pow_nonneg (norm_nonneg _) _
          · intro i hi
            exact pow_le_pow_left₀ (norm_nonneg _) (hcoord i) _
    _ = a ^ additiveFastDegree μ := by
          rw [Finset.prod_pow_eq_pow_sum]
          rfl

/- Proof sketch. Unfold `mixedEventRate`; `‖(L : ℂ)‖ = L`. The amplitude monomial has norm
`∏ ‖(Fin.append x.1 x.2.1) i‖^{μ i} ≤ a ^ additiveFastDegree μ` (each coordinate is at most the
sup norm, `norm_le_pi_norm`, `Fin.append_left/right`, `Finset.prod_pow_eq_pow_sum`). For the
exponential: with `ρ_i = rate_i(W/L)`, `mixedLeftAction S L W μ = ∑ μ_i ρ_i L` (as in
`fastMonomial_mixedProfiles`, `L ≠ 0`), similarly on the right; all terms are `≥ 0`
(positive rates, `L > 0`, `0 ≤ s ≤ 1`). Since `p.1` is fast (`IsMixedFast`), some fast left
`j` has `μ_j ≥ 1`, so the left action is `≥ ρ_j L > (fastLower/2) L` and
`exp (-(Λ s + R (1 - s))) ≤ exp (-(fastLower/2 * L * s))`; or symmetrically on the right with
`(1 - s)`. Either way it is at most the sum of the two exponentials (`Real.exp_le_exp`,
`le_add_of_nonneg_right`, `Real.exp_pos`). -/
/-- An event rate is bounded by its coefficient, the amplitude power, and the two fast
profile exponentials. -/
theorem norm_mixedEventRate_le (S : MixedSpec) {L W : ℝ} (hL : 0 < L)
    (hrl : ∀ j, 0 < S.left.rate (W / L) j) (hrr : ∀ j, 0 < S.right.rate (W / L) j)
    (hfl : ∀ j ∈ S.left.fast, S.fastLower / 2 < S.left.rate (W / L) j)
    (hfr : ∀ j ∈ S.right.fast, S.fastLower / 2 < S.right.rate (W / L) j)
    (x : MixedCoefficientPoint S) {a : ℝ} (ha₁ : ‖x.1‖ ≤ a) (ha₂ : ‖x.2.1‖ ≤ a)
    (p : MixedEventLabel S) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖mixedEventRate S L W x p s‖ ≤
      L * (‖mixedEventCoefficient S p.1.1 p.2 x‖ * a ^ additiveFastDegree p.1.1) *
        (Real.exp (-(S.fastLower / 2 * L * s)) + Real.exp (-(S.fastLower / 2 * L * (1 - s)))) := by
  have ha : 0 ≤ a := le_trans (norm_nonneg _) ha₁
  have hmono := norm_mixedFastMonomial_le S x ha₁ ha₂ p.1.1
  have hs0 : 0 ≤ s := hs.1
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have hleft_nonneg : 0 ≤ mixedLeftAction S L W p.1.1 := by
    rw [mixedLeftAction_rate_sum S hL.ne' p.1.1]
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (hrl j).le (Nat.cast_nonneg _)) hL.le
  have hright_nonneg : 0 ≤ mixedRightAction S L W p.1.1 := by
    rw [mixedRightAction_rate_sum S hL.ne' p.1.1]
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (hrr j).le (Nat.cast_nonneg _)) hL.le
  have hexp_bound :
      Real.exp (-(mixedLeftAction S L W p.1.1 * s +
        mixedRightAction S L W p.1.1 * (1 - s))) ≤
        Real.exp (-(S.fastLower / 2 * L * s)) +
          Real.exp (-(S.fastLower / 2 * L * (1 - s))) := by
    rcases p.1.2 with ⟨j, hjfast, hjpos⟩ | ⟨j, hjfast, hjpos⟩
    · have hμpos : 0 < (p.1.1 (Fin.castAdd S.right.count j) : ℝ) := by exact_mod_cast hjpos
      have hμone : 1 ≤ (p.1.1 (Fin.castAdd S.right.count j) : ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hjpos))
      have halpha : 0 < S.fastLower / 2 := div_pos S.fastLower_positive (by norm_num)
      have hterm : (S.fastLower / 2 * L) <
          (S.left.rate (W / L) j * (p.1.1 (Fin.castAdd S.right.count j) : ℝ)) * L := by
        apply mul_lt_mul_of_pos_right _ hL
        calc
          S.fastLower / 2 = (S.fastLower / 2) * 1 := by ring
          _ ≤ (S.fastLower / 2) * (p.1.1 (Fin.castAdd S.right.count j) : ℝ) :=
            mul_le_mul_of_nonneg_left hμone halpha.le
          _ < S.left.rate (W / L) j *
              (p.1.1 (Fin.castAdd S.right.count j) : ℝ) :=
            mul_lt_mul_of_pos_right (hfl j hjfast) hμpos
      have hsum :
          (S.left.rate (W / L) j * (p.1.1 (Fin.castAdd S.right.count j) : ℝ)) * L ≤
            mixedLeftAction S L W p.1.1 := by
        rw [mixedLeftAction_rate_sum S hL.ne' p.1.1]
        exact Finset.single_le_sum (f := fun i =>
            (S.left.rate (W / L) i * (p.1.1 (Fin.castAdd S.right.count i) : ℝ)) * L)
          (fun i hi => mul_nonneg (mul_nonneg (hrl i).le
            (Nat.cast_nonneg (p.1.1 (Fin.castAdd S.right.count i)))) hL.le)
          (Finset.mem_univ j)
      have hleft : S.fastLower / 2 * L ≤ mixedLeftAction S L W p.1.1 :=
        (le_of_lt hterm).trans hsum
      have harg : S.fastLower / 2 * L * s ≤
          mixedLeftAction S L W p.1.1 * s +
            mixedRightAction S L W p.1.1 * (1 - s) := by
        have h₁ := mul_le_mul_of_nonneg_right hleft hs0
        have h₂ := mul_nonneg hright_nonneg hs1
        linarith
      calc
        _ ≤ Real.exp (-(S.fastLower / 2 * L * s)) :=
          Real.exp_le_exp.mpr (neg_le_neg harg)
        _ ≤ _ := le_add_of_nonneg_right (Real.exp_nonneg _)
    · have hμpos : 0 < (p.1.1 (Fin.natAdd S.left.count j) : ℝ) := by exact_mod_cast hjpos
      have hμone : 1 ≤ (p.1.1 (Fin.natAdd S.left.count j) : ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hjpos))
      have halpha : 0 < S.fastLower / 2 := div_pos S.fastLower_positive (by norm_num)
      have hterm : (S.fastLower / 2 * L) <
          (S.right.rate (W / L) j * (p.1.1 (Fin.natAdd S.left.count j) : ℝ)) * L := by
        apply mul_lt_mul_of_pos_right _ hL
        calc
          S.fastLower / 2 = (S.fastLower / 2) * 1 := by ring
          _ ≤ (S.fastLower / 2) * (p.1.1 (Fin.natAdd S.left.count j) : ℝ) :=
            mul_le_mul_of_nonneg_left hμone halpha.le
          _ < S.right.rate (W / L) j *
              (p.1.1 (Fin.natAdd S.left.count j) : ℝ) :=
            mul_lt_mul_of_pos_right (hfr j hjfast) hμpos
      have hsum :
          (S.right.rate (W / L) j * (p.1.1 (Fin.natAdd S.left.count j) : ℝ)) * L ≤
            mixedRightAction S L W p.1.1 := by
        rw [mixedRightAction_rate_sum S hL.ne' p.1.1]
        exact Finset.single_le_sum (f := fun i =>
            (S.right.rate (W / L) i * (p.1.1 (Fin.natAdd S.left.count i) : ℝ)) * L)
          (fun i hi => mul_nonneg (mul_nonneg (hrr i).le
            (Nat.cast_nonneg (p.1.1 (Fin.natAdd S.left.count i)))) hL.le)
          (Finset.mem_univ j)
      have hright : S.fastLower / 2 * L ≤ mixedRightAction S L W p.1.1 :=
        (le_of_lt hterm).trans hsum
      have harg : S.fastLower / 2 * L * (1 - s) ≤
          mixedLeftAction S L W p.1.1 * s +
            mixedRightAction S L W p.1.1 * (1 - s) := by
        have h₁ := mul_le_mul_of_nonneg_right hright hs1
        have h₂ := mul_nonneg hleft_nonneg hs0
        linarith
      calc
        _ ≤ Real.exp (-(S.fastLower / 2 * L * (1 - s))) :=
          Real.exp_le_exp.mpr (neg_le_neg harg)
        _ ≤ _ := le_add_of_nonneg_left (Real.exp_nonneg _)
  have hnorm :
      ‖mixedEventRate S L W x p s‖ =
        L * ‖mixedEventCoefficient S p.1.1 p.2 x‖ *
          ‖fastMonomial (Fin.append x.1 x.2.1) p.1.1‖ *
            Real.exp (-(mixedLeftAction S L W p.1.1 * s +
              mixedRightAction S L W p.1.1 * (1 - s))) := by
    simp only [mixedEventRate, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos hL, abs_of_pos (Real.exp_pos _)]
  rw [hnorm]
  calc
    L * ‖mixedEventCoefficient S p.1.1 p.2 x‖ *
        ‖fastMonomial (Fin.append x.1 x.2.1) p.1.1‖ *
          Real.exp (-(mixedLeftAction S L W p.1.1 * s +
            mixedRightAction S L W p.1.1 * (1 - s))) ≤
      L * ‖mixedEventCoefficient S p.1.1 p.2 x‖ *
        a ^ additiveFastDegree p.1.1 *
          Real.exp (-(mixedLeftAction S L W p.1.1 * s +
            mixedRightAction S L W p.1.1 * (1 - s))) := by
          gcongr
    _ ≤ L * ‖mixedEventCoefficient S p.1.1 p.2 x‖ *
        a ^ additiveFastDegree p.1.1 *
          (Real.exp (-(S.fastLower / 2 * L * s)) +
            Real.exp (-(S.fastLower / 2 * L * (1 - s)))) := by
          gcongr
    _ = L * (‖mixedEventCoefficient S p.1.1 p.2 x‖ *
        a ^ additiveFastDegree p.1.1) *
          (Real.exp (-(S.fastLower / 2 * L * s)) +
            Real.exp (-(S.fastLower / 2 * L * (1 - s)))) := by ring

end Hilbert16.MixedLayers
