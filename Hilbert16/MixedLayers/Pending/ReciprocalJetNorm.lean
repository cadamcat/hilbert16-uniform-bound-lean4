import Mathlib.Data.Nat.Choose.Multinomial
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

 /-- A polynomial derivative loss relative to the original reciprocal product. Source: `08-mixed.tex:546–565`.

Expand the finite jet; triangle inequality and norm products reduce to the sum of inverse-norm monomials. Bound it by the q-th power of their sum using the multinomial theorem and multinomial >=1 on piAntidiag. No nonzero premise is needed for this finite algebraic formula. Constants: degree q fixed; loss at most (card J times max inverse distance)^q, not a new per-factor gap loss. -/
theorem norm_reciprocalProductJet_le {I : Type*} [DecidableEq I]
    (J : Finset I) (d : I → ℂ) (q : ℕ) :
    ‖reciprocalProductJet J d q‖ ≤
      (∏ j ∈ J, ‖(d j)⁻¹‖) * (∑ j ∈ J, ‖(d j)⁻¹‖) ^ q := by
  let a : I → ℝ := fun j => ‖(d j)⁻¹‖
  let A := Finset.piAntidiag J q
  have hsum :
      ‖∑ u ∈ A, ∏ j ∈ J, ((d j)⁻¹) ^ u j‖ ≤
        ∑ u ∈ A, ∏ j ∈ J, a j ^ u j := by
    calc
      ‖∑ u ∈ A, ∏ j ∈ J, ((d j)⁻¹) ^ u j‖ ≤
          ∑ u ∈ A, ‖∏ j ∈ J, ((d j)⁻¹) ^ u j‖ := norm_sum_le _ _
      _ = ∑ u ∈ A, ∏ j ∈ J, a j ^ u j := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [norm_prod]
        apply Finset.prod_congr rfl
        intro j hj
        rw [norm_pow]
  have hmonomials :
      (∑ u ∈ A, ∏ j ∈ J, a j ^ u j) ≤ (∑ j ∈ J, a j) ^ q := by
    calc
      (∑ u ∈ A, ∏ j ∈ J, a j ^ u j) ≤
          ∑ u ∈ A, (Nat.multinomial J u : ℝ) * ∏ j ∈ J, a j ^ u j := by
        apply Finset.sum_le_sum
        intro u hu
        have hcoef : 1 ≤ Nat.multinomial J u :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.multinomial_pos J u))
        have hmono : 0 ≤ ∏ j ∈ J, a j ^ u j := by positivity
        calc
          ∏ j ∈ J, a j ^ u j = 1 * (∏ j ∈ J, a j ^ u j) := by ring
          _ ≤ (Nat.multinomial J u : ℝ) * ∏ j ∈ J, a j ^ u j :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcoef) hmono
      _ = (∑ j ∈ J, a j) ^ q :=
        (Finset.sum_pow_eq_sum_piAntidiag J a q).symm
  calc
    ‖reciprocalProductJet J d q‖ =
        (∏ j ∈ J, a j) * ‖∑ u ∈ A, ∏ j ∈ J, ((d j)⁻¹) ^ u j‖ := by
      simp [reciprocalProductJet, A, norm_mul, norm_pow, norm_neg, norm_one,
        norm_prod, a, mul_comm, mul_left_comm, mul_assoc]
    _ ≤ (∏ j ∈ J, a j) * (∑ j ∈ J, a j) ^ q := by
      exact mul_le_mul_of_nonneg_left (hsum.trans hmonomials) (by positivity)

end Hilbert16.MixedLayers
