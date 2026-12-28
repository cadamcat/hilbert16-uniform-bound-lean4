import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
/-! # Weighted coefficient sums of polynomials with nonnegative coefficients -/

noncomputable section

namespace Hilbert16.AdditiveB

open scoped BigOperators

/- Proof sketch. `MvPolynomial.eval y P = Σ_{a ∈ P.support} P.coeff a * ∏ⱼ y j ^ a j`
(`MvPolynomial.eval_eq'`). Terms of `s` outside the support are `0`; the remaining ones form
a subset of the support, and every term is nonnegative (`hP`, `hy`, `pow_nonneg`,
`Finset.prod_nonneg`), so `Finset.sum_le_sum_of_subset_of_nonneg`. -/
/-- A weighted sum over any finite set of coefficients of a polynomial with nonnegative
coefficients is at most its value at the (nonnegative) weights.
Source: `06-additive.tex:381–389`. -/
theorem sum_coeff_mul_le_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (hP : ∀ a, 0 ≤ P.coeff a)
    (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (s : Finset (Fin n →₀ ℕ)) :
    ∑ a ∈ s, P.coeff a * ∏ j, y j ^ a j ≤ MvPolynomial.eval y P := by
  have hterm : ∀ a : Fin n →₀ ℕ, 0 ≤ P.coeff a * ∏ j, y j ^ a j := by
    intro a
    refine mul_nonneg (hP a) ?_
    exact Finset.prod_nonneg fun j _ => pow_nonneg (hy j) (a j)
  have hdrop :
      ∑ a ∈ s ∩ P.support, P.coeff a * ∏ j, y j ^ a j =
        ∑ a ∈ s, P.coeff a * ∏ j, y j ^ a j := by
    refine Finset.sum_subset Finset.inter_subset_left ?_
    intro a ha hnot
    have ha0 : P.coeff a = 0 :=
      MvPolynomial.notMem_support_iff.mp fun hmem => hnot (Finset.mem_inter.mpr ⟨ha, hmem⟩)
    rw [ha0, zero_mul]
  rw [← hdrop, MvPolynomial.eval_eq']
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right ?_
  intro a _ _
  exact hterm a

end Hilbert16.AdditiveB
