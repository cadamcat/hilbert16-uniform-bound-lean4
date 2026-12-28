import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Complex.Basic
/-! # Coefficientwise majorants of powers of polynomials -/

noncomputable section

namespace Hilbert16.AdditiveA

open Polynomial

/- Proof sketch. (iii) induction on `k` with `Polynomial.coeff_mul` (sum over
`Finset.antidiagonal`) of nonnegative terms. (i) induction on `k`: `P ^ (k+1) = P ^ k * P`,
`coeff_mul`, `norm_sum_le`, `norm_mul`, and `mul_le_mul` with the hypotheses (nonnegativity of
`Q.coeff` follows from `norm_nonneg`, and of `(Q ^ k).coeff` from (iii)). (ii) `Q.eval r = Σ_{m ∈
Q.support} Q.coeff m * r ^ m` (`Polynomial.eval_eq_sum_range`, with
`Finset.range (Q.natDegree + 1)`); the sum over `range N` is a sub-sum (or equal on the common
range, the extra terms vanish) of nonnegative terms (`Finset.sum_le_sum_of_subset_of_nonneg`
after extending both to `range (max N (natDegree + 1))`). -/
private lemma coeff_pow_nonneg (Q : ℝ[X]) (hQ : ∀ j, 0 ≤ Q.coeff j) :
    ∀ k j, 0 ≤ (Q ^ k).coeff j := by
  intro k
  induction k with
  | zero =>
      intro j
      by_cases hj : j = 0 <;> simp [Polynomial.coeff_one, hj]
  | succ k ih =>
      intro j
      rw [pow_succ, Polynomial.coeff_mul]
      apply Finset.sum_nonneg
      intro x hx
      exact mul_nonneg (ih x.1) (hQ x.2)

private lemma coeff_pow_norm_le (P : ℂ[X]) (Q : ℝ[X])
    (hPQ : ∀ j, ‖P.coeff j‖ ≤ Q.coeff j) :
    ∀ k m, ‖(P ^ k).coeff m‖ ≤ (Q ^ k).coeff m := by
  intro k
  induction k with
  | zero =>
      intro m
      by_cases hm : m = 0 <;> simp [Polynomial.coeff_one, hm]
  | succ k ih =>
      intro m
      have hQ : ∀ j, 0 ≤ Q.coeff j := fun j => (norm_nonneg (P.coeff j)).trans (hPQ j)
      have hQpow : ∀ j, 0 ≤ (Q ^ k).coeff j := coeff_pow_nonneg Q hQ k
      simp only [pow_succ, Polynomial.coeff_mul]
      calc
        ‖∑ x ∈ Finset.antidiagonal m,
            (P ^ k).coeff x.1 * P.coeff x.2‖
            ≤ ∑ x ∈ Finset.antidiagonal m,
                ‖(P ^ k).coeff x.1 * P.coeff x.2‖ := norm_sum_le _ _
        _ ≤ ∑ x ∈ Finset.antidiagonal m,
                (Q ^ k).coeff x.1 * Q.coeff x.2 := by
              apply Finset.sum_le_sum
              intro x hx
              calc
                ‖(P ^ k).coeff x.1 * P.coeff x.2‖
                    = ‖(P ^ k).coeff x.1‖ * ‖P.coeff x.2‖ := norm_mul _ _
                _ ≤ (Q ^ k).coeff x.1 * Q.coeff x.2 :=
                    mul_le_mul (ih x.1) (hPQ x.2) (norm_nonneg _) (hQpow x.1)

/-- Powers of a complex polynomial are coefficientwise dominated by the powers of a real
majorant polynomial; partial evaluations of a polynomial with nonnegative coefficients at a
nonnegative point are below its value. -/
theorem poly_majorant_facts :
    (∀ (P : ℂ[X]) (Q : ℝ[X]), (∀ j, ‖P.coeff j‖ ≤ Q.coeff j) →
      ∀ k m, ‖(P ^ k).coeff m‖ ≤ (Q ^ k).coeff m) ∧
    (∀ Q : ℝ[X], (∀ j, 0 ≤ Q.coeff j) → ∀ k j, 0 ≤ (Q ^ k).coeff j) ∧
    (∀ Q : ℝ[X], (∀ j, 0 ≤ Q.coeff j) → ∀ r : ℝ, 0 ≤ r → ∀ N,
      ∑ m ∈ Finset.range N, Q.coeff m * r ^ m ≤ Q.eval r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P Q hPQ k m
    exact coeff_pow_norm_le P Q hPQ k m
  · intro Q hQ k j
    exact coeff_pow_nonneg Q hQ k j
  · intro Q hQ r hr N
    let f : ℕ → ℝ := fun m => Q.coeff m * r ^ m
    have hf : ∀ m, 0 ≤ f m := fun m => mul_nonneg (hQ m) (pow_nonneg hr m)
    have hEq : (∑ m ∈ Finset.range N, f m) =
        ∑ m ∈ Finset.range N ∩ Q.support, f m := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro m hm hnot
      have hmNot : m ∉ Q.support := by
        intro hmem
        exact hnot (Finset.mem_inter.mpr ⟨hm, hmem⟩)
      have hmzero : Q.coeff m = 0 := by
        by_contra hne
        exact hmNot (Polynomial.mem_support_iff.mpr hne)
      simp [f, hmzero]
    have heval : Q.eval r = ∑ m ∈ Q.support, f m := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    calc
      ∑ m ∈ Finset.range N, Q.coeff m * r ^ m =
          ∑ m ∈ Finset.range N ∩ Q.support, f m := hEq
      _ ≤ ∑ m ∈ Q.support, f m := by
        apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        intro m hm hnot
        exact hf m
      _ = Q.eval r := heval.symm

end Hilbert16.AdditiveA
