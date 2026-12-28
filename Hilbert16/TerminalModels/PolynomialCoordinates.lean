import Mathlib.Algebra.MvPolynomial.Degrees
import Hilbert16.TerminalModels.ConnectorKernels
/-! # Finite coefficient coordinates for planar polynomials -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint

def bivariateExponent (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem bivariateExponent_zero (i j : ℕ) : bivariateExponent i j 0 = i := by
  simp [bivariateExponent]

@[simp] theorem bivariateExponent_one (i j : ℕ) : bivariateExponent i j 1 = j := by
  simp [bivariateExponent]

theorem bivariateExponent_reconstruct (s : Fin 2 →₀ ℕ) :
    bivariateExponent (s 0) (s 1) = s := by
  ext k
  fin_cases k <;> simp

@[simp] theorem bivariateExponent_eq_iff (i j k l : ℕ) :
    bivariateExponent i j = bivariateExponent k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun s : Fin 2 →₀ ℕ => s 0) h,
      by simpa using congrArg (fun s : Fin 2 →₀ ℕ => s 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A total-degree bound gives a fixed finite rectangular coefficient tuple. -/
theorem polynomial_eq_rectangular_sum (d : ℕ) (p : MvPolynomial (Fin 2) ℝ)
    (hp : p.totalDegree ≤ d) :
    p = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      MvPolynomial.monomial (bivariateExponent i j) (p.coeff (bivariateExponent i j)) := by
  classical
  ext s
  by_cases hs : s 0 ≤ d ∧ s 1 ≤ d
  · let i : Fin (d + 1) := ⟨s 0, Nat.lt_succ_of_le hs.1⟩
    let j : Fin (d + 1) := ⟨s 1, Nat.lt_succ_of_le hs.2⟩
    have heq : s = bivariateExponent i j := (bivariateExponent_reconstruct s).symm
    rw [heq]
    simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      bivariateExponent_eq_iff, Fin.val_inj, ite_and]
  · have hzero : p.coeff s = 0 := by
      apply MvPolynomial.notMem_support_iff.mp
      intro hmem
      apply hs
      constructor
      · exact (MvPolynomial.le_degreeOf_of_mem_support 0 hmem).trans
          ((MvPolynomial.degreeOf_le_totalDegree p 0).trans hp)
      · exact (MvPolynomial.le_degreeOf_of_mem_support 1 hmem).trans
          ((MvPolynomial.degreeOf_le_totalDegree p 1).trans hp)
    rw [hzero, MvPolynomial.coeff_sum]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [MvPolynomial.coeff_monomial]
    apply ite_eq_right
    intro heq
    apply hs
    rw [← heq]
    simp only [bivariateExponent_zero, bivariateExponent_one]
    exact ⟨Nat.le_of_lt_succ i.isLt, Nat.le_of_lt_succ j.isLt⟩

/-- Evaluation in the finite coefficient coordinates is the original planar
polynomial evaluation, including degree degeneracies. -/
theorem eval_rectangular_sum (d : ℕ) (p : MvPolynomial (Fin 2) ℝ)
    (hp : p.totalDegree ≤ d) (x y : ℝ) :
    MvPolynomial.eval ![x, y] p =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        p.coeff (bivariateExponent i j) * x ^ (i : ℕ) * y ^ (j : ℕ) := by
  conv_lhs => rw [polynomial_eq_rectangular_sum d p hp]
  simp [bivariateExponent, MvPolynomial.monomial_eq, mul_assoc]

#print axioms polynomial_eq_rectangular_sum
#print axioms eval_rectangular_sum

end Hilbert16.TerminalModels
