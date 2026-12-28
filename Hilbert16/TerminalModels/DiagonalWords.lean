import Mathlib.Data.Fintype.BigOperators
import Hilbert16.TerminalModels.DiagonalWeights
/-! # Rational diagonal weights in coordinate word expansions -/

noncomputable section

namespace Hilbert16.TerminalModels

open scoped BigOperators

variable {n m : ℕ}

def wordMultiplicity (k : Fin m → Fin n) (j : Fin n) : ℕ :=
  ∑ i, if k i = j then 1 else 0

def diagonalWordWeight (r : Fin n → ℚ) (lam : ℚ) (k : Fin m → Fin n) : ℚ :=
  lam + ∑ i, r (k i)

theorem diagonalWordWeight_eq (r : Fin n → ℚ) (lam : ℚ) (k : Fin m → Fin n) :
    diagonalWordWeight r lam k = diagonalWeight r lam (wordMultiplicity k) := by
  classical
  simp only [diagonalWordWeight, diagonalWeight, wordMultiplicity, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- The inverse bound is uniform over all word lengths and coordinate choices. -/
theorem diagonal_word_inverse_bound (r : Fin n → ℚ) (lam : ℚ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ k : Fin m → Fin n,
      |((diagonalWordWeight r lam k : ℝ)⁻¹)| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := diagonal_inverse_bound r lam
  refine ⟨C, hC, ?_⟩
  intro m k
  rw [diagonalWordWeight_eq]
  exact hbound (wordMultiplicity k)

#print axioms diagonal_word_inverse_bound

end Hilbert16.TerminalModels
