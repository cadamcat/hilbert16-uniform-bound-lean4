import Mathlib.Analysis.Calculus.Deriv.ZPow
import Hilbert16.ScalarSubdivision.FarNumerator
/-! # Exact leading-term normalization and logarithmic derivative bounds -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open scoped BigOperators

variable {N : ℕ}

def numeratorRatio (c : Fin (N + 1) → ℝ) (r l : Fin (N + 1)) (u : ℝ) : ℝ :=
  (c l / c r) * u ^ ((l.val : ℤ) - r.val)

theorem numeratorRatio_eq_div (c : Fin (N + 1) → ℝ) (r l : Fin (N + 1))
    {u : ℝ} (hu : u ≠ 0) :
    numeratorRatio c r l u = (c l * u ^ l.val) / (c r * u ^ r.val) := by
  rw [numeratorRatio, zpow_sub₀ hu, zpow_natCast, zpow_natCast]
  ring

theorem abs_numeratorRatio (c : Fin (N + 1) → ℝ) (r l : Fin (N + 1))
    {u : ℝ} (hu : 0 < u) :
    |numeratorRatio c r l u| = numeratorTerm c u l / numeratorTerm c u r := by
  rw [numeratorRatio_eq_div c r l (ne_of_gt hu), abs_div, abs_mul, abs_mul,
    abs_pow, abs_pow, abs_of_pos hu]
  rfl

def numeratorCorrection (c : Fin (N + 1) → ℝ) (r : Fin (N + 1)) (u : ℝ) : ℝ :=
  ∑ l ∈ Finset.univ.erase r, numeratorRatio c r l u

/-- The leading monomial is factored exactly, including every zero
coefficient and constant numerator. Source: 09-subdivision.tex:213–242. -/
theorem numerator_leading_factorization (c : Fin (N + 1) → ℝ) (r : Fin (N + 1))
    {u : ℝ} (hu : u ≠ 0) (hr : c r ≠ 0) :
    (∑ l, c l * u ^ l.val) = c r * u ^ r.val * (1 + numeratorCorrection c r u) := by
  have hne : c r * u ^ r.val ≠ 0 := mul_ne_zero hr (pow_ne_zero _ hu)
  have heq : c r * u ^ r.val * numeratorCorrection c r u =
      ∑ l ∈ Finset.univ.erase r, c l * u ^ l.val := by
    unfold numeratorCorrection
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [numeratorRatio_eq_div c r l hu]
    field_simp
  rw [mul_add, mul_one, heq]
  exact (Finset.add_sum_erase Finset.univ (fun l : Fin (N + 1) => c l * u ^ l.val)
    (Finset.mem_univ r)).symm

end Hilbert16.ScalarSubdivision
