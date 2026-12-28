import Mathlib.Data.Rat.Cast.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! # Uniform lattice bounds for rational diagonal weights -/

noncomputable section

namespace Hilbert16.TerminalModels

open scoped BigOperators

/-- A single positive integer clears an entire finite list of rational
weights. -/
theorem finite_rational_denominator (s : Finset ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ q ∈ s, ∃ z : ℤ, (D : ℚ) * q = z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert q s hq ih =>
    obtain ⟨D, hD, hs⟩ := ih
    refine ⟨D * q.den, Nat.mul_pos hD q.den_pos, ?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with h | hr
    · subst r
      refine ⟨(D : ℤ) * q.num, ?_⟩
      have hqnum : (q.den : ℚ) * q = q.num := by
        conv_lhs => arg 2; rw [← q.num_div_den]
        field_simp
      push_cast
      rw [mul_assoc, hqnum]
    · obtain ⟨z, hz⟩ := hs r hr
      refine ⟨(q.den : ℤ) * z, ?_⟩
      push_cast
      rw [mul_right_comm, hz, mul_comm]

/-- The affine weight of a profile monomial. -/
def diagonalWeight {n : ℕ} (r : Fin n → ℚ) (lam : ℚ) (ν : Fin n → ℕ) : ℚ :=
  lam + ∑ j, r j * ν j

/-- All nonzero diagonal denominators have a common positive gap from zero.
The gap is fixed before selecting any monomial degree.
Source: 10-terminal.tex:97–122. -/
theorem diagonal_weight_gap {n : ℕ} (r : Fin n → ℚ) (lam : ℚ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ν : Fin n → ℕ, diagonalWeight r lam ν ≠ 0 →
      c ≤ |(diagonalWeight r lam ν : ℝ)| := by
  classical
  obtain ⟨D, hD, hclear⟩ := finite_rational_denominator
    (insert lam (Finset.univ.image r))
  obtain ⟨l, hl⟩ := hclear lam (Finset.mem_insert_self _ _)
  have hw : ∀ j, ∃ z : ℤ, (D : ℚ) * r j = z := by
    intro j
    exact hclear (r j) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, by simp, rfl⟩))
  choose w hw using hw
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨1 / D, one_div_pos.mpr hDreal, ?_⟩
  intro ν hν
  let z : ℤ := l + ∑ j, w j * (ν j : ℤ)
  have hzrat : (D : ℚ) * diagonalWeight r lam ν = z := by
    simp only [diagonalWeight, mul_add, Finset.mul_sum, ← mul_assoc, hl, hw]
    norm_cast
  have hz : (D : ℝ) * (diagonalWeight r lam ν : ℝ) = z := by
    exact_mod_cast hzrat
  have hz0 : z ≠ 0 := by
    intro hzero
    rw [hzero, Int.cast_zero] at hzrat
    exact hν ((mul_eq_zero.mp hzrat).resolve_left (by exact_mod_cast hD.ne'))
  have hzone : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0
  have hzone_real : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast hzone
  rw [← hz, abs_mul, abs_of_pos hDreal] at hzone_real
  exact (div_le_iff₀ hDreal).mpr (by simpa [mul_comm] using hzone_real)

/-- The inverse denominators are bounded uniformly in every monomial degree. -/
theorem diagonal_inverse_bound {n : ℕ} (r : Fin n → ℚ) (lam : ℚ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : Fin n → ℕ,
      |((diagonalWeight r lam ν : ℝ)⁻¹)| ≤ C := by
  obtain ⟨c, hc, hgap⟩ := diagonal_weight_gap r lam
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  intro ν
  by_cases hν : diagonalWeight r lam ν = 0
  · simpa [hν] using (inv_pos.mpr hc).le
  · rw [abs_inv]
    exact inv_anti₀ hc (hgap ν hν)

#print axioms diagonal_weight_gap
#print axioms diagonal_inverse_bound

end Hilbert16.TerminalModels
