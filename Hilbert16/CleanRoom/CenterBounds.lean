import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-! # Coefficient bounds from a visible derivative center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Finset

/-- An even power bounded by the matching power of `s` times `U` bounds
the number itself by `s^j U^(1/2k)`. -/
theorem abs_le_of_even_pow_le {c s U : ℝ} {j k : ℕ} (hk : k ≠ 0) (hs : 0 ≤ s) (hU : 0 ≤ U)
    (h : c ^ (2 * k) ≤ s ^ (j * (2 * k)) * U) :
    |c| ≤ s ^ j * U ^ (((2 * k : ℕ) : ℝ)⁻¹) := by
  have n0 : 2 * k ≠ 0 := by omega
  have root : (U ^ (((2 * k : ℕ) : ℝ)⁻¹)) ^ (2 * k) = U := Real.rpow_inv_natCast_pow hU n0
  have rhs : (s ^ j * U ^ (((2 * k : ℕ) : ℝ)⁻¹)) ^ (2 * k) = s ^ (j * (2 * k)) * U := by
    rw [mul_pow, root, ← pow_mul]
  have lhs : |c| ^ (2 * k) = c ^ (2 * k) := by
    rw [pow_mul, pow_mul, sq_abs]
  have nonneg : 0 ≤ s ^ j * U ^ (((2 * k : ℕ) : ℝ)⁻¹) :=
    mul_nonneg (pow_nonneg hs j) (Real.rpow_nonneg hU _)
  exact (pow_le_pow_iff_left₀ (abs_nonneg c) nonneg n0).mp (by rw [lhs, rhs]; exact h)

/-- The visible output `H = s^(2L) U` of the derivative center
`H = Σ_{ℓ ≤ m-2} c_ℓ^(2L/(m-ℓ))` bounds every coefficient:
`|c_ℓ| ≤ s^(m-ℓ) U^(1/(2L/(m-ℓ)))`. Here `L` is a common multiple of
`1, …, m`, so every exponent is even.
Source: `05-elimination.tex:731–741,754–765`. -/
theorem center_coefficient_bound {m L : ℕ} (hL : L ≠ 0) (c : Fin (m - 1) → ℝ) {s U : ℝ}
    (hs : 0 ≤ s) (hU : 0 ≤ U) (multiple : ∀ ℓ : Fin (m - 1), (m - ℓ) ∣ L)
    (visible : ∑ ℓ, c ℓ ^ (2 * (L / (m - ℓ))) ≤ s ^ (2 * L) * U) (ℓ : Fin (m - 1)) :
    |c ℓ| ≤ s ^ (m - ℓ) * U ^ (((2 * (L / (m - ℓ)) : ℕ) : ℝ)⁻¹) := by
  have positive : 0 < m - (ℓ : ℕ) := by omega
  have quotient : L / (m - ℓ) ≠ 0 := by
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero hL) (multiple ℓ)
    exact (Nat.div_pos le positive).ne'
  have power : (m - ℓ) * (2 * (L / (m - ℓ))) = 2 * L := by
    rw [Nat.mul_left_comm, Nat.mul_div_cancel' (multiple ℓ)]
  have term : c ℓ ^ (2 * (L / (m - ℓ))) ≤ ∑ i, c i ^ (2 * (L / (m - i))) :=
    single_le_sum (f := fun i : Fin (m - 1) => c i ^ (2 * (L / (m - i))))
      (fun i _ => (even_two_mul _).pow_nonneg _) (mem_univ ℓ)
  refine abs_le_of_even_pow_le quotient hs hU ?_
  rw [power]
  exact term.trans visible

#print axioms abs_le_of_even_pow_le
#print axioms center_coefficient_bound

end Hilbert16.CleanRoom
