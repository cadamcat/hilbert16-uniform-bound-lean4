import Mathlib.Algebra.Polynomial.Div
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
/-! # Multiplicity drop for the limiting polynomial at a visible center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Polynomial

/-- An order-`m` zero would force the penultimate coefficient to
be minus `m` times the root times the leading coefficient. A surviving
lower coefficient excludes multiplicity `m` at the origin.
Source: `05-elimination.tex:782–799`. -/
theorem multiplicity_drop (p : ℝ[X]) (m : ℕ) (hm : 1 < m)
    (degree : p.natDegree ≤ m) (gap : p.coeff (m - 1) = 0)
    (lower : ∃ i < m - 1, p.coeff i ≠ 0) (u : ℝ) :
    p.rootMultiplicity u < m := by
  obtain ⟨i,hi,nonzero⟩ := lower
  have hp : p ≠ 0 := fun h => nonzero (by rw [h, coeff_zero])
  apply lt_of_not_ge
  intro h
  have dvd : (X - C u) ^ m ∣ p :=
    dvd_trans (pow_dvd_pow _ h) (pow_rootMultiplicity_dvd p u)
  have decomposition := eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le
    ((monic_X_sub_C u).pow m) dvd (by simpa [natDegree_pow] using degree)
  have top := congrArg (fun q : ℝ[X] => q.coeff (m - 1)) decomposition
  have hpos : (m : ℝ) ≠ 0 := by positivity
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hu : u = 0 := by
    simp only [gap, coeff_mul_C, show X - C u = (X + C (-u) : ℝ[X]) by rw [map_neg, sub_eq_add_neg],
      coeff_X_add_C_pow,
      show m - (m - 1) = 1 by omega, pow_one, Nat.choose_symm (show 1 ≤ m by omega),
      Nat.choose_one_right] at top
    exact neg_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp top.symm).resolve_right hl)).resolve_right hpos)
  have low := congrArg (fun q : ℝ[X] => q.coeff i) decomposition
  apply nonzero
  simpa only [hu, map_zero, sub_zero, coeff_mul_C, coeff_X_pow,
    ite_eq_right (show i ≠ m by omega), zero_mul] using low

namespace VisibleCenter

/-- The coefficient of the degree immediately below the leading
degree is omitted by the derivative coordinate.
Source: `05-elimination.tex:766–792`. -/
def polynomial (m : ℕ) (g b : ℝ) (γ : ℕ → ℝ) : ℝ[X] :=
  (∑ i ∈ Finset.range (m - 1), C (γ i * b ^ i / (i.factorial : ℝ)) * X ^ i) +
    C (g * b ^ m / (m.factorial : ℝ)) * X ^ m

theorem coefficient (m : ℕ) (g b : ℝ) (γ : ℕ → ℝ) (i : ℕ) :
    (polynomial m g b γ).coeff i =
      (if i < m - 1 then γ i * b ^ i / (i.factorial : ℝ) else 0) +
      (if i = m then g * b ^ m / (m.factorial : ℝ) else 0) := by
  simp only [polynomial, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow]
  simp only [Finset.sum_ite_eq, Finset.mem_range]

theorem smaller_order (m : ℕ) (hm : 1 < m) (g : ℝ) (hg : g ≠ 0)
    (γ : ℕ → ℝ) (lower : ∃ i < m - 1, γ i ≠ 0) (u : ℝ) :
    (polynomial m g g⁻¹ γ).rootMultiplicity u < m := by
  apply multiplicity_drop _ _ hm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro N hN
    rw [coefficient, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · rw [coefficient, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · obtain ⟨i,hi,hγ⟩ := lower
    refine ⟨i,hi,?_⟩
    rw [coefficient, ite_eq_left hi, ite_eq_right (by omega), add_zero]
    exact div_ne_zero (mul_ne_zero hγ (pow_ne_zero _ (inv_ne_zero hg)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))

#print axioms smaller_order

end VisibleCenter
end Hilbert16.CleanRoom
