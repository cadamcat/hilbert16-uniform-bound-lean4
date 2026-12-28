import Mathlib.Algebra.Polynomial.FieldDivision
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReadLine
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Multiplicity
/-! # The order of the fitted ordinary limiting field -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Polynomial Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- A nonzero lower term prevents an order-p zero. The first
nonvanishing homogeneous derivative of the ordinary germ is no
later than the first such derivative along the fitted line.
Source: `05-elimination.tex:777–802`. -/
theorem scheduled_fitted_order {n p : ℕ} (f : Space n → ℝ) (b : Space n) (i : Fin n)
    (high : 1 < p) {top : ℝ} (nz : top ≠ 0) {γ : ℕ → ℝ} (survives : ∃ q < p-1, γ q ≠ 0)
    {u : ℝ} (read : ∀ q < p, iteratedFDeriv ℝ q f b (fun _ => Pi.single i 1) =
      ((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u) :
    f b ≠ 0 ∨ ∃ r < p, 0 < r ∧
      (∀ j < r, ∀ v, iteratedFDeriv ℝ j f b (fun _ => v) = 0) ∧
      ∃ v, iteratedFDeriv ℝ r f b (fun _ => v) ≠ 0 := by
  classical
  by_cases zero : f b = 0
  · right
    let poly := VisibleCenter.polynomial p top top⁻¹ γ
    have nonzero : poly ≠ 0 := by
      intro impossible
      have coeff := congrArg (fun q : ℝ[X] => q.coeff p) impossible
      change (VisibleCenter.polynomial p top top⁻¹ γ).coeff p = 0 at coeff
      rw [VisibleCenter.coefficient, if_neg (by omega), if_pos rfl, zero_add] at coeff
      exact (div_ne_zero (mul_ne_zero nz (pow_ne_zero _ (inv_ne_zero nz)))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) coeff
    let q := poly.rootMultiplicity u
    have small : q < p := VisibleCenter.smaller_order p high top nz γ survives u
    have deriv : ((Polynomial.derivative^[q]) poly).eval u ≠ 0 := by
      rw [eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (eval_divByMonic_pow_rootMultiplicity_ne_zero _ nonzero)
    let property (r : ℕ) := ∃ v, iteratedFDeriv ℝ r f b (fun _ => v) ≠ 0
    have witness : property q := ⟨Pi.single i 1, (read q small).trans_ne deriv⟩
    have ex : ∃ r, property r := ⟨q, witness⟩
    refine ⟨Nat.find ex, (Nat.find_min' ex witness).trans_lt small, ?_, ?_, Nat.find_spec ex⟩
    · by_contra! h
      have he : Nat.find ex = 0 := by omega
      have atZero := Nat.find_spec ex
      rw [he] at atZero
      obtain ⟨v, h⟩ := atZero
      exact h (by rw [iteratedFDeriv_zero_apply, zero])
    · intro j hj v
      by_contra h
      exact (Nat.find_min ex hj) ⟨v, h⟩
  · exact Or.inl zero

#print axioms scheduled_fitted_order

end Hilbert16.CleanRoom.Route
