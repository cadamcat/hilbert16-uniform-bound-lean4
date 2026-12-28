import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-!
# Taylor coefficients of the reciprocal at one
-/

noncomputable section

namespace Hilbert16.MixedLayers



/- Proof sketch. `iteratedDeriv j (fun z => z⁻¹) z = (-1)^j * j! * z^(-1-j)` for `z ≠ 0` (Mathlib: `iter_deriv_inv`/`iteratedDeriv_inv` or induction on `j` with `iteratedDeriv_succ`, `deriv_zpow`, on the open set `{z ≠ 0}` using `iteratedDerivWithin` congruence); at `z = 1` the coefficient is `(-1)^j`, of norm `1`. -/
/-- The Taylor coefficients of `z ↦ z⁻¹` at `1` have absolute value at most one. -/
theorem norm_iteratedDeriv_inv_one_div_le (j : ℕ) :
    ‖iteratedDeriv j (fun z : ℂ => z⁻¹) 1 / (j.factorial : ℂ)‖ ≤ 1 := by
  rw [iteratedDeriv_eq_iterate, iter_deriv_inv]
  simp
  exact le_of_eq (div_self (by exact_mod_cast Nat.factorial_ne_zero j))

end Hilbert16.MixedLayers
