import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-!
# Taylor coefficients of the exponential at zero
-/

noncomputable section

namespace Hilbert16.MixedLayers



/- Proof sketch. `iteratedDeriv j Complex.exp = Complex.exp` (`Complex.iteratedDeriv_exp` or induction with `Complex.deriv_exp`, `iteratedDeriv_succ`), so the coefficient is `1 / j!`; `‖1 / j!‖ = 1 / j! ≤ 1` (`Nat.one_le_cast`, `Nat.factorial_pos`). -/
/-- The Taylor coefficients of the exponential at `0` have absolute value at most one. -/
theorem norm_iteratedDeriv_exp_zero_div_le (j : ℕ) :
    ‖iteratedDeriv j Complex.exp 0 / (j.factorial : ℂ)‖ ≤ 1 := by
  simp only [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp, Complex.exp_zero,
    norm_div, norm_one, Complex.norm_natCast]
  rw [div_le_one₀ (by positivity)]
  exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j))

end Hilbert16.MixedLayers
