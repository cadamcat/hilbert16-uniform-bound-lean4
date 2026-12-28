import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!
# A uniform bound for a polynomial against half an exponential
-/

namespace Hilbert16.AdditiveA

/-- `x ^ N * exp (-(x/2)) ≤ N! 2^N` for `x ≥ 0`.

Proof sketch. `Real.pow_div_factorial_le_exp (x / 2) (by positivity) N` gives
`(x/2) ^ N / N! ≤ exp (x/2)`, so `x ^ N = 2 ^ N (x/2) ^ N ≤ 2 ^ N N! exp (x/2)` (`div_pow`,
`div_le_iff₀` with `N! > 0` from `Nat.factorial_pos`). Multiply by `exp (-(x/2)) > 0` and use
`Real.exp_neg`, `mul_inv_cancel₀`. -/
theorem band_pow_mul_exp_neg_half_le (N : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    x ^ N * Real.exp (-(x / 2)) ≤ (N.factorial : ℝ) * 2 ^ N := by
  have hy : 0 ≤ x / 2 := by positivity
  have hfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have h1 : (x / 2) ^ N / (N.factorial : ℝ) ≤ Real.exp (x / 2) :=
    Real.pow_div_factorial_le_exp (x / 2) hy N
  have h2 : (x / 2) ^ N ≤ Real.exp (x / 2) * (N.factorial : ℝ) :=
    (div_le_iff₀ hfac).mp h1
  have hx_eq : x ^ N = 2 ^ N * (x / 2) ^ N := by
    rw [← mul_pow]
    congr 1
    ring
  have hpos : 0 ≤ Real.exp (-(x / 2)) := (Real.exp_pos _).le
  have key : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  calc x ^ N * Real.exp (-(x / 2))
      = 2 ^ N * ((x / 2) ^ N * Real.exp (-(x / 2))) := by
        rw [hx_eq]
        ring
    _ ≤ 2 ^ N * ((Real.exp (x / 2) * (N.factorial : ℝ)) * Real.exp (-(x / 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right h2 hpos
    _ = (N.factorial : ℝ) * 2 ^ N := by
        calc (2 : ℝ) ^ N * ((Real.exp (x / 2) * (N.factorial : ℝ)) * Real.exp (-(x / 2)))
            = (2 : ℝ) ^ N * (N.factorial : ℝ) * (Real.exp (x / 2) * Real.exp (-(x / 2))) := by
              ring
          _ = (N.factorial : ℝ) * 2 ^ N := by
              rw [key]
              ring

end Hilbert16.AdditiveA
