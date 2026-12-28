import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!
# The square root of a squared modulus
-/

noncomputable section

namespace Hilbert16.OneRateLayers



/- Proof sketch. `z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ)` (`Complex.mul_conj`, `Complex.normSq_eq_norm_sq`). For a nonnegative real `t`, `(t : ℂ) ^ (1/2 : ℂ) = ((t ^ (1/2 : ℝ) : ℝ) : ℂ)` (`Complex.ofReal_cpow`), and `(‖z‖ ^ 2) ^ (1/2 : ℝ) = ‖z‖` (`Real.sqrt_eq_rpow`, `Real.sqrt_sq`). -/
/-- The principal square root of `z conj z` is `‖z‖`. -/
theorem cpow_half_mul_star (z : ℂ) : (z * star z) ^ (1 / 2 : ℂ) = (‖z‖ : ℂ) := by
  have h1 : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star z = (starRingEnd ℂ) z from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    norm_num
  have h3 : (0 : ℝ) ≤ ‖z‖ ^ 2 := by positivity
  rw [h1, h2, ← Complex.ofReal_cpow h3]
  congr 1
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg z)]

end Hilbert16.OneRateLayers
