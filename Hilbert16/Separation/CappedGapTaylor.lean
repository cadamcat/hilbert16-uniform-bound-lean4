import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
/-!
Quadratic input Taylor errors propagate through a positive capped gap
with the same weighted speed as its exact derivative. A small relative
height gives the denominator control internally, while the child rate
appears only once beyond that weighted speed.
Source: §2, lines 426–447; §3, lines 959–977.
-/

namespace Hilbert16.Separation

/-- A quadratic error at a small imaginary displacement controls both the
linear size and the absolute size of the relative input perturbation. -/
theorem norm_perturbation_le_of_quadratic_error {w : ℂ} {t K : ℝ}
    (hK : 0 ≤ K) (hsmall : |t| ≤ 1 / (4 * (K + 1)))
    (herr : ‖w - Complex.I * (t : ℂ)‖ ≤ K * t ^ 2) :
    ‖w‖ ≤ 2 * |t| ∧ ‖w‖ ≤ 1 / 2 := by
  have hprod := (le_div_iff₀ (by positivity : 0 < 4 * (K + 1))).mp hsmall
  have hquarter : |t| ≤ 1 / 4 := by
    nlinarith only [hprod, mul_nonneg hK (abs_nonneg t)]
  have hKsmall : K * |t| ≤ 1 := by
    nlinarith only [hprod, abs_nonneg t]
  have hpaid : K * t ^ 2 ≤ |t| := by
    calc
      _ = (K * |t|) * |t| := by rw [← sq_abs]; ring
      _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hKsmall (abs_nonneg t)
      _ = _ := one_mul _
  have htriangle := norm_add_le (w - Complex.I * (t : ℂ)) (Complex.I * (t : ℂ))
  simp only [sub_add_cancel, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, one_mul] at htriangle
  constructor <;> linarith only [htriangle, herr, hpaid, hquarter]

end Hilbert16.Separation
