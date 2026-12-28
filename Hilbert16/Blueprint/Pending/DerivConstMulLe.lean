import Hilbert16.Blueprint.Controls
/-! # Derivatives of constant multiples of vector functions -/

noncomputable section

namespace Hilbert16.Blueprint

/- Proof sketch. If `c = 0` both sides vanish or the left side is `‖deriv 0 z‖ = 0`. Otherwise
`fun w j => c * f w j` is `(c : ℂ) • f`, and `deriv_const_smul'` (or: `f` is differentiable at `z`
iff `c • f` is, `DifferentiableAt.const_smul` with `c⁻¹`; if not, both derivatives are `0`) gives
`deriv (c • f) z = c • deriv f z`, whose norm is `|c| * ‖deriv f z‖` (`norm_smul`, `Complex.norm_real`).
source: elementary.
constants: factor `|c|`. -/
/-- A real multiple of a vector function has derivative of norm at most `|c|` times the function's.
Source: elementary. -/
theorem deriv_const_mul_pi_le {d : ℕ} (c : ℝ) (f : ℂ → ComplexSpace d) (z : ℂ) :
    ‖deriv (fun w j => (c : ℂ) * f w j) z‖ ≤ |c| * ‖deriv f z‖ := by
  have hfun : (fun w j => (c : ℂ) * f w j) = (c : ℂ) • f := by
    funext w j
    rfl
  have hderiv : deriv ((c : ℂ) • f) z = (c : ℂ) • deriv f z := by
    unfold deriv
    rw [fderiv_const_smul_field]
    rfl
  refine le_of_eq ?_
  rw [hfun, hderiv, norm_smul, Complex.norm_real, Real.norm_eq_abs]

end Hilbert16.Blueprint
