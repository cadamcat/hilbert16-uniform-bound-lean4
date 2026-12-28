import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Complex.Basic
/-! # A constant background has no antiholomorphic defect -/

noncomputable section

namespace Hilbert16.Blueprint

/- Sketch. `f = fun _ => c` (`funext hf`), so `fderiv ℝ f z = 0` (`fderiv_const`); the
left side is `‖0 + I * 0‖ = 0 = 0 * |z.im|`. -/
/-- A constant background has zero antiholomorphic defect.
Source: 02-flags.tex:352–364 (constant backgrounds are entire). -/
theorem constant_background_defect {f : ℂ → ℂ} {c : ℂ} (hf : ∀ w, f w = c) (z : ℂ) :
    ‖fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I‖ ≤ 0 * |z.im| := by
  have hf' : f = fun _ => c := funext hf
  subst hf'
  simp

end Hilbert16.Blueprint
