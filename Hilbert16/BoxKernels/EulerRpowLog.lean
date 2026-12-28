import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AnalyticDiagonalParameters
import Hilbert16.TerminalModels.CoordinateEuler
/-!
# Euler-direction chain rules for powers and logarithms

Differentiating a positive profile power or logarithm along the Euler
direction is the scalar chain rule applied to the profile derivative. These
are the differentiation steps the additive clock Jacobian consumes.
Source: 10-terminal.tex:282–298.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {n : ℕ}

/-- Euler derivative of a profile power. -/
theorem euler_fderiv_rpow
    (h : Space n → ℝ) (r : Fin n → ℝ) (c : Space n)
    (hh : DifferentiableAt ℝ h c) (hpos : h c ≠ 0) (lam : ℝ) :
    fderiv ℝ (fun X => (h X) ^ lam) c (eulerDirection r c)
      = lam * (h c) ^ (lam - 1) * fderiv ℝ h c (eulerDirection r c) := by
  have hF : HasFDerivAt h (fderiv ℝ h c) c := hh.hasFDerivAt
  have hr : HasFDerivAt (fun X => (h X) ^ lam)
      ((lam * h c ^ (lam - 1)) • fderiv ℝ h c) c :=
    HasFDerivAt.rpow_const hF (p := lam) (Or.inl hpos)
  rw [hr.fderiv, smul_apply, smul_eq_mul]

/-- Euler derivative of a profile logarithm. -/
theorem euler_fderiv_log
    (h : Space n → ℝ) (r : Fin n → ℝ) (c : Space n)
    (hh : DifferentiableAt ℝ h c) (hpos : h c ≠ 0) :
    fderiv ℝ (fun X => Real.log (h X)) c (eulerDirection r c)
      = fderiv ℝ h c (eulerDirection r c) / h c := by
  have hF : HasFDerivAt h (fderiv ℝ h c) c := hh.hasFDerivAt
  have hl : HasFDerivAt (fun X => Real.log (h X)) ((h c)⁻¹ • fderiv ℝ h c) c :=
    HasFDerivAt.log hF hpos
  rw [hl.fderiv, smul_apply, smul_eq_mul, div_eq_mul_inv,
    mul_comm]

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.euler_fderiv_rpow
#print axioms Hilbert16.BoxKernels.euler_fderiv_log
