import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AnalyticDiagonalParameters
import Hilbert16.TerminalModels.CoordinateEuler
/-!
# Key Euler identity for the logarithmic correction

Differentiating the diagonal power equation in the Euler direction and
eliminating the diagonal function and the resonance gives a relation
between the Euler derivative of the correction and the transverse
remainder. This is the identity the clock Jacobian solves.
Source: 10-terminal.tex:282–298.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Filter
open scoped Topology

variable {n : ℕ}

/-- Euler differentiation of the power equation eliminates the diagonal. -/
theorem euler_log_correction_key_identity
    (b H R h : Space n → ℝ) (r : Fin n → ℝ) (X : Space n)
    (lam H0 : ℝ)
    (hh : DifferentiableAt ℝ h X) (hR : DifferentiableAt ℝ R X)
    (hpos : 0 < h X)
    (hdiag : b X = lam * H X + fderiv ℝ H X (eulerDirection r X) + R X)
    (hres : fderiv ℝ R X (eulerDirection r X) = -lam * R X)
    (hheq : ∀ᶠ Y in 𝓝 X, H Y = H0 * (h Y) ^ lam + R Y * Real.log (h Y)) :
    fderiv ℝ h X (eulerDirection r X) * (H0 * lam * (h X) ^ lam + R X)
      = (b X - R X - lam * H0 * (h X) ^ lam) * h X := by
  have hFh : HasFDerivAt h (fderiv ℝ h X) X := hh.hasFDerivAt
  have hFR : HasFDerivAt R (fderiv ℝ R X) X := hR.hasFDerivAt
  have hrw : HasFDerivAt (fun Y => (h Y) ^ lam)
      ((lam * (h X) ^ (lam - 1)) • fderiv ℝ h X) X :=
    HasFDerivAt.rpow_const hFh (p := lam) (Or.inl (ne_of_gt hpos))
  have hlw : HasFDerivAt (fun Y => Real.log (h Y))
      ((h X)⁻¹ • fderiv ℝ h X) X :=
    HasFDerivAt.log hFh (ne_of_gt hpos)
  have hG : HasFDerivAt (fun Y => H0 * (h Y) ^ lam + R Y * Real.log (h Y))
      (H0 • ((lam * (h X) ^ (lam - 1)) • fderiv ℝ h X)
        + (R X • ((h X)⁻¹ • fderiv ℝ h X)
          + Real.log (h X) • fderiv ℝ R X)) X := by
    apply HasFDerivAt.add
    · exact HasFDerivAt.const_mul hrw H0
    · exact hFR.mul hlw
  have hHGe : fderiv ℝ H X (eulerDirection r X)
      = H0 * (lam * (h X) ^ (lam - 1) * fderiv ℝ h X (eulerDirection r X))
      + (R X * ((h X)⁻¹ * fderiv ℝ h X (eulerDirection r X))
        + Real.log (h X) * fderiv ℝ R X (eulerDirection r X)) := by
    have h1 : fderiv ℝ H X
        = fderiv ℝ (fun Y => H0 * (h Y) ^ lam + R Y * Real.log (h Y)) X :=
      Filter.EventuallyEq.fderiv_eq hheq
    have h0 : fderiv ℝ H X (eulerDirection r X)
        = fderiv ℝ (fun Y => H0 * (h Y) ^ lam + R Y * Real.log (h Y)) X
          (eulerDirection r X) :=
      congrArg (fun F => F (eulerDirection r X)) h1
    have e1 := congrArg (fun F => F (eulerDirection r X)) hG.fderiv
    have e2 : fderiv ℝ (fun Y => H0 * (h Y) ^ lam + R Y * Real.log (h Y)) X
          (eulerDirection r X)
        = H0 * (lam * (h X) ^ (lam - 1) * fderiv ℝ h X (eulerDirection r X))
        + (R X * ((h X)⁻¹ * fderiv ℝ h X (eulerDirection r X))
          + Real.log (h X) * fderiv ℝ R X (eulerDirection r X)) := by
      simpa only [add_apply, smul_apply, smul_eq_mul] using e1
    rw [h0]
    exact e2
  have hval : H X = H0 * (h X) ^ lam + R X * Real.log (h X) :=
    hheq.self_of_nhds
  have key : (h X) ^ lam = (h X) ^ (lam - 1) * h X := by
    have h1 : (lam - 1) + 1 = lam := by ring
    calc (h X) ^ lam = (h X) ^ ((lam - 1) + 1) := by rw [h1]
      _ = (h X) ^ (lam - 1) * (h X) ^ (1 : ℝ) := Real.rpow_add hpos _ _
      _ = (h X) ^ (lam - 1) * h X := by rw [Real.rpow_one]
  rw [hdiag, hval, hHGe, hres, key]
  field_simp [ne_of_gt hpos]
  ring

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.euler_log_correction_key_identity
