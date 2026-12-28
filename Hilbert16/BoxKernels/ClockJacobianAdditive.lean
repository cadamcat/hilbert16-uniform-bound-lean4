import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.EulerKeyIdentity
import Hilbert16.BoxKernels.EulerRpowLog
import Hilbert16.TerminalModels.CoordinateEuler
/-!
# Clock Jacobian of the additive action

At a profile point where the correction is positive, the time derivative
of the logarithmic action variable is the pure rate, and the Euler
derivative follows the logarithmic chain rule. Together with the key
identity and the diagonal center value, the full logarithmic derivative
is the manuscript's nonzero factor.
Source: 10-terminal.tex:282–298.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Filter
open scoped Topology

variable {n : ℕ}

/-- The logarithmic derivative of the action variable. -/
theorem clock_jacobian_additive
    (h : Space n → ℝ) (r : Fin n → ℝ) (X : Space n)
    (b R : Space n → ℝ) (H0 C lam : ℝ) (τ : ℝ)
    (hh : DifferentiableAt ℝ h X)
    (hpos : ∀ᶠ Y in 𝓝 X, 0 < h Y)
    (hτ : 0 < τ) (hC : 0 < C)
    (hkey : fderiv ℝ h X (eulerDirection r X) / h X * (H0 * lam * (h X) ^ lam + R X)
      = b X - R X - lam * H0 * (h X) ^ lam)
    (hb0 : b 0 = lam * H0)
    (hK : H0 * lam * (h X) ^ lam + R X ≠ 0) :
    τ * deriv (fun s => Real.log (C * (s * h X) ^ lam)) τ
      + fderiv ℝ (fun Y => Real.log (C * (τ * h Y) ^ lam)) X (eulerDirection r X)
      = lam * b X / (b 0 * (h X) ^ lam + R X) := by
  have hXpos : 0 < h X := hpos.self_of_nhds
  have hFh : HasFDerivAt h (fderiv ℝ h X) X := hh.hasFDerivAt
  have hTτ : τ * deriv (fun s => Real.log (C * (s * h X) ^ lam)) τ = lam := by
    have hsplit : ∀ᶠ s in 𝓝 τ, Real.log (C * (s * h X) ^ lam)
        = (Real.log C + lam * Real.log (h X)) + lam * Real.log s := by
      filter_upwards [eventually_gt_nhds hτ] with s hs
      have hsX : 0 < s * h X := mul_pos hs hXpos
      rw [Real.log_mul (ne_of_gt hC) (ne_of_gt (Real.rpow_pos_of_pos hsX lam)),
        Real.log_rpow hsX, Real.log_mul hs.ne' (ne_of_gt hXpos)]
      ring
    have eτ : deriv (fun s => Real.log (C * (s * h X) ^ lam)) τ
        = deriv (fun s => (Real.log C + lam * Real.log (h X)) + lam * Real.log s) τ :=
      Filter.EventuallyEq.deriv_eq hsplit
    have hder : deriv (fun s : ℝ => (Real.log C + lam * Real.log (h X)) + lam * Real.log s) τ
        = lam * τ⁻¹ := by
      have h1 : HasDerivAt (fun s : ℝ => lam * Real.log s) (lam * τ⁻¹) τ :=
        HasDerivAt.const_mul lam (Real.hasDerivAt_log hτ.ne')
      have hA : DifferentiableAt ℝ (fun _ : ℝ => Real.log C + lam * Real.log (h X)) τ :=
        differentiableAt_const _
      have h2 : DifferentiableAt ℝ (fun s : ℝ => lam * Real.log s) τ := h1.differentiableAt
      have e := deriv_fun_add (f := fun _ : ℝ => Real.log C + lam * Real.log (h X))
        (g := fun s : ℝ => lam * Real.log s) hA h2
      have ec : deriv (fun _ : ℝ => Real.log C + lam * Real.log (h X)) τ = 0 := by simp
      simpa only [ec, h1.deriv, zero_add] using e
    rw [eτ, hder]
    calc τ * (lam * τ⁻¹) = lam * (τ * τ⁻¹) := by ring
      _ = lam := by rw [mul_inv_cancel₀ hτ.ne', mul_one]
  have hTX : fderiv ℝ (fun Y => Real.log (C * (τ * h Y) ^ lam)) X (eulerDirection r X)
      = lam * (fderiv ℝ h X (eulerDirection r X) / h X) := by
    have hsplit : ∀ᶠ Y in 𝓝 X, Real.log (C * (τ * h Y) ^ lam)
        = (Real.log C + lam * Real.log τ) + lam * Real.log (h Y) := by
      filter_upwards [hpos] with Y hY
      have hτY : 0 < τ * h Y := mul_pos hτ hY
      rw [Real.log_mul (ne_of_gt hC) (ne_of_gt (Real.rpow_pos_of_pos hτY lam)),
        Real.log_rpow hτY, Real.log_mul hτ.ne' (ne_of_gt hY)]
      ring
    have eX : fderiv ℝ (fun Y => Real.log (C * (τ * h Y) ^ lam)) X
        = fderiv ℝ (fun Y => (Real.log C + lam * Real.log τ) + lam * Real.log (h Y)) X :=
      Filter.EventuallyEq.fderiv_eq hsplit
    have hlw : HasFDerivAt (fun Y => Real.log (h Y)) ((h X)⁻¹ • fderiv ℝ h X) X :=
      HasFDerivAt.log hFh (ne_of_gt hXpos)
    have hXfull : fderiv ℝ (fun Y => (Real.log C + lam * Real.log τ) + lam * Real.log (h Y)) X
        = lam • fderiv ℝ (fun Y => Real.log (h Y)) X := by
      have d1 : DifferentiableAt ℝ (fun _ : Space n => Real.log C + lam * Real.log τ) X :=
        differentiableAt_const _
      have d2 : DifferentiableAt ℝ (fun Y => lam * Real.log (h Y)) X :=
        (hlw.const_mul lam).differentiableAt
      have e := fderiv_fun_add (f := fun _ : Space n => Real.log C + lam * Real.log τ)
        (g := fun Y => lam * Real.log (h Y)) d1 d2
      have ec : fderiv ℝ (fun _ : Space n => Real.log C + lam * Real.log τ) X = 0 := by simp
      have el : fderiv ℝ (fun Y => lam * Real.log (h Y)) X
          = lam • ((h X)⁻¹ • fderiv ℝ h X) :=
        (hlw.const_mul lam).fderiv
      have ef : fderiv ℝ (fun Y => Real.log (h Y)) X = (h X)⁻¹ • fderiv ℝ h X := hlw.fderiv
      rw [show (fun Y : Space n => (Real.log C + lam * Real.log τ) + lam * Real.log (h Y))
          = (fun y => (fun _ : Space n => Real.log C + lam * Real.log τ) y + (fun Y => lam * Real.log (h Y)) y) from rfl,
        e, ec, el, ef, zero_add]
    have e1 : fderiv ℝ (fun Y => Real.log (C * (τ * h Y) ^ lam)) X (eulerDirection r X)
        = fderiv ℝ (fun Y => (Real.log C + lam * Real.log τ) + lam * Real.log (h Y)) X
          (eulerDirection r X) := by
      simpa only [] using congrArg (fun F => F (eulerDirection r X)) eX
    have e2 : fderiv ℝ (fun Y => (Real.log C + lam * Real.log τ) + lam * Real.log (h Y)) X
        (eulerDirection r X)
        = (lam • fderiv ℝ (fun Y => Real.log (h Y)) X) (eulerDirection r X) := by
      simpa only [] using congrArg (fun F => F (eulerDirection r X)) hXfull
    have e3 := euler_fderiv_log h r X hh (ne_of_gt hXpos)
    rw [e1, e2, smul_apply, smul_eq_mul, e3]
  have hDK : b 0 * (h X) ^ lam + R X = H0 * lam * (h X) ^ lam + R X := by
    rw [hb0]
    ring
  have hmult : (lam + lam * (fderiv ℝ h X (eulerDirection r X) / h X))
      * (H0 * lam * (h X) ^ lam + R X) = lam * b X := by
    linear_combination lam * hkey
  have hsum : τ * deriv (fun s => Real.log (C * (s * h X) ^ lam)) τ
      + fderiv ℝ (fun Y => Real.log (C * (τ * h Y) ^ lam)) X (eulerDirection r X)
      = lam + lam * (fderiv ℝ h X (eulerDirection r X) / h X) := by
    rw [hTτ, hTX]
  rw [hsum, hDK, eq_div_iff hK]
  exact hmult

/-- The clock Jacobian from the multiplied-through key identity.

Dividing the Euler key identity by the positive correction turns its
multiplied-through form into the divided form the logarithmic derivative
consumes.
Source: 10-terminal.tex:282–298. -/
theorem clock_jacobian_of_key_identity
    (h : Space n → ℝ) (r : Fin n → ℝ) (X : Space n)
    (b R : Space n → ℝ) (H0 C lam : ℝ) (τ : ℝ)
    (hh : DifferentiableAt ℝ h X)
    (hpos : ∀ᶠ Y in 𝓝 X, 0 < h Y)
    (hτ : 0 < τ) (hC : 0 < C)
    (hkey : fderiv ℝ h X (eulerDirection r X) * (H0 * lam * (h X) ^ lam + R X)
      = (b X - R X - lam * H0 * (h X) ^ lam) * h X)
    (hb0 : b 0 = lam * H0)
    (hK : H0 * lam * (h X) ^ lam + R X ≠ 0) :
    τ * deriv (fun s => Real.log (C * (s * h X) ^ lam)) τ
      + fderiv ℝ (fun Y => Real.log (C * (τ * h Y) ^ lam)) X (eulerDirection r X)
      = lam * b X / (b 0 * (h X) ^ lam + R X) := by
  have hXne : h X ≠ 0 := ne_of_gt hpos.self_of_nhds
  have hkey' : fderiv ℝ h X (eulerDirection r X) / h X * (H0 * lam * (h X) ^ lam + R X)
      = b X - R X - lam * H0 * (h X) ^ lam := by
    rw [div_mul_eq_mul_div, div_eq_iff hXne]
    exact hkey
  exact clock_jacobian_additive h r X b R H0 C lam τ hh hpos hτ hC hkey' hb0 hK

#print axioms Hilbert16.BoxKernels.clock_jacobian_of_key_identity

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.clock_jacobian_additive
