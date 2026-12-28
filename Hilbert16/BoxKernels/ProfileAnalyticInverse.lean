import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.ProfileJacobianOrigin
import Hilbert16.TerminalModels.AnalyticInverse
/-!
# Analytic profile inverse from the identity Jacobian

The zero-exponent change of variables is analytic at the origin with
identity derivative, so the analytic inverse function theorem supplies an
analytic local inverse with both composition identities. This is the
coordinate change the normalized zero-exponent equation is read in.
Source: 10-terminal.tex:220–230.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Filter
open scoped Topology

variable {n : ℕ}

/-- The profile change of variables is analytic at the origin. -/
theorem profile_map_analytic_at_origin
    (H R : Space n → ℝ) (r : Fin n → ℝ)
    (hH : AnalyticAt ℝ H (0 : Space n)) (hR : AnalyticAt ℝ R (0 : Space n))
    (hR0 : R (0 : Space n) ≠ 0) :
    AnalyticAt ℝ (fun X : Space n => fun j : Fin n =>
      X j * Real.exp (r j * (H X / R X))) (0 : Space n) := by
  have hQR : AnalyticAt ℝ (fun X : Space n => H X / R X) (0 : Space n) :=
    hH.div hR hR0
  apply AnalyticAt.pi
  intro j
  have hXj : AnalyticAt ℝ (fun X : Space n => X j) (0 : Space n) :=
    (ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt (0 : Space n)
  have hEj : AnalyticAt ℝ (fun X : Space n => Real.exp (r j * (H X / R X)))
      (0 : Space n) := by
    have e1 : AnalyticAt ℝ (fun X : Space n => r j * (H X / R X))
        (0 : Space n) :=
      analyticAt_const.mul hQR
    exact e1.rexp'
  exact hXj.mul hEj

/-- The profile change of variables has an analytic local inverse. -/
theorem analytic_profile_inverse_at_origin
    (H R : Space n → ℝ) (r : Fin n → ℝ)
    (hH : AnalyticAt ℝ H (0 : Space n)) (hR : AnalyticAt ℝ R (0 : Space n))
    (hH0 : H 0 = 0) (hR0 : R (0 : Space n) ≠ 0) :
    ∃ g : Space n → Space n, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      (∀ᶠ X in 𝓝 (0 : Space n),
        g ((fun Y : Space n => fun j : Fin n =>
          Y j * Real.exp (r j * (H Y / R Y))) X) = X) ∧
      (∀ᶠ Y in 𝓝 (0 : Space n),
        (fun X : Space n => fun j : Fin n =>
          X j * Real.exp (r j * (H X / R X))) (g Y) = Y) := by
  have hY := profile_map_analytic_at_origin H R r hH hR hR0
  have hjac := profile_map_jacobian_at_origin H R r hH hR hH0 hR0
  have hY0 : (fun j : Fin n => (0 : Space n) j
      * Real.exp (r j * (H (0 : Space n) / R (0 : Space n)))) = 0 := by
    funext j
    simp
  have hi : fderiv ℝ (fun X : Space n => fun j : Fin n =>
      X j * Real.exp (r j * (H X / R X))) (0 : Space n)
      = (ContinuousLinearEquiv.refl ℝ (Space n)).toContinuousLinearMap := by
    rw [hjac]
    exact (ContinuousLinearEquiv.coe_refl).symm
  obtain ⟨g, hg, hg0, hleft, hright⟩ :=
    analytic_inverse_at _ _ hY (ContinuousLinearEquiv.refl ℝ (Space n)) hi
  rw [hY0] at hg hg0 hright
  exact ⟨g, hg, hg0, hleft, hright⟩

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.profile_map_analytic_at_origin
#print axioms Hilbert16.BoxKernels.analytic_profile_inverse_at_origin
