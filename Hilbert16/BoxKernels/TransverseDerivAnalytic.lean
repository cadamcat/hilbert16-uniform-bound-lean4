import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.JointFactorPiAnalytic
import Hilbert16.BoxKernels.PowerFactorSlice
/-!
# Analyticity of the joint transverse derivative

Differentiating an analytic map preserves analyticity, and evaluating the
derivative at a fixed direction is a bounded linear operation. The joint
transverse derivative in the state direction is therefore analytic at every
slice point. This is the map the transverse setup composes with the profile
root.
Source: 09-subdivision.tex:69–76; 10-terminal.tex:199–218.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The joint transverse derivative in the state direction is analytic. -/
theorem joint_transverse_deriv_analytic
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    (w₀ : Space (N.profiles.count + 1))
    (hmem : ((fun j => w₀ j.castSucc), w₀ (Fin.last N.profiles.count)) ∈
      powerFactorSlice N p) :
    AnalyticAt ℝ (fun w : Space (N.profiles.count + 1) =>
      fderiv ℝ (fun u : Space (N.profiles.count + 1) =>
        N.factor.value p (fun j => u j.castSucc)
          (u (Fin.last N.profiles.count))) w
        (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
          Space (N.profiles.count + 1))) w₀ := by
  have hF : AnalyticAt ℝ (fun w : Space (N.profiles.count + 1) =>
      N.factor.value p (fun j => w j.castSucc)
        (w (Fin.last N.profiles.count))) w₀ :=
    jointFactor_pi_analytic N p w₀ hmem
  have hG : AnalyticAt ℝ (fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
      N.factor.value p (fun j => w j.castSucc)
        (w (Fin.last N.profiles.count)))) w₀ :=
    AnalyticAt.fderiv hF
  let ev : (Space (N.profiles.count + 1) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ
      (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
        Space (N.profiles.count + 1))
  have heval :
      AnalyticAt ℝ (fun φ : (Space (N.profiles.count + 1) →L[ℝ] ℝ) =>
        φ (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
          Space (N.profiles.count + 1)))
        ((fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
          N.factor.value p (fun j => w j.castSucc)
            (w (Fin.last N.profiles.count)))) w₀) := by
    have h := ev.analyticAt ((fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
      N.factor.value p (fun j => w j.castSucc)
        (w (Fin.last N.profiles.count)))) w₀)
    have hfun : (⇑ev) = fun φ => φ (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
        Space (N.profiles.count + 1)) := by
      funext φ
      exact ContinuousLinearMap.apply_apply _ _
    rw [hfun] at h
    exact h
  simpa using AnalyticAt.fun_comp
    (g := fun φ : (Space (N.profiles.count + 1) →L[ℝ] ℝ) =>
      φ (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
        Space (N.profiles.count + 1)))
    (f := fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
      N.factor.value p (fun j => w j.castSucc)
        (w (Fin.last N.profiles.count))))
    (x := w₀) heval hG

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.joint_transverse_deriv_analytic
