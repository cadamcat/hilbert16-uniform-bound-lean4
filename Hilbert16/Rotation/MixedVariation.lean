import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.Rotation.Basic
import Hilbert16.Rotation.ParameterFlow
/-!
# Parameter variations of analytic planar solutions

Symmetry of the second derivative identifies the time derivative of parameter variation with
the parameter derivative of velocity. Differentiating the rotation family then gives the
inhomogeneous variational equation.
-/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint Filter
open scoped Topology

/-- The time derivative of a parameter derivative equals the parameter derivative of velocity
for a jointly analytic two-variable map. -/
theorem hasDerivAt_parameter_variation {H : ℝ × ℝ → Plane} {a t : ℝ}
    (hH : AnalyticAt ℝ H (a, t)) :
    HasDerivAt (fun s => fderiv ℝ H (a, s) (1, 0))
      (deriv (fun μ => fderiv ℝ H (μ, t) (0, 1)) a) t := by
  let B := fderiv ℝ (fderiv ℝ H) (a, t)
  have htime : HasDerivAt (fun s => fderiv ℝ H (a, s)) (B (0, 1)) t :=
    hH.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t a).prodMk (hasDerivAt_id t))
  have hparam : HasDerivAt (fun μ => fderiv ℝ H (μ, t)) (B (1, 0)) a :=
    hH.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_id a).prodMk (hasDerivAt_const a t))
  have htime' := htime.clm_apply (hasDerivAt_const t ((1, 0) : ℝ × ℝ))
  have hparam' := hparam.clm_apply (hasDerivAt_const a ((0, 1) : ℝ × ℝ))
  have hsym : B (0, 1) (1, 0) = B (1, 0) (0, 1) :=
    hH.contDiffAt.isSymmSndFDerivAt_of_omega (0, 1) (1, 0)
  simpa [hparam'.deriv, hsym] using htime'

/-- The derivative of the rotated velocity along a varying initial-state family at parameter
zero is the homogeneous state variation plus the quarter-turn forcing. -/
theorem hasDerivAt_rotated_velocity {V : PolynomialVectorField} {x : ℝ → Plane} {u : Plane}
    (hx : HasDerivAt x u 0) :
    HasDerivAt (fun μ => (rotate V μ).toFun (x μ))
      (fderiv ℝ V.toFun (x 0) u + quarterTurn (V.toFun (x 0))) 0 := by
  have hv := (Hilbert16.Flows.PolynomialVectorField.analyticAt V (x 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hx
  have hv₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := V.toFun (x 0))).comp_hasDerivAt 0 hv
  have hv₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := V.toFun (x 0))).comp_hasDerivAt 0 hv
  convert (hv₁.sub ((hasDerivAt_id 0).mul hv₂)).prodMk
    (hv₂.add ((hasDerivAt_id 0).mul hv₁)) using 1 <;>
    simp [rotate_toFun, quarterTurn, Function.comp_def]
  ext <;> simp [sub_eq_add_neg]

/-- An analytic rotated-family solution satisfies the parameter-variation ODE. Only the ODE
at the fixed time, for nearby parameters, is needed. -/
theorem hasDerivAt_rotation_parameter_variation {V : PolynomialVectorField}
    {H : ℝ × ℝ → Plane} {t : ℝ} (hH : AnalyticAt ℝ H (0, t))
    (hode : ∀ᶠ μ in 𝓝 (0 : ℝ), HasDerivAt (fun s => H (μ, s))
      ((rotate V μ).toFun (H (μ, t))) t) :
    HasDerivAt (fun s => fderiv ℝ H (0, s) (1, 0))
      (fderiv ℝ V.toFun (H (0, t)) (fderiv ℝ H (0, t) (1, 0)) +
        quarterTurn (V.toFun (H (0, t)))) t := by
  have hnear : ∀ᶠ μ in 𝓝 (0 : ℝ), AnalyticAt ℝ H (μ, t) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hH.eventually_analyticAt
  have hvelocity : (fun μ => fderiv ℝ H (μ, t) (0, 1)) =ᶠ[𝓝 (0 : ℝ)]
      (fun μ => (rotate V μ).toFun (H (μ, t))) := by
    filter_upwards [hnear, hode] with μ hμ hsol
    have h := hμ.differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t μ).prodMk (hasDerivAt_id t))
    exact h.unique hsol
  have hstate : HasDerivAt (fun μ => H (μ, t)) (fderiv ℝ H (0, t) (1, 0)) 0 :=
    hH.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t))
  have hright := hasDerivAt_rotated_velocity (V := V) hstate
  have hderiv : deriv (fun μ => fderiv ℝ H (μ, t) (0, 1)) 0 =
      fderiv ℝ V.toFun (H (0, t)) (fderiv ℝ H (0, t) (1, 0)) +
        quarterTurn (V.toFun (H (0, t))) :=
    (hright.congr_of_eventuallyEq hvelocity).deriv
  simpa only [hderiv] using hasDerivAt_parameter_variation hH

end Hilbert16.Rotation
