import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.Rotation.MixedVariation
/-! # Homogeneous state variations of analytic polynomial flows -/

noncomputable section

namespace Hilbert16.Rotation

open Filter
open scoped Topology

/-- Differentiating an analytic solution family in its initial coordinate gives the homogeneous
variational equation. -/
theorem hasDerivAt_state_variation {V : PolynomialVectorField} {H : ℝ × ℝ → Plane}
    {r t : ℝ} (hH : AnalyticAt ℝ H (r, t))
    (hode : ∀ᶠ s in 𝓝 r, HasDerivAt (fun u => H (s, u)) (V.toFun (H (s, t))) t) :
    HasDerivAt (fun u => fderiv ℝ H (r, u) (1, 0))
      (fderiv ℝ V.toFun (H (r, t)) (fderiv ℝ H (r, t) (1, 0))) t := by
  have hnear : ∀ᶠ s in 𝓝 r, AnalyticAt ℝ H (s, t) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hH.eventually_analyticAt
  have hvelocity : (fun s => fderiv ℝ H (s, t) (0, 1)) =ᶠ[𝓝 r]
      (fun s => V.toFun (H (s, t))) := by
    filter_upwards [hnear, hode] with s hs hsol
    have h := hs.differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    exact h.unique hsol
  have hstate : HasDerivAt (fun s => H (s, t)) (fderiv ℝ H (r, t) (1, 0)) r :=
    hH.differentiableAt.hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))
  have hright := (Hilbert16.Flows.PolynomialVectorField.analyticAt V (H (r, t))).differentiableAt.hasFDerivAt.comp_hasDerivAt r hstate
  have hderiv : deriv (fun s => fderiv ℝ H (s, t) (0, 1)) r =
      fderiv ℝ V.toFun (H (r, t)) (fderiv ℝ H (r, t) (1, 0)) :=
    (hright.congr_of_eventuallyEq hvelocity).deriv
  simpa only [hderiv] using hasDerivAt_parameter_variation hH

end Hilbert16.Rotation
