import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Partial derivatives along the slow time of analytic functions
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint.Elimination

/- Proof sketch. As for the state derivative, with `s ↦ (s, x.2.1, x.2.2)` of
derivative `(1, 0, 0)`: the time derivative is `fderiv ℂ f x (1, 0, 0)` on the open
set, analytic by `AnalyticOnNhd.fderiv`. -/
/-- The slow-time derivative of an analytic function on an open set is analytic. -/
theorem analyticOnNhd_timeDeriv {p : ℕ} {V : Set (OneRatePoint p)} (hV : IsOpen V)
    {f : OneRatePoint p → ℂ} (hf : AnalyticOnNhd ℂ f V) :
    AnalyticOnNhd ℂ (fun x => deriv (fun s => f (s, x.2.1, x.2.2)) x.1) V := by
  let e : OneRatePoint p := (1, 0)
  have hF : AnalyticOnNhd ℂ (fun x => fderiv ℂ f x e) V := by
    exact (ContinuousLinearMap.apply ℂ (Fₗ := ℂ) e).comp_analyticOnNhd
      (hf.fderiv_of_isOpen hV)
  refine hF.congr hV ?_
  intro x hx
  have hcurve : HasFDerivAt (fun s : ℂ => (s, x.2.1, x.2.2))
      (ContinuousLinearMap.inl ℂ ℂ (ℂ × Hilbert16.Blueprint.ComplexSpace p)) x.1 := by
    exact hasFDerivAt_prodMk_left x.1 (x.2.1, x.2.2)
  have hcomp := (hf x hx).differentiableAt.hasFDerivAt.comp x.1 hcurve
  simpa [e, Function.comp_def] using hcomp.hasDerivAt.deriv.symm

end Hilbert16.OneRateLayers
