import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Partial derivatives along the state of analytic functions
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint.Elimination

/- Proof sketch. On the open set `V`, `f` is differentiable, so by the chain rule
through `z ↦ (x.1, z, x.2.2)` (derivative `(0, 1, 0)`) the state derivative equals
`fderiv ℂ f x (0, 1, 0)`; `AnalyticOnNhd.fderiv` and application to a fixed vector
give analyticity (`AnalyticOnNhd.congr` on the open set). -/
/-- The state derivative of an analytic function on an open set is analytic. -/
theorem analyticOnNhd_stateDeriv {p : ℕ} {V : Set (OneRatePoint p)} (hV : IsOpen V)
    {f : OneRatePoint p → ℂ} (hf : AnalyticOnNhd ℂ f V) :
    AnalyticOnNhd ℂ (fun x => deriv (fun z => f (x.1, z, x.2.2)) x.2.1) V := by
  let v : OneRatePoint p := (0, 1, 0)
  have hFderiv : AnalyticOnNhd ℂ (fun x => fderiv ℂ f x) V := hf.fderiv_of_isOpen hV
  have hEval : AnalyticOnNhd ℂ
      (fun x => fderiv ℂ f x v) V := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℂ ℂ v).comp_analyticOnNhd hFderiv)
  apply AnalyticOnNhd.congr hV hEval
  intro x hx
  have hline : HasDerivAt (fun z : ℂ => (x.1, z, x.2.2))
      v x.2.1 := by
    have hfst : HasDerivAt (fun _ : ℂ => x.1) 0 x.2.1 :=
      hasDerivAt_const (x := x.2.1) (c := x.1)
    have hstate : HasDerivAt (fun z : ℂ => z) 1 x.2.1 := hasDerivAt_id _
    have hparams : HasDerivAt (fun _ : ℂ => x.2.2) 0 x.2.1 :=
      hasDerivAt_const (x := x.2.1) (c := x.2.2)
    simpa [v] using hfst.prodMk (hstate.prodMk hparams)
  have hderiv : deriv (fun z : ℂ => f (x.1, z, x.2.2)) x.2.1 = fderiv ℂ f x v := by
    rw [← fderiv_apply_one_eq_deriv]
    change (fderiv ℂ (f ∘ (fun z : ℂ => (x.1, z, x.2.2))) x.2.1) 1 = _
    rw [fderiv_comp x.2.1 ((hf x hx).differentiableAt) hline.differentiableAt]
    rw [ContinuousLinearMap.comp_apply, fderiv_apply_one_eq_deriv, hline.deriv]
  exact hderiv.symm

end Hilbert16.OneRateLayers
