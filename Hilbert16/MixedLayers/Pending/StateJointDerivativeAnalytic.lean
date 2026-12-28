import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastHomologicalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Source: `08-mixed.tex:1–39,836–850,1084–1092`.

On V, hF.fderiv_of_isOpen hV is analytic as a continuous-linear-map-valued function. Evaluate at the fixed state direction(0,1,0). At each point x, the affine slice v -> (x.h,v,x.eta) has that derivative; the chain rule identifies the scalar state derivative with fderiv F x applied to this direction. Use analytic congruence on the open set V to obtain the literal stateJointDerivative function.
Constants: no domain shrink; differentiates ONLY the independent state slot, holding h and eta fixed. -/
theorem stateJointDerivative_analytic (S : MixedSpec)
    (V : Set (StateHomologicalPoint S)) (hV : IsOpen V)
    (F : StateHomologicalPoint S → ℂ) (hF : AnalyticOnNhd ℂ F V) :
    AnalyticOnNhd ℂ (stateJointDerivative S F) V := by
  let v : StateHomologicalPoint S := (0, 1, 0)
  have hFderiv : AnalyticOnNhd ℂ (fun x => fderiv ℂ F x) V :=
    hF.fderiv_of_isOpen hV
  have hEval : AnalyticOnNhd ℂ (fun x => fderiv ℂ F x v) V := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℂ ℂ v).comp_analyticOnNhd hFderiv)
  apply AnalyticOnNhd.congr hV hEval
  intro x hx
  have hline : HasDerivAt (fun z : ℂ => (x.1, z, x.2.2)) v x.2.1 := by
    have hfst : HasDerivAt (fun _ : ℂ => x.1) 0 x.2.1 :=
      hasDerivAt_const (x := x.2.1) (c := x.1)
    have hstate : HasDerivAt (fun z : ℂ => z) 1 x.2.1 := hasDerivAt_id _
    have hparams : HasDerivAt (fun _ : ℂ => x.2.2) 0 x.2.1 :=
      hasDerivAt_const (x := x.2.1) (c := x.2.2)
    simpa [v] using hfst.prodMk (hstate.prodMk hparams)
  have hderiv : deriv (fun z : ℂ => F (x.1, z, x.2.2)) x.2.1 = fderiv ℂ F x v := by
    rw [← fderiv_apply_one_eq_deriv]
    change (fderiv ℂ (F ∘ (fun z : ℂ => (x.1, z, x.2.2))) x.2.1) 1 = _
    rw [fderiv_comp x.2.1 ((hF x hx).differentiableAt) hline.differentiableAt]
    rw [ContinuousLinearMap.comp_apply, fderiv_apply_one_eq_deriv, hline.deriv]
  exact hderiv.symm

end Hilbert16.MixedLayers
