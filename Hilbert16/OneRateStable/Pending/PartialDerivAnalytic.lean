import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic
/-!
# Analyticity of a partial derivative

The derivative of a jointly analytic function in its first complex variable
is jointly analytic.
-/

noncomputable section

namespace Hilbert16.OneRateStable

/- Proof sketch. On `U`, `f` is differentiable, so by the chain rule
(`HasFDerivAt.comp_hasDerivAt` with `s ↦ (s, x.2)`, derivative `(1, 0)`)
`deriv (fun s => f (s, x.2)) x.1 = fderiv ℂ f x (1, 0)`. The map
`x ↦ fderiv ℂ f x` is analytic on `U` (`AnalyticOnNhd.fderiv_of_isOpen`); compose with the
continuous linear evaluation at `(1, 0)` (`ContinuousLinearMap.apply`) and conclude with
`AnalyticOnNhd.congr`. -/
/-- The first partial derivative of a jointly analytic function is analytic. -/
theorem analyticOnNhd_deriv_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set (ℂ × E)} (hU : IsOpen U) {f : ℂ × E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun x : ℂ × E => deriv (fun s => f (s, x.2)) x.1) U := by
  have h_fderiv : AnalyticOnNhd ℂ (fderiv ℂ f) U := hf.fderiv_of_isOpen hU
  have h_eval : AnalyticOnNhd ℂ (fun x : ℂ × E => fderiv ℂ f x (1, 0)) U :=
    (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : E))).comp_analyticOnNhd h_fderiv
  refine h_eval.congr hU (fun x hx => ?_)
  have hdiff : DifferentiableAt ℂ f x := (hf x hx).differentiableAt
  have hf' : HasFDerivAt f (fderiv ℂ f x) x := hdiff.hasFDerivAt
  have hg : HasFDerivAt (fun s : ℂ => (s, x.2)) (ContinuousLinearMap.inl ℂ ℂ E) x.1 :=
    hasFDerivAt_prodMk_left x.1 x.2
  have hcomp : HasFDerivAt (fun s : ℂ => f (s, x.2))
      ((fderiv ℂ f x).comp (ContinuousLinearMap.inl ℂ ℂ E)) x.1 :=
    hf'.comp x.1 hg
  have hderiv : deriv (fun s : ℂ => f (s, x.2)) x.1 =
      ((fderiv ℂ f x).comp (ContinuousLinearMap.inl ℂ ℂ E)) 1 :=
    hcomp.hasDerivAt.deriv
  exact hderiv.symm

end Hilbert16.OneRateStable
