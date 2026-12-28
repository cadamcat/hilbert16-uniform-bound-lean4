import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LimitingComplexJacobian
import Hilbert16.CleanRoom.Calculus.OrdinaryTerminal
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.TerminalModels.RealFactorCharts
/-! # Complex regularity through an admitted real root -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.ImplicitRoots
open scoped Topology ContDiff

variable {p q : ℕ}

/-- At the actual real root, the complex derivative in the solved variables
is the complexification of the real implicit Jacobian. Source:
`04-calculus.tex:675–687,905–925`. -/
theorem complexUnknownJacobian_invertible (P : RealRegularImplicitProblem p q) (B : RealOrdinaryBranch P)
    {y : Space p} (source : y ∈ P.sourceDomain)
    (K : ComplexSpace p × ComplexSpace q → ComplexSpace q)
    (analytic : AnalyticAt ℂ K (complexifyLinear p y, complexifyLinear q (B.value y)))
    (agrees : ∀ᶠ v : Space p × Space q in 𝓝 (y, B.value y),
      K (complexifyLinear p v.1, complexifyLinear q v.2) =
        complexifyLinear q (P.equation (Fin.append v.1 v.2))) :
    let z := (complexifyLinear p y, complexifyLinear q (B.value y))
    ((fderiv ℂ K z).comp (ContinuousLinearMap.inr ℂ (ComplexSpace p) (ComplexSpace q))).IsInvertible := by
  let z : ComplexSpace p × ComplexSpace q := (complexifyLinear p y, complexifyLinear q (B.value y))
  let Jc := (fderiv ℂ K z).comp (ContinuousLinearMap.inr ℂ (ComplexSpace p) (ComplexSpace q))
  let Jr := B.jacobian y
  have complexDerivative : HasFDerivAt (fun x => K (z.1, x)) Jc z.2 :=
    analytic.differentiableAt.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right _ _)
  have realDerivative : HasFDerivAt (fun x => P.equation (Fin.append y x))
      Jr.toContinuousLinearMap (B.value y) := by
    have room := P.full_room y source (B.value y)
      (Metric.closedBall_subset_closedBall (by linarith [P.radius_positive]) (B.inside y source))
    have placement : DifferentiableAt ℝ (fun x : Space q => Fin.append y x) (B.value y) := by
      simpa only [Function.comp_def, appendL_apply] using
        ((appendL ℝ ℝ p q).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right y (B.value y))).differentiableAt
    have diff := (P.analytic _ room).differentiableAt.comp _ placement
    exact (B.actual_jacobian y source) ▸ diff.hasFDerivAt
  have slice : (fun x : Space q => K (z.1, complexifyLinear q x)) =ᶠ[𝓝 (B.value y)]
      fun x => complexifyLinear q (P.equation (Fin.append y x)) := by
    exact (continuous_const.prodMk continuous_id).continuousAt.eventually agrees
  have C' : HasFDerivAt (fun x : Space q => K (z.1, complexifyLinear q x))
      ((Jc.restrictScalars ℝ).comp (complexifyLinear q)) (B.value y) :=
    HasFDerivAt.comp (g := fun x : ComplexSpace q => K (z.1, x)) (f := complexifyLinear q)
      (B.value y) (complexDerivative.restrictScalars ℝ) (complexifyLinear q).hasFDerivAt
  have R' : HasFDerivAt (fun x : Space q => K (z.1, complexifyLinear q x))
      ((complexifyLinear q).comp Jr.toContinuousLinearMap) (B.value y) :=
    ((complexifyLinear q).hasFDerivAt.comp _ realDerivative).congr_of_eventuallyEq slice
  have equal := C'.fderiv.symm.trans R'.fderiv
  have onReal (x : Space q) : Jc (complexifyLinear q x) = complexifyLinear q (Jr x) :=
    congrArg (fun L : Space q →L[ℝ] ComplexSpace q => L x) equal
  let J := limitingComplexJacobian Jr
  have same : Jc = J.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    let re : Space q := fun i => (x i).re
    let im : Space q := fun i => (x i).im
    have split : x = complexifyLinear q re + Complex.I • complexifyLinear q im := by
      funext i
      change x i = ((x i).re : ℂ) + Complex.I * ((x i).im : ℂ)
      rw [mul_comm]
      exact (Complex.re_add_im (x i)).symm
    rw [split, map_add, map_add, map_smul, map_smul, onReal, onReal]
    exact congrArg₂ (· + ·)
      (limitingComplexJacobian_real Jr re).symm
      (congrArg (Complex.I • ·) (limitingComplexJacobian_real Jr im).symm)
  exact ⟨J, same.symm⟩

/-- Invertibility of the ordinary derivative persists in a complex
neighborhood of the admitted real root. The real-linear derivative used
by the sheet is the restriction of the complex derivative.
Source: `04-calculus.tex:675–687,905–925`. -/
theorem complexUnknownJacobian_regular_near (P : RealRegularImplicitProblem p q) (B : RealOrdinaryBranch P)
    {y : Space p} (source : y ∈ P.sourceDomain)
    (K : ComplexSpace p × ComplexSpace q → ComplexSpace q)
    (analytic : AnalyticAt ℂ K (complexifyLinear p y, complexifyLinear q (B.value y)))
    (agrees : ∀ᶠ v : Space p × Space q in 𝓝 (y, B.value y),
      K (complexifyLinear p v.1, complexifyLinear q v.2) =
        complexifyLinear q (P.equation (Fin.append v.1 v.2))) :
    ∀ᶠ v in 𝓝 (complexifyLinear p y, complexifyLinear q (B.value y)),
      Function.Bijective (fderiv ℝ (fun x => K (v.1, x)) v.2) := by
  let z : ComplexSpace p × ComplexSpace q := (complexifyLinear p y, complexifyLinear q (B.value y))
  let put := ContinuousLinearMap.inr ℂ (ComplexSpace p) (ComplexSpace q)
  let J (v : ComplexSpace p × ComplexSpace q) := (fderiv ℂ K v).comp put
  have inv : (J z).IsInvertible := complexUnknownJacobian_invertible P B source K analytic agrees
  let comp : ((ComplexSpace p × ComplexSpace q) →L[ℂ] ComplexSpace q) →L[ℂ] (ComplexSpace q →L[ℂ] ComplexSpace q) :=
    (ContinuousLinearMap.compL ℂ (ComplexSpace q) (ComplexSpace p × ComplexSpace q) (ComplexSpace q)).flip put
  have smoother : ContDiffAt ℂ 1 K z := analytic.contDiffAt
  have continuous : ContinuousAt J z := comp.continuous.continuousAt.comp (smoother.continuousAt_fderiv (by simp))
  filter_upwards [continuous.eventually inv.eventually_nhds, analytic.eventually_analyticAt] with w invertible smooth
  have derivative : HasFDerivAt (fun x => K (w.1, x)) (J w) w.2 :=
    smooth.differentiableAt.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right _ _)
  rw [(derivative.restrictScalars ℝ).fderiv]
  obtain ⟨e, he⟩ := invertible
  rw [← he]
  exact e.bijective

#print axioms complexUnknownJacobian_invertible
#print axioms complexUnknownJacobian_regular_near

end Hilbert16.CleanRoom
