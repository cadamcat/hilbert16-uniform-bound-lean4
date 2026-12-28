import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LimitingComplexJacobian
import Hilbert16.CleanRoom.Calculus.OrdinaryTerminal
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.TerminalModels.RealFactorCharts
/-! # The holomorphic root germ through an admitted real root -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.ImplicitRoots
open scoped Topology ContDiff

variable {p q : ℕ}

/-- The holomorphic equation and the real equation have the same local
reading on the real slice. The chosen holomorphic root therefore
extends the actual real branch, and is unique in its independent
complex source and unknown germs.
Source: `04-calculus.tex:675–687,905–925`. -/
theorem holomorphicRoot_of_realBranch (P : RealRegularImplicitProblem p q) (B : RealOrdinaryBranch P)
    {y : Space p} (source : y ∈ P.sourceDomain)
    (K : ComplexSpace p × ComplexSpace q → ComplexSpace q)
    (analytic : AnalyticAt ℂ K (complexifyLinear p y, complexifyLinear q (B.value y)))
    (agrees : ∀ᶠ v : Space p × Space q in 𝓝 (y, B.value y),
      K (complexifyLinear p v.1, complexifyLinear q v.2) =
        complexifyLinear q (P.equation (Fin.append v.1 v.2))) :
    ∃ c : ComplexSpace p → ComplexSpace q,
      AnalyticAt ℂ c (complexifyLinear p y) ∧ c (complexifyLinear p y) = complexifyLinear q (B.value y) ∧
      (∀ᶠ z in 𝓝 (complexifyLinear p y), K (z, c z) = 0) ∧
      (∀ᶠ v in 𝓝 (complexifyLinear p y, complexifyLinear q (B.value y)), K v = 0 ↔ c v.1 = v.2) ∧
      ∀ᶠ t in 𝓝 y, c (complexifyLinear p t) = complexifyLinear q (B.value t) := by
  let z : ComplexSpace p × ComplexSpace q := (complexifyLinear p y, complexifyLinear q (B.value y))
  let Jc := (fderiv ℂ K z).comp (ContinuousLinearMap.inr ℂ (ComplexSpace p) (ComplexSpace q))
  let Jr := B.jacobian y
  have Kzero : K z = 0 := by
    have h := agrees.self_of_nhds
    change K z = complexifyLinear q (P.equation (Fin.append y (B.value y))) at h
    simpa only [B.equation y source, map_zero] using h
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
  have inv : Jc.IsInvertible := ⟨J, same.symm⟩
  let smooth : ContDiffAt ℂ ω K z := analytic.contDiffAt
  let c := smooth.implicitFunction (by simp) inv
  have actual : c z.1 = z.2 := smooth.implicitFunction_apply_self (by simp) inv
  have regular : AnalyticAt ℂ c z.1 := (smooth.contDiffAt_implicitFunction (by simp) inv).analyticAt
  have zero : ∀ᶠ t in 𝓝 z.1, K (t, c t) = 0 := by
    simpa only [Kzero] using smooth.eventually_apply_implicitFunction (by simp) inv
  have unique : ∀ᶠ v in 𝓝 z, K v = 0 ↔ c v.1 = v.2 := by
    simpa only [Kzero] using smooth.eventually_apply_eq_iff_implicitFunction (by simp) inv
  refine ⟨c, regular, actual, zero, unique, ?_⟩
  have contB := (B.analytic _ source).continuousAt
  have realCurve : ContinuousAt (fun t => (t, B.value t)) y := continuous_id.continuousAt.prodMk contB
  have complexCurve : ContinuousAt (fun t => (complexifyLinear p t, complexifyLinear q (B.value t))) y :=
    (complexifyLinear p).continuous.continuousAt.prodMk
      ((complexifyLinear q).continuous.continuousAt.comp contB)
  filter_upwards [realCurve.eventually agrees, complexCurve.eventually unique, P.source_open.mem_nhds source]
    with t tie one ht
  apply one.mp
  rw [tie, B.equation t ht, map_zero]

#print axioms holomorphicRoot_of_realBranch

end Hilbert16.CleanRoom
