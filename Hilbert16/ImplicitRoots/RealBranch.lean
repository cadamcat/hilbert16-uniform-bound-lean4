import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.Contraction
/-!
# The real regular implicit branch

The near-identity contraction gives one root in the fixed unknown ball for
each admitted source point. The real analytic implicit-function theorem,
together with uniqueness in the ball, shows that these roots form one
analytic branch on the whole source domain.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Set Filter Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint

variable {p q : ℕ}

/-- The equation in pair form. -/
def realPairEquation (P : RealRegularImplicitProblem p q) : Space p × Space q → Space q :=
  fun z => P.equation (Fin.append z.1 z.2)

theorem realPairEquation_eq (P : RealRegularImplicitProblem p q) :
    realPairEquation P = P.equation ∘ appendL ℝ ℝ p q := by
  funext z; simp [realPairEquation]

theorem realPairEquation_analyticAt (P : RealRegularImplicitProblem p q) {y : Space p}
    {x : Space q} (h : Fin.append y x ∈ P.ambient) : AnalyticAt ℝ (realPairEquation P) (y, x) := by
  rw [realPairEquation_eq]
  exact (P.analytic _ h).comp_of_eq ((appendL ℝ ℝ p q).analyticAt (y, x)) (by simp)

theorem realPairEquation_differentiableAt (P : RealRegularImplicitProblem p q) {y : Space p}
    {x : Space q} (h : Fin.append y x ∈ P.ambient) :
    DifferentiableAt ℝ (realPairEquation P) (y, x) :=
  (realPairEquation_analyticAt P h).differentiableAt

theorem real_fiber_hasFDerivAt (P : RealRegularImplicitProblem p q) {y : Space p}
    {x : Space q} (h : Fin.append y x ∈ P.ambient) :
    HasFDerivAt (fun v => P.equation (Fin.append y v))
      ((fderiv ℝ (realPairEquation P) (y, x)).comp (ContinuousLinearMap.inr ℝ (Space p) (Space q))) x :=
  (realPairEquation_differentiableAt P h).hasFDerivAt.comp x (hasFDerivAt_prodMk_right y x)

theorem real_source_hasFDerivAt (P : RealRegularImplicitProblem p q) {y : Space p}
    {x : Space q} (h : Fin.append y x ∈ P.ambient) :
    HasFDerivAt (fun z => P.equation (Fin.append z x))
      ((fderiv ℝ (realPairEquation P) (y, x)).comp (ContinuousLinearMap.inl ℝ (Space p) (Space q))) y :=
  by
    have hg : HasFDerivAt (realPairEquation P) (fderiv ℝ (realPairEquation P) (y, x)) (y, x) :=
      (realPairEquation_differentiableAt P h).hasFDerivAt
    exact HasFDerivAt.comp (g := realPairEquation P) (f := fun e : Space p => (e, x)) y hg
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) y x)

theorem real_root_exists (P : RealRegularImplicitProblem p q) {y : Space p}
    (hy : y ∈ P.sourceDomain) :
    ∃ x ∈ closedBall P.root P.radius, P.equation (Fin.append y x) = 0 ∧
      ‖x - P.root‖ ≤ 2 * ‖P.linearization.symm (P.equation (Fin.append y P.root))‖ :=
  near_identity_root (fun v => P.equation (Fin.append y v)) P.linearization P.root
    (fun x hx => (real_fiber_hasFDerivAt P (P.full_room y hy x hx)).differentiableAt)
    (P.derivative_close y hy) (by linarith [P.residual_small y hy, P.radius_positive])

open Classical in
/-- The pointwise contraction root, extended by the base root off the source domain. -/
def realRoot (P : RealRegularImplicitProblem p q) (y : Space p) : Space q :=
  if hy : y ∈ P.sourceDomain then (real_root_exists P hy).choose else P.root

theorem realRoot_spec (P : RealRegularImplicitProblem p q) {y : Space p}
    (hy : y ∈ P.sourceDomain) :
    realRoot P y ∈ closedBall P.root P.radius ∧ P.equation (Fin.append y (realRoot P y)) = 0 ∧
      ‖realRoot P y - P.root‖ ≤
        2 * ‖P.linearization.symm (P.equation (Fin.append y P.root))‖ := by
  rw [realRoot, dif_pos hy]
  exact (real_root_exists P hy).choose_spec

theorem realRoot_unique (P : RealRegularImplicitProblem p q) {y : Space p}
    (hy : y ∈ P.sourceDomain) {x : Space q} (hx : x ∈ closedBall P.root P.radius)
    (h0 : P.equation (Fin.append y x) = 0) : x = realRoot P y := by
  have hc := near_identity_comparison (fun v => P.equation (Fin.append y v)) P.linearization
    (convex_closedBall P.root P.radius)
    (fun x hx => (real_fiber_hasFDerivAt P (P.full_room y hy x hx)).differentiableAt)
    (P.derivative_close y hy) hx (realRoot_spec P hy).1
  simp only [h0, (realRoot_spec P hy).2.1, sub_zero, map_zero, norm_zero, mul_zero] at hc
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hc)

theorem realRoot_inside (P : RealRegularImplicitProblem p q) {y : Space p}
    (hy : y ∈ P.sourceDomain) : realRoot P y ∈ closedBall P.root (P.radius / 2) := by
  rw [mem_closedBall, dist_eq_norm]
  have := (realRoot_spec P hy).2.2
  linarith [P.residual_small y hy]

theorem real_jacobian_exists (P : RealRegularImplicitProblem p q) {y : Space p}
    (hy : y ∈ P.sourceDomain) :
    ∃ e : Space q ≃L[ℝ] Space q, e.toContinuousLinearMap =
        fderiv ℝ (fun x => P.equation (Fin.append y x)) (realRoot P y) ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ 2 * ‖P.linearization.symm.toContinuousLinearMap‖ :=
  near_identity_equiv P.linearization _
    (P.derivative_close y hy _ (closedBall_subset_closedBall (by linarith [P.radius_positive])
      (realRoot_inside P hy)))

open Classical in
/-- The actual Jacobian, extended by the linearization off the source domain. -/
def realJacobian (P : RealRegularImplicitProblem p q) (y : Space p) : Space q ≃L[ℝ] Space q :=
  if hy : y ∈ P.sourceDomain then (real_jacobian_exists P hy).choose else P.linearization

theorem realJacobian_spec (P : RealRegularImplicitProblem p q) {y : Space p}
    (hy : y ∈ P.sourceDomain) :
    (realJacobian P y).toContinuousLinearMap =
        fderiv ℝ (fun x => P.equation (Fin.append y x)) (realRoot P y) ∧
      ‖(realJacobian P y).symm.toContinuousLinearMap‖ ≤
        2 * ‖P.linearization.symm.toContinuousLinearMap‖ := by
  rw [realJacobian, dif_pos hy]
  exact (real_jacobian_exists P hy).choose_spec

/-- Near each admitted source point the root agrees with an analytic implicit function, whose
strict derivative is given by the implicit derivative formula. -/
theorem realRoot_local (P : RealRegularImplicitProblem p q) {y₀ : Space p}
    (hy₀ : y₀ ∈ P.sourceDomain) :
    AnalyticAt ℝ (realRoot P) y₀ ∧
      fderiv ℝ (realRoot P) y₀ = -(realJacobian P y₀).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fun z => P.equation (Fin.append z (realRoot P y₀))) y₀) := by
  set u : Space p × Space q := (y₀, realRoot P y₀) with hu
  have hmem : Fin.append y₀ (realRoot P y₀) ∈ P.ambient :=
    P.full_room y₀ hy₀ _ (closedBall_subset_closedBall (by linarith [P.radius_positive])
      (realRoot_inside P hy₀))
  have hA := realPairEquation_analyticAt P hmem
  have cdf : ContDiffAt ℝ ω (realPairEquation P) u := hA.contDiffAt
  have hJ := realJacobian_spec P hy₀
  have hinr : (fderiv ℝ (realPairEquation P) u).comp (ContinuousLinearMap.inr ℝ (Space p) (Space q)) =
      (realJacobian P y₀).toContinuousLinearMap := by
    rw [hJ.1, (real_fiber_hasFDerivAt P hmem).fderiv]
  have hinl : (fderiv ℝ (realPairEquation P) u).comp (ContinuousLinearMap.inl ℝ (Space p) (Space q)) =
      fderiv ℝ (fun z => P.equation (Fin.append z (realRoot P y₀))) y₀ := by
    rw [(real_source_hasFDerivAt P hmem).fderiv]
  have if₂ : ((fderiv ℝ (realPairEquation P) u).comp
      (ContinuousLinearMap.inr ℝ (Space p) (Space q))).IsInvertible := ⟨realJacobian P y₀, hinr.symm⟩
  set ψ := cdf.implicitFunction (by simp) if₂ with hψ
  have hψ0 : ψ y₀ = realRoot P y₀ := cdf.implicitFunction_apply_self (by simp) if₂
  have hψeq := cdf.eventually_apply_implicitFunction (by simp) if₂
  have hψc : ContDiffAt ℝ ω ψ y₀ := cdf.contDiffAt_implicitFunction (by simp) if₂
  have hball : ∀ᶠ y in 𝓝 y₀, ψ y ∈ ball P.root P.radius := by
    apply hψc.continuousAt.preimage_mem_nhds
    apply isOpen_ball.mem_nhds
    rw [hψ0]
    exact closedBall_subset_ball (by linarith [P.radius_positive]) (realRoot_inside P hy₀)
  have hloc : ψ =ᶠ[𝓝 y₀] realRoot P := by
    filter_upwards [hψeq, hball, P.source_open.mem_nhds hy₀] with y h1 h2 h3
    apply realRoot_unique P h3 (ball_subset_closedBall h2)
    have h0 : P.equation (Fin.append u.1 u.2) = 0 := (realRoot_spec P hy₀).2.1
    exact h1.trans h0
  refine ⟨hψc.analyticAt.congr hloc, ?_⟩
  have hder := cdf.hasStrictFDerivAt_implicitFunction (by simp) if₂
  rw [← hloc.fderiv_eq, hder.hasFDerivAt.fderiv, hinr, hinl, ContinuousLinearMap.inverse_equiv]

end Hilbert16.ImplicitRoots

namespace Hilbert16.Blueprint.Packages

open Set Metric Hilbert16.ImplicitRoots

theorem real_regular_implicit_branch_proof {p q : ℕ} (P : RealRegularImplicitProblem p q) :
    Nonempty (RealOrdinaryBranch P) := by
  have han : AnalyticOnNhd ℝ (realRoot P) P.sourceDomain := fun y hy => (realRoot_local P hy).1
  exact ⟨{
    value := realRoot P
    analytic := han
    smooth := han.contDiffOn P.source_open.uniqueDiffOn
    inside := fun y hy => realRoot_inside P hy
    equation := fun y hy => (realRoot_spec P hy).2.1
    unique := fun y hy x hx h0 => realRoot_unique P hy hx h0
    correction := fun y hy => (realRoot_spec P hy).2.2
    jacobian := realJacobian P
    actual_jacobian := fun y hy => (realJacobian_spec P hy).1.symm
    inverse_bound := fun y hy => (realJacobian_spec P hy).2
    first_derivative := fun y hy => (realRoot_local P hy).2 }⟩

#print axioms Hilbert16.Blueprint.Packages.real_regular_implicit_branch_proof

end Hilbert16.Blueprint.Packages
