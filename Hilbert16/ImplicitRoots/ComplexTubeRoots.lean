import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.Center
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTrialResidualBound
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.ImplicitRoots.Contraction
/-!
# Regular roots in a convex comparison tube

On each narrow Taylor ball the near-identity contraction gives a root. The
derivative estimate on the whole convex fiber identifies any two roots in the
tube. Local real and holomorphic implicit functions therefore coincide with
the constructed roots, which are smooth, and holomorphic over the first band.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Set Filter Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint

variable {p q N : ℕ} {P : ComplexTubeEquation p q}

theorem tube_fiber_hasFDerivAt (P : ComplexTubeEquation p q) {y : ComplexSpace p}
    {x : ComplexSpace q} (h : (y, x) ∈ P.tube) :
    HasFDerivAt (fun v => P.equation (y, v))
      ((fderiv ℝ P.equation (y, x)).comp (ContinuousLinearMap.inr ℝ _ _)) x := by
  have hd : DifferentiableAt ℝ P.equation (y, x) :=
    (P.smooth.contDiffAt (P.tube_open.mem_nhds h)).differentiableAt (by simp)
  exact HasFDerivAt.comp (g := P.equation) (f := fun v : ComplexSpace q => (y, v)) x
    hd.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) y x)

theorem tube_source_hasFDerivAt (P : ComplexTubeEquation p q) {y : ComplexSpace p}
    {x : ComplexSpace q} (h : (y, x) ∈ P.tube) :
    HasFDerivAt (fun z => P.equation (z, x))
      ((fderiv ℝ P.equation (y, x)).comp (ContinuousLinearMap.inl ℝ _ _)) y := by
  have hd : DifferentiableAt ℝ P.equation (y, x) :=
    (P.smooth.contDiffAt (P.tube_open.mem_nhds h)).differentiableAt (by simp)
  exact HasFDerivAt.comp (g := P.equation) (f := fun z : ComplexSpace p => (z, x)) y
    hd.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) y x)

theorem tube_comparison (P : ComplexTubeEquation p q) {y : ComplexSpace p}
    (hy : y ∈ P.sourceDomain) {x z : ComplexSpace q} (hx : (y, x) ∈ P.tube)
    (hz : (y, z) ∈ P.tube) :
    ‖x - z‖ ≤ 2 * ‖P.linearization.symm (P.equation (y, x) - P.equation (y, z))‖ :=
  near_identity_comparison (fun v => P.equation (y, v)) P.linearization (P.fiber_convex y hy)
    (fun w hw => (tube_fiber_hasFDerivAt P hw).differentiableAt)
    (fun w hw => P.derivative_close y hy w hw) hx hz

theorem tube_unique (P : ComplexTubeEquation p q) {y : ComplexSpace p}
    (hy : y ∈ P.sourceDomain) {x z : ComplexSpace q} (hx : (y, x) ∈ P.tube)
    (hz : (y, z) ∈ P.tube) (h0x : P.equation (y, x) = 0) (h0z : P.equation (y, z) = 0) :
    x = z := by
  have := tube_comparison P hy hx hz
  rw [h0x, h0z, sub_zero, map_zero, norm_zero, mul_zero] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

variable (T : ComplexTubeTrial P N) (H : ComplexTrialResidualBound T)
include H

theorem tube_root_exists {y : ComplexSpace p} (hy : y ∈ P.sourceDomain) :
    ∃ x ∈ closedBall (T.center y) (T.constant * |T.height y| ^ N),
      P.equation (y, x) = 0 := by
  have hroom : ∀ x ∈ closedBall (T.center y) (T.constant * |T.height y| ^ N), (y, x) ∈ P.tube :=
    fun x hx => T.trial_room y hy x (by rw [mem_closedBall, dist_eq_norm] at hx; exact hx)
  have hres : ‖P.linearization.symm (P.equation (y, T.center y))‖ ≤
      T.constant * |T.height y| ^ N / 2 := by
    have h1 := P.linearization.symm.toContinuousLinearMap.le_opNorm (P.equation (y, T.center y))
    have h2 := H.bound y hy
    have h3 := H.radius_fits
    have hpow : 0 ≤ |T.height y| ^ N := by positivity
    have h4 : ‖P.linearization.symm.toContinuousLinearMap‖ * ‖P.equation (y, T.center y)‖ ≤
        ‖P.linearization.symm.toContinuousLinearMap‖ * (H.constant * |T.height y| ^ N) :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    have h5 : 2 * ‖P.linearization.symm.toContinuousLinearMap‖ * H.constant * |T.height y| ^ N ≤
        T.constant * |T.height y| ^ N := mul_le_mul_of_nonneg_right h3 hpow
    simp only [ContinuousLinearEquiv.coe_coe] at h1
    nlinarith
  obtain ⟨x, hx, h0, -⟩ := near_identity_root (fun v => P.equation (y, v)) P.linearization
    (T.center y) (fun x hx => (tube_fiber_hasFDerivAt P (hroom x hx)).differentiableAt)
    (fun x hx => P.derivative_close y hy x (hroom x hx)) hres
  exact ⟨x, hx, h0⟩

open Classical in
/-- The contraction root, extended by the Taylor center off the source domain. -/
def tubeRoot (y : ComplexSpace p) : ComplexSpace q :=
  if hy : y ∈ P.sourceDomain then (tube_root_exists T H hy).choose else T.center y

theorem tubeRoot_spec {y : ComplexSpace p} (hy : y ∈ P.sourceDomain) :
    tubeRoot T H y ∈ closedBall (T.center y) (T.constant * |T.height y| ^ N) ∧
      P.equation (y, tubeRoot T H y) = 0 := by
  rw [tubeRoot, dif_pos hy]
  exact (tube_root_exists T H hy).choose_spec

theorem tubeRoot_room {y : ComplexSpace p} (hy : y ∈ P.sourceDomain) :
    (y, tubeRoot T H y) ∈ P.tube :=
  T.trial_room y hy _ (by
    have := (tubeRoot_spec T H hy).1
    rw [mem_closedBall, dist_eq_norm] at this; exact this)

theorem tube_jacobian_exists {y : ComplexSpace p} (hy : y ∈ P.sourceDomain) :
    ∃ e : ComplexSpace q ≃L[ℝ] ComplexSpace q, e.toContinuousLinearMap =
        fderiv ℝ (fun x => P.equation (y, x)) (tubeRoot T H y) ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ 2 * ‖P.linearization.symm.toContinuousLinearMap‖ :=
  near_identity_equiv P.linearization _ (P.derivative_close y hy _ (tubeRoot_room T H hy))

open Classical in
/-- The actual Jacobian, extended by the linearization off the source domain. -/
def tubeJacobian (y : ComplexSpace p) : ComplexSpace q ≃L[ℝ] ComplexSpace q :=
  if hy : y ∈ P.sourceDomain then (tube_jacobian_exists T H hy).choose else P.linearization

theorem tubeJacobian_spec {y : ComplexSpace p} (hy : y ∈ P.sourceDomain) :
    (tubeJacobian T H y).toContinuousLinearMap =
        fderiv ℝ (fun x => P.equation (y, x)) (tubeRoot T H y) ∧
      ‖(tubeJacobian T H y).symm.toContinuousLinearMap‖ ≤
        2 * ‖P.linearization.symm.toContinuousLinearMap‖ := by
  rw [tubeJacobian, dif_pos hy]
  exact (tube_jacobian_exists T H hy).choose_spec

theorem tubeRoot_eventually {ψ : ComplexSpace p → ComplexSpace q} {y₀ : ComplexSpace p}
    (hy₀ : y₀ ∈ P.sourceDomain) (hψc : ContinuousAt ψ y₀) (hψ0 : ψ y₀ = tubeRoot T H y₀)
    (hψeq : ∀ᶠ y in 𝓝 y₀, P.equation (y, ψ y) = P.equation (y₀, tubeRoot T H y₀)) :
    ψ =ᶠ[𝓝 y₀] tubeRoot T H := by
  have hroom : ∀ᶠ y in 𝓝 y₀, (y, ψ y) ∈ P.tube := by
    have hc : ContinuousAt (fun y => (y, ψ y)) y₀ := continuousAt_id.prodMk hψc
    apply hc.preimage_mem_nhds
    apply P.tube_open.mem_nhds
    simp only [hψ0]
    exact tubeRoot_room T H hy₀
  filter_upwards [hψeq, hroom, P.source_open.mem_nhds hy₀] with y h1 h2 h3
  rw [(tubeRoot_spec T H hy₀).2] at h1
  exact tube_unique P h3 h2 (tubeRoot_room T H h3) h1 (tubeRoot_spec T H h3).2

/-- Real smoothness and the implicit derivative formula at each source point. -/
theorem tubeRoot_local {y₀ : ComplexSpace p} (hy₀ : y₀ ∈ P.sourceDomain) :
    ContDiffAt ℝ (⊤ : ℕ∞) (tubeRoot T H) y₀ ∧
      fderiv ℝ (tubeRoot T H) y₀ = -(tubeJacobian T H y₀).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fun z => P.equation (z, tubeRoot T H y₀)) y₀) := by
  set u : ComplexSpace p × ComplexSpace q := (y₀, tubeRoot T H y₀) with hu
  have hmem : u ∈ P.tube := tubeRoot_room T H hy₀
  have cdf : ContDiffAt ℝ (⊤ : ℕ∞) P.equation u := P.smooth.contDiffAt (P.tube_open.mem_nhds hmem)
  have hJ := tubeJacobian_spec T H hy₀
  have hinr : (fderiv ℝ P.equation u).comp (ContinuousLinearMap.inr ℝ _ _) =
      (tubeJacobian T H y₀).toContinuousLinearMap := by
    rw [hJ.1, (tube_fiber_hasFDerivAt P hmem).fderiv]
  have hinl : (fderiv ℝ P.equation u).comp (ContinuousLinearMap.inl ℝ _ _) =
      fderiv ℝ (fun z => P.equation (z, tubeRoot T H y₀)) y₀ := by
    rw [(tube_source_hasFDerivAt P hmem).fderiv]
  have if₂ : ((fderiv ℝ P.equation u).comp (ContinuousLinearMap.inr ℝ _ _)).IsInvertible :=
    ⟨tubeJacobian T H y₀, hinr.symm⟩
  have hψ0 := cdf.implicitFunction_apply_self (by simp) if₂
  have hψc := cdf.contDiffAt_implicitFunction (by simp) if₂
  have hloc := tubeRoot_eventually T H hy₀ hψc.continuousAt hψ0
    (cdf.eventually_apply_implicitFunction (by simp) if₂)
  refine ⟨hψc.congr_of_eventuallyEq hloc.symm, ?_⟩
  have hder := cdf.hasStrictFDerivAt_implicitFunction (by simp) if₂
  rw [← hloc.fderiv_eq, hder.hasFDerivAt.fderiv, hinr, hinl, ContinuousLinearMap.inverse_equiv]

/-- Holomorphy over the first band. -/
theorem tubeRoot_holomorphic {y₀ : ComplexSpace p} (hy₀ : y₀ ∈ P.firstDomain) :
    AnalyticAt ℂ (tubeRoot T H) y₀ := by
  have hy₀' : y₀ ∈ P.sourceDomain := P.first_source hy₀
  set u : ComplexSpace p × ComplexSpace q := (y₀, tubeRoot T H y₀) with hu
  have hmem : u ∈ P.tube := tubeRoot_room T H hy₀'
  have hA : AnalyticAt ℂ P.equation u := P.holomorphic u ⟨hmem, hy₀⟩
  have cdf : ContDiffAt ℂ ω P.equation u := hA.contDiffAt
  have hJ := tubeJacobian_spec T H hy₀'
  set Lc := (fderiv ℂ P.equation u).comp (ContinuousLinearMap.inr ℂ (ComplexSpace p)
    (ComplexSpace q))
  have hrs : ∀ x, Lc x = tubeJacobian T H y₀ x := by
    intro x
    have h1 : fderiv ℝ P.equation u = (fderiv ℂ P.equation u).restrictScalars ℝ :=
      hA.differentiableAt.fderiv_restrictScalars ℝ
    have h2 := congrArg (fun T : ComplexSpace q →L[ℝ] ComplexSpace q => T x)
      ((tube_fiber_hasFDerivAt P hmem).fderiv.symm.trans hJ.1.symm)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearEquiv.coe_coe] at h2
    simp only [Lc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [← h2]
    show _ = fderiv ℝ P.equation u (0, x)
    rw [h1]
    rfl
  have hbij : Function.Bijective Lc := by
    have : (Lc : ComplexSpace q → ComplexSpace q) = tubeJacobian T H y₀ := funext hrs
    rw [this]
    exact (tubeJacobian T H y₀).bijective
  have if₂ : Lc.IsInvertible :=
    ⟨(LinearEquiv.ofBijective (Lc : ComplexSpace q →ₗ[ℂ] ComplexSpace q) hbij)
      |>.toContinuousLinearEquiv, by ext x; rfl⟩
  have hψ0 := cdf.implicitFunction_apply_self (by simp) if₂
  have hψc := cdf.contDiffAt_implicitFunction (by simp) if₂
  have hloc := tubeRoot_eventually T H hy₀' hψc.continuousAt hψ0
    (cdf.eventually_apply_implicitFunction (by simp) if₂)
  exact hψc.analyticAt.congr hloc

end Hilbert16.ImplicitRoots

namespace Hilbert16.Blueprint.Packages

open Set Metric Hilbert16.ImplicitRoots

theorem complex_comparison_tube_roots_proof {p q N : ℕ} (P : ComplexTubeEquation p q)
    (T : ComplexTubeTrial P N) (H : ComplexTrialResidualBound T) :
    Nonempty (ComplexTubeRoot T) := by
  exact ⟨{
    value := tubeRoot T H
    smooth := fun y hy => (tubeRoot_local T H hy).1.contDiffWithinAt
    holomorphic := fun y hy => tubeRoot_holomorphic T H hy
    inside := fun y hy => by
      have := (tubeRoot_spec T H hy).1
      rwa [mem_closedBall, dist_eq_norm] at this
    room := fun y hy => tubeRoot_room T H hy
    equation := fun y hy => (tubeRoot_spec T H hy).2
    unique := fun y hy x hx h0 => tube_unique P hy hx (tubeRoot_room T H hy) h0
      (tubeRoot_spec T H hy).2
    residual_comparison := fun y hy x z hx hz => tube_comparison P hy hx hz
    jacobian := tubeJacobian T H
    actual_jacobian := fun y hy => (tubeJacobian_spec T H hy).1.symm
    inverse_bound := fun y hy => (tubeJacobian_spec T H hy).2
    first_derivative := fun y hy => (tubeRoot_local T H hy).2 }⟩

#print axioms Hilbert16.Blueprint.Packages.complex_comparison_tube_roots_proof

end Hilbert16.Blueprint.Packages
