import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
/-! # Smoothness of integrals over `[0,1]` depending on a parameter -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ParamIntegral

open Filter Set Metric MeasureTheory
open scoped Topology Interval

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- The derivative of a joint function in its first variable. -/
def partialFirst {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (Ψ : E × ℝ → F)
    (p : E × ℝ) : E →L[ℝ] F :=
  (fderiv ℝ Ψ p).comp (ContinuousLinearMap.inl ℝ E ℝ)

theorem hasFDerivAt_slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ : E × ℝ → F}
    {x : E} {t : ℝ} (h : DifferentiableAt ℝ Ψ (x, t)) :
    HasFDerivAt (fun y => Ψ (y, t)) (partialFirst Ψ (x, t)) x := by
  have hp : HasFDerivAt (fun y : E => (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  exact h.hasFDerivAt.comp x hp

theorem uIoc_subset : Ι (0 : ℝ) 1 ⊆ Icc 0 1 := by
  rw [uIoc_of_le zero_le_one]
  exact Ioc_subset_Icc_self

theorem integral_isometry {G G' : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G'] (e : G ≃ₗᵢ[ℝ] G') (φ : ℝ → G) :
    ∫ t in (0 : ℝ)..1, e (φ t) = e (∫ t in (0 : ℝ)..1, φ t) := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact e.toLinearIsometry.integral_comp_comm φ

/-- Differentiation under the integral, for a joint function that is
`C^1` at every point of `s × [0,1]` with `s` open. -/
theorem hasFDerivAt_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} (hs : IsOpen s) {Ψ : E × ℝ → F}
    (hΨ : ∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 Ψ (x, t)) {x₀ : E} (hx₀ : x₀ ∈ s) :
    HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, Ψ (x, t))
      (∫ t in (0 : ℝ)..1, partialFirst Ψ (x₀, t)) x₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs x₀ hx₀
  have hsub : closedBall x₀ (ε / 2) ⊆ s := (closedBall_subset_ball (by linarith)).trans hball
  have contP : ContinuousOn (partialFirst Ψ) (closedBall x₀ (ε / 2) ×ˢ Icc 0 1) := by
    intro p hp
    have h := hΨ p.1 (hsub hp.1) p.2 hp.2
    exact ((ContDiffAt.fderiv_right (m := 0) h (by norm_num)).continuousAt.clm_comp
      continuousAt_const).continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ (ε / 2)).prod isCompact_Icc).exists_bound_of_continuousOn
    contP
  have slice_cont : ∀ x ∈ s, ContinuousOn (fun t => Ψ (x, t)) (Icc 0 1) := fun x hx t ht =>
    ((hΨ x hx t ht).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have slice_contP : ContinuousOn (fun t => partialFirst Ψ (x₀, t)) (Icc 0 1) := fun t ht =>
    (contP.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨mem_closedBall_self (by linarith), ht⟩)) t ht
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x t => Ψ (x, t)) (F' := fun x t => partialFirst Ψ (x, t))
    (s := ball x₀ (ε / 2)) (bound := fun _ => C) (ball_mem_nhds x₀ (half_pos hε)) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [ball_mem_nhds x₀ (half_pos hε)] with x hx
    exact ((slice_cont x (hsub (ball_subset_closedBall hx))).mono uIoc_subset).aestronglyMeasurable
      measurableSet_uIoc
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact slice_cont x₀ hx₀
  · exact (slice_contP.mono uIoc_subset).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun t ht x hx =>
      hC (x, t) ⟨ball_subset_closedBall hx, uIoc_subset ht⟩
  · exact Eventually.of_forall fun t ht x hx =>
      hasFDerivAt_slice ((hΨ x (hsub (ball_subset_closedBall hx)) t (uIoc_subset ht)).differentiableAt
        (by simp))

/-- An integral over `[0,1]` of a joint function of class `C^(n+1)` near
`s × [0,1]` is `C^n` on the open set `s`, and its iterated derivatives
are the integrals of the iterated derivatives in the first variable. -/
theorem integral_smooth (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {s : Set E} (_ : IsOpen s) (Ψ : E × ℝ → F),
    (∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 1 : ℕ) Ψ (x, t)) →
    ContDiffOn ℝ n (fun x => ∫ t in (0 : ℝ)..1, Ψ (x, t)) s ∧
    ∀ x ∈ s, iteratedFDeriv ℝ n (fun x => ∫ t in (0 : ℝ)..1, Ψ (x, t)) x =
      ∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ n (fun y => Ψ (y, t)) x := by
  induction n with
  | zero =>
    intro F _ _ _ s hs Ψ hΨ
    have hΨ1 : ∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 Ψ (x, t) := by simpa using hΨ
    refine ⟨?_, fun x _ => ?_⟩
    · exact contDiffOn_zero.mpr fun x hx =>
        (hasFDerivAt_integral hs hΨ1 hx).continuousAt.continuousWithinAt
    · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact (integral_isometry (continuousMultilinearCurryFin0 ℝ E F).symm _).symm
  | succ n ih =>
    intro F _ _ _ s hs Ψ hΨ
    have hΨ1 : ∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 Ψ (x, t) := fun x hx t ht =>
      (hΨ x hx t ht).of_le (by exact_mod_cast Nat.le_add_left 1 (n + 1))
    have hΨ' : ∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 1 : ℕ) (partialFirst Ψ) (x, t) :=
      fun x hx t ht =>
        (ContDiffAt.fderiv_right (hΨ x hx t ht) (by exact_mod_cast le_rfl)).clm_comp contDiffAt_const
    obtain ⟨smooth', ident'⟩ := ih hs (partialFirst Ψ) hΨ'
    have deriv : ∀ x ∈ s, fderiv ℝ (fun x => ∫ t in (0 : ℝ)..1, Ψ (x, t)) x =
        ∫ t in (0 : ℝ)..1, partialFirst Ψ (x, t) :=
      fun x hx => (hasFDerivAt_integral hs hΨ1 hx).fderiv
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
      refine ⟨fun x hx => (hasFDerivAt_integral hs hΨ1 hx).differentiableAt.differentiableWithinAt,
        fun h => by simp at h, ?_⟩
      exact smooth'.congr deriv
    · rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
      have ev : fderiv ℝ (fun x => ∫ t in (0 : ℝ)..1, Ψ (x, t)) =ᶠ[𝓝 x]
          fun x => ∫ t in (0 : ℝ)..1, partialFirst Ψ (x, t) := by
        filter_upwards [hs.mem_nhds hx] with y hy using deriv y hy
      rw [(ev.iteratedFDeriv ℝ n).self_of_nhds, ident' x hx]
      have slice : ∀ t ∈ Icc (0 : ℝ) 1, iteratedFDeriv ℝ (n + 1) (fun y => Ψ (y, t)) x =
          (continuousMultilinearCurryRightEquiv' ℝ n E F).symm
            (iteratedFDeriv ℝ n (fun y => partialFirst Ψ (y, t)) x) := by
        intro t ht
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
        congr 1
        have ev2 : (fun y => fderiv ℝ (fun y => Ψ (y, t)) y) =ᶠ[𝓝 x]
            fun y => partialFirst Ψ (y, t) := by
          filter_upwards [hs.mem_nhds hx] with y hy
          exact (hasFDerivAt_slice ((hΨ1 y hy t ht).differentiableAt (by simp))).fderiv
        exact (ev2.iteratedFDeriv ℝ n).self_of_nhds
      rw [intervalIntegral.integral_congr (fun t ht => slice t (by rwa [uIcc_of_le zero_le_one] at ht))]
      exact (integral_isometry (G := E [×n]→L[ℝ] E →L[ℝ] F) (G' := E [×n.succ]→L[ℝ] F)
        (continuousMultilinearCurryRightEquiv' ℝ n E F).symm _).symm

/-- The iterated derivatives of such an integral are bounded by the
iterated derivatives of the integrand. -/
theorem norm_iteratedFDeriv_integral_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {s : Set E} (hs : IsOpen s) {Ψ : E × ℝ → F} {n : ℕ}
    (hΨ : ∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 1 : ℕ) Ψ (x, t)) {x : E} (hx : x ∈ s)
    {M : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ n (fun y => Ψ (y, t)) x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun x => ∫ t in (0 : ℝ)..1, Ψ (x, t)) x‖ ≤ M := by
  rw [(integral_smooth n hs Ψ hΨ).2 x hx]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t => iteratedFDeriv ℝ n (fun y => Ψ (y, t)) x) (C := M)
    (fun t ht => hM t (uIoc_subset ht))
  simpa using h

#print axioms hasFDerivAt_integral
#print axioms integral_smooth
#print axioms norm_iteratedFDeriv_integral_le

end Hilbert16.CleanRoom.ParamIntegral
