import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.ScalarSubdivision.RealHolomorphicJets
/-! # Uniform state jet estimates on smaller holomorphic disks -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set

theorem closedBall_subset_centered_ball {R ρ : ℝ} {z : ℂ}
    (hroom : ‖z‖ + ρ < R) : Metric.closedBall z ρ ⊆ Metric.ball 0 R := by
  intro w hw
  have hw' : ‖w - z‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
  have hnorm : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
    simpa only [sub_add_cancel] using norm_add_le (w - z) z
  simpa only [Metric.mem_ball, dist_zero_right] using
    hnorm.trans_lt (by linarith)

/-- Cauchy's estimate at any center whose fixed surrounding circle remains
inside the original state disk. Source: 09-subdivision.tex:360–363,516–530. -/
theorem cauchy_state_jet_bound {F : ℂ → ℂ} {R ρ M : ℝ} {z : ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 R))
    (hbound : ∀ w ∈ Metric.ball (0 : ℂ) R, ‖F w‖ ≤ M)
    (hρ : 0 < ρ) (hroom : ‖z‖ + ρ < R) (n : ℕ) :
    ‖iteratedDeriv n F z‖ ≤ n.factorial * M / ρ ^ n := by
  have hsub := closedBall_subset_centered_ball hroom
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ
    (hF.differentiableOn.diffContOnCl_ball hsub)
  intro w hw
  exact hbound w (hsub (Metric.sphere_subset_closedBall hw))

/-- All fixed jets are uniformly bounded on the larger inner disk; its
radius leaves a fixed Cauchy circle inside the original disk.
Source: 09-subdivision.tex:360–363. -/
theorem cauchy_inner_jet_bound {F : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 (2 * R)))
    (hbound : ∀ w ∈ Metric.ball (0 : ℂ) (2 * R), ‖F w‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ 3 * R / 2) (n : ℕ) :
    ‖iteratedDeriv n F z‖ ≤ n.factorial * M / (R / 4) ^ n :=
  cauchy_state_jet_bound hF hbound (by positivity) (by linarith) n

/-- The next Cauchy bound controls variation of each state jet on the
whole fixed inner disk. Source: 09-subdivision.tex:367–379,414–419. -/
theorem cauchy_inner_jet_variation {F : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 (2 * R)))
    (hbound : ∀ w ∈ Metric.ball (0 : ℂ) (2 * R), ‖F w‖ ≤ M)
    {z w : ℂ} (hz : ‖z‖ ≤ 3 * R / 2) (hw : ‖w‖ ≤ 3 * R / 2) (n : ℕ) :
    ‖iteratedDeriv n F w - iteratedDeriv n F z‖ ≤
      ((n + 1).factorial * M / (R / 4) ^ (n + 1)) * ‖w - z‖ := by
  apply (convex_closedBall (0 : ℂ) (3 * R / 2)).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℂ)
  · intro v hv
    have hv' : ‖v‖ ≤ 3 * R / 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hv
    apply (holomorphic_jet_analytic hF n v ?_).differentiableAt
    simpa only [Metric.mem_ball, dist_zero_right] using (show ‖v‖ < 2 * R by linarith)
  · intro v hv
    rw [← iteratedDeriv_succ]
    apply cauchy_inner_jet_bound hR hF hbound
    simpa only [Metric.mem_closedBall, dist_zero_right] using hv
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hw

#print axioms cauchy_state_jet_bound
#print axioms cauchy_inner_jet_bound
#print axioms cauchy_inner_jet_variation

end Hilbert16.ScalarSubdivision
