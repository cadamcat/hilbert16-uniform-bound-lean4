import Mathlib.Analysis.Complex.Liouville
import Hilbert16.TerminalModels.RescaledRootFields
import Hilbert16.TerminalModels.RootShellLower
/-! # Derivative bounds for bounded holomorphic factors

Cauchy estimates give uniform bounds on the first and second complex
derivatives inside a fixed smaller ball, hence a Lipschitz bound on the
derivative. On real slices of real-valued factors the real derivative has
the same norm as the complex one.
Source: 09-subdivision.tex:365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint

/-- Cauchy bound on the first derivative inside half the ball. -/
theorem cauchy_first_deriv_bound {f : ℂ → ℂ} {z₀ : ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball z₀ r)) (hB : ∀ z ∈ ball z₀ r, ‖f z‖ ≤ B) :
    ∀ z ∈ closedBall z₀ (r / 2), ‖deriv f z‖ ≤ 4 * B / r := by
  intro z hz
  have hr4 : 0 < r / 4 := by linarith
  have hsub : closure (ball z (r / 4)) ⊆ ball z₀ r := by
    rw [closure_ball _ hr4.ne']
    intro w hw
    rw [mem_closedBall] at hw hz
    rw [mem_ball]
    calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle _ _ _
      _ ≤ r / 4 + r / 2 := add_le_add hw hz
      _ < r := by linarith
  have hdiff : DifferentiableOn ℂ f (ball z₀ r) := fun w hw =>
    (hf w hw).differentiableAt.differentiableWithinAt
  have hd : DiffContOnCl ℂ f (ball z (r / 4)) := (hdiff.mono hsub).diffContOnCl
  have hC : ∀ w ∈ sphere z (r / 4), ‖f w‖ ≤ B := by
    intro w hw
    apply hB
    have : w ∈ closure (ball z (r / 4)) := by
      rw [closure_ball _ hr4.ne']
      exact sphere_subset_closedBall hw
    exact hsub this
  have h_bound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr4 hd hC
  have hdiv : B / (r / 4) = 4 * B / r := by ring
  rwa [hdiv] at h_bound

/-- Cauchy bound on the second derivative inside a quarter of the ball. -/
theorem cauchy_second_deriv_bound {f : ℂ → ℂ} {z₀ : ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball z₀ r)) (hB : ∀ z ∈ ball z₀ r, ‖f z‖ ≤ B) :
    ∀ z ∈ closedBall z₀ (r / 4), ‖deriv (deriv f) z‖ ≤ 32 * B / r ^ 2 := by
  have hr2 : 0 < r / 2 := by linarith
  have hf' : AnalyticOnNhd ℂ (deriv f) (ball z₀ (r / 2)) := by
    intro w hw
    have hw' : w ∈ ball z₀ r := by
      rw [mem_ball] at hw ⊢; linarith
    exact (hf w hw').deriv
  have hB' : ∀ z ∈ ball z₀ (r / 2), ‖deriv f z‖ ≤ 4 * B / r := by
    intro z hz
    apply cauchy_first_deriv_bound hr hf hB
    exact ball_subset_closedBall hz
  have h := cauchy_first_deriv_bound hr2 hf' hB'
  intro z hz
  have hz' : z ∈ closedBall z₀ (r / 2 / 2) := by
    rw [mem_closedBall] at hz ⊢
    linarith
  have h_bound := h z hz'
  have heq : 4 * (4 * B / r) / (r / 2) = 32 * B / r ^ 2 := by
    have : r ≠ 0 := hr.ne'
    field_simp
    ring
  rwa [heq] at h_bound

/-- Lipschitz bound on the derivative inside a quarter of the ball. -/
theorem deriv_lipschitz_of_bounded {f : ℂ → ℂ} {z₀ : ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball z₀ r)) (hB : ∀ z ∈ ball z₀ r, ‖f z‖ ≤ B) :
    ∀ z ∈ closedBall z₀ (r / 4), ∀ w ∈ closedBall z₀ (r / 4),
      ‖deriv f z - deriv f w‖ ≤ (32 * B / r ^ 2) * ‖z - w‖ := by
  intro z hz w hw
  have hdiff : ∀ u ∈ closedBall z₀ (r / 4), DifferentiableAt ℂ (deriv f) u := by
    intro u hu
    have hu' : u ∈ ball z₀ r := by
      rw [mem_closedBall] at hu
      rw [mem_ball]
      linarith
    exact (hf u hu').deriv.differentiableAt
  have hbound : ∀ u ∈ closedBall z₀ (r / 4),
      ‖deriv (deriv f) u‖ ≤ 32 * B / r ^ 2 :=
    cauchy_second_deriv_bound hr hf hB
  exact (convex_closedBall z₀ (r / 4)).norm_image_sub_le_of_norm_deriv_le
    hdiff hbound hw hz

/-- A derivative margin at the center spreads to a nearby ball, with
explicit Lipschitz loss. -/
theorem complex_deriv_margin_near_center {φ : ℂ → ℂ} {zc : ℂ} {R B m : ℝ}
    (hR : 0 < R)
    (hφ : AnalyticOnNhd ℂ φ (ball zc R)) (hB : ∀ z ∈ ball zc R, ‖φ z‖ ≤ B)
    (hm : 0 < m) (hcenter : m ≤ ‖deriv φ zc‖)
    {ρc : ℂ} {s δ : ℝ} (hs : 0 ≤ s)
    (hprox : ‖ρc - zc‖ ≤ δ) (hRAD : s + δ ≤ R / 4)
    (hlip : (32 * B / R ^ 2) * (s + δ) ≤ m / 2) :
    ∀ w ∈ ball ρc s, m / 2 ≤ ‖deriv φ w‖ := by
  have hR4 : (0 : ℝ) < R / 4 := by linarith
  have hzc : zc ∈ closedBall zc (R / 4) := mem_closedBall_self hR4.le
  intro w hw
  have hw' : w ∈ closedBall zc (R / 4) := by
    rw [mem_closedBall]
    have h1 : dist w zc ≤ dist w ρc + dist ρc zc := dist_triangle _ _ _
    have h2 : dist w ρc < s := mem_ball.mp hw
    have h3 : dist ρc zc ≤ δ := by
      rw [dist_eq_norm]
      exact hprox
    linarith
  have hlip' := deriv_lipschitz_of_bounded hR hφ hB w hw' zc hzc
  have hBnn : (0 : ℝ) ≤ B :=
    le_trans (norm_nonneg _) (hB _ (mem_ball_self hR))
  have hclose : ‖w - zc‖ ≤ s + δ := by
    have e : w - zc = (w - ρc) + (ρc - zc) := by ring
    have hmem : dist w ρc < s := mem_ball.mp hw
    have h2 : ‖w - ρc‖ < s := by
      rwa [dist_eq_norm] at hmem
    calc ‖w - zc‖ = ‖(w - ρc) + (ρc - zc)‖ := by rw [e]
      _ ≤ ‖w - ρc‖ + ‖ρc - zc‖ := norm_add_le _ _
      _ ≤ ‖w - ρc‖ + δ := by linarith [hprox]
      _ ≤ s + δ := by linarith
  have hle : ‖deriv φ w - deriv φ zc‖ ≤ m / 2 := by
    calc ‖deriv φ w - deriv φ zc‖ ≤ (32 * B / R ^ 2) * ‖w - zc‖ := hlip'
      _ ≤ (32 * B / R ^ 2) * (s + δ) :=
        mul_le_mul_of_nonneg_left hclose
          (div_nonneg (mul_nonneg (by norm_num) hBnn)
            (pow_nonneg hR.le 2))
      _ ≤ m / 2 := hlip
  have htri : ‖deriv φ zc‖ ≤ ‖deriv φ w‖ + ‖deriv φ w - deriv φ zc‖ := by
    have h2 := norm_add_le (deriv φ w) (deriv φ zc - deriv φ w)
    have e : deriv φ w + (deriv φ zc - deriv φ w) = deriv φ zc := by ring
    rw [e, norm_sub_rev] at h2
    exact h2
  linarith [hcenter]

end Hilbert16.TerminalModels
