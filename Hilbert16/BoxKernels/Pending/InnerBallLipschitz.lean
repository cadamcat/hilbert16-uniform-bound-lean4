import Hilbert16.TerminalAnnuli.ComplexLipschitz
/-!
# Lipschitz bounds on an inner ball

A bounded holomorphic function on a ball is Lipschitz on every smaller
concentric ball, with constant four times the bound over the gap between
the radii.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Set Metric

/-
Proof sketch. Put `δ = R₂ - R₁ > 0`; the bound `M` is nonnegative.
If `‖x - y‖ ≤ δ / 2`, then `ball x δ ⊆ ball c R₂` (triangle inequality) and
`x, y ∈ closedBall x (δ / 2)`; apply
`Hilbert16.TerminalAnnuli.lipschitz_of_bounded_ball` with center `x` and
radius `δ` (restricting `hf` and `hM` to `ball x δ`).
Otherwise `‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ ≤ 2 M ≤ (4 M / δ) * ‖x - y‖`.
-/
theorem lipschitz_on_inner_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {c : E} {R₁ R₂ M : ℝ} (h12 : R₁ < R₂)
    (hf : DifferentiableOn ℂ f (ball c R₂)) (hM : ∀ x ∈ ball c R₂, ‖f x‖ ≤ M)
    {x y : E} (hx : x ∈ ball c R₁) (hy : y ∈ ball c R₁) :
    ‖f x - f y‖ ≤ (4 * M / (R₂ - R₁)) * ‖x - y‖ := by
  have hδ : 0 < R₂ - R₁ := sub_pos.mpr h12
  have hR1_pos : 0 < R₁ := lt_of_le_of_lt dist_nonneg (mem_ball.mp hx)
  have hR2_pos : 0 < R₂ := lt_trans hR1_pos h12
  have hc_ball : c ∈ ball c R₂ := by
    rw [mem_ball, dist_self]
    exact hR2_pos
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM c hc_ball)
  have hsub : ball x (R₂ - R₁) ⊆ ball c R₂ := by
    intro z hz
    rw [mem_ball] at hz ⊢
    calc dist z c ≤ dist z x + dist x c := dist_triangle _ _ _
      _ < (R₂ - R₁) + R₁ := add_lt_add hz (mem_ball.mp hx)
      _ = R₂ := sub_add_cancel R₂ R₁
  have hf_ball : DifferentiableOn ℂ f (ball x (R₂ - R₁)) := hf.mono hsub
  have hM_ball : ∀ z ∈ ball x (R₂ - R₁), ‖f z‖ ≤ M := fun z hz => hM z (hsub hz)
  by_cases hle : ‖x - y‖ ≤ (R₂ - R₁) / 2
  · have hx_cl : x ∈ closedBall x ((R₂ - R₁) / 2) := by
      rw [mem_closedBall, dist_self]
      linarith
    have hy_cl : y ∈ closedBall x ((R₂ - R₁) / 2) := by
      rw [mem_closedBall, dist_comm, dist_eq_norm]
      exact hle
    exact TerminalAnnuli.lipschitz_of_bounded_ball hδ hf_ball hM_ball hx_cl hy_cl
  · have hle : (R₂ - R₁) / 2 < ‖x - y‖ := not_le.mp hle
    have h1 : ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
    have hx2 : x ∈ ball c R₂ := by
      rw [mem_ball] at hx ⊢
      exact lt_trans hx h12
    have hy2 : y ∈ ball c R₂ := by
      rw [mem_ball] at hy ⊢
      exact lt_trans hy h12
    have h2 : ‖f x‖ + ‖f y‖ ≤ 2 * M := by
      linarith [hM x hx2, hM y hy2]
    have hd_ne : R₂ - R₁ ≠ 0 := hδ.ne'
    have h3 : 2 * M = (4 * M / (R₂ - R₁)) * ((R₂ - R₁) / 2) := by
      field_simp
      ring
    have h4 : (4 * M / (R₂ - R₁)) * ((R₂ - R₁) / 2) ≤ (4 * M / (R₂ - R₁)) * ‖x - y‖ := by
      have hpos : 0 ≤ 4 * M / (R₂ - R₁) := by positivity
      exact mul_le_mul_of_nonneg_left hle.le hpos
    linarith

end Hilbert16.BoxKernels
