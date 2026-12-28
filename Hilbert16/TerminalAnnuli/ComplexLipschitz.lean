import Mathlib.Analysis.Complex.Schwarz
/-!
# Lipschitz bounds for bounded holomorphic functions on balls

A complex-differentiable function bounded by `M` on a ball of radius `R` is
`4M/R`-Lipschitz on the concentric ball of radius `R/2`: apply the Schwarz
lemma on the complex line through the two points.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric

theorem lipschitz_of_bounded_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {c : E} {R M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hM : ∀ x ∈ ball c R, ‖f x‖ ≤ M)
    {x y : E} (hx : x ∈ closedBall c (R / 2)) (hy : y ∈ closedBall c (R / 2)) :
    ‖f x - f y‖ ≤ (4 * M / R) * ‖x - y‖ := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM c (mem_ball_self hR))
  by_cases hxy : x = y
  · subst hxy; simp
  have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hx' : ‖x - c‖ ≤ R / 2 := by rw [← dist_eq_norm]; exact hx
  have hy' : ‖y - c‖ ≤ R / 2 := by rw [← dist_eq_norm]; exact hy
  set ρ : ℝ := (R / 2) / ‖x - y‖ with hρ
  have hρpos : 0 < ρ := div_pos (by linarith) hd
  set ψ : ℂ → ℂ := fun lam => f (y + lam • (x - y)) with hψ
  have hline : ∀ lam ∈ ball (0 : ℂ) ρ, y + lam • (x - y) ∈ ball c R := by
    intro lam hlam
    rw [mem_ball, dist_zero_right] at hlam
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖lam • (x - y)‖ < R / 2 := by
      rw [norm_smul]
      have := mul_lt_mul_of_pos_right hlam hd
      rwa [hρ, div_mul_cancel₀ _ hd.ne'] at this
    calc ‖y + lam • (x - y) - c‖ = ‖(y - c) + lam • (x - y)‖ := by congr 1; abel
      _ ≤ ‖y - c‖ + ‖lam • (x - y)‖ := norm_add_le _ _
      _ < R := by linarith
  by_cases hρ1 : 1 < ρ
  · have hdiff : DifferentiableOn ℂ ψ (ball (0 : ℂ) ρ) := by
      intro lam hlam
      have hd1 : DifferentiableAt ℂ (fun lam : ℂ => y + lam • (x - y)) lam :=
        (differentiableAt_const _).add (differentiableAt_id.smul_const _)
      exact ((hf.differentiableAt (isOpen_ball.mem_nhds (hline lam hlam))).comp lam
        hd1).differentiableWithinAt
    have hmaps : MapsTo ψ (ball (0 : ℂ) ρ) (closedBall (ψ 0) (2 * M)) := by
      intro lam hlam
      rw [mem_closedBall, dist_eq_norm]
      have h0 : y + (0 : ℂ) • (x - y) ∈ ball c R := hline 0 (mem_ball_self hρpos)
      calc ‖ψ lam - ψ 0‖ ≤ ‖ψ lam‖ + ‖ψ 0‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hM _ (hline lam hlam)) (hM _ h0)
        _ = 2 * M := by ring
    have h1mem : (1 : ℂ) ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball, dist_zero_right, norm_one]; exact hρ1
    have hS := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps h1mem
    rw [dist_zero_right, norm_one, mul_one] at hS
    have e1 : ψ 1 = f x := by simp [hψ]
    have e0 : ψ 0 = f y := by simp [hψ]
    rw [e1, e0, dist_eq_norm] at hS
    calc ‖f x - f y‖ ≤ 2 * M / ρ := hS
      _ = (4 * M / R) * ‖x - y‖ := by rw [hρ]; field_simp; ring
  · rw [not_lt] at hρ1
    have hbig : R / 2 ≤ ‖x - y‖ := by
      rw [hρ, div_le_one hd] at hρ1; exact hρ1
    have hxb : x ∈ ball c R := by
      rw [mem_ball, dist_eq_norm]; linarith
    have hyb : y ∈ ball c R := by
      rw [mem_ball, dist_eq_norm]; linarith
    calc ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hM x hxb) (hM y hyb)
      _ = (4 * M / R) * (R / 2) := by field_simp; ring
      _ ≤ (4 * M / R) * ‖x - y‖ := mul_le_mul_of_nonneg_left hbig (by positivity)

#print axioms lipschitz_of_bounded_ball

end Hilbert16.TerminalAnnuli
