import Mathlib.Analysis.Complex.Schwarz
import Hilbert16.Blueprint.Controls
/-! # Lipschitz bound for a bounded holomorphic function on a ball -/

noncomputable section

namespace Hilbert16.TerminalModels

open Metric
open Hilbert16.Blueprint (ComplexSpace)

/- Proof sketch. For `u ≠ v` put `e := (‖v - u‖ : ℂ)⁻¹ • (v - u)` (norm one) and
`g t := F (u + t • e)` for `t : ℂ`. Since `u ∈ ball q (r / 2)`, the disc `ball 0 (r / 2)`
maps into `ball q r`, where `F` is differentiable and bounded by `B`; so `g` is
differentiable there and maps it into `closedBall (g 0) (2 * B)`. Schwarz
(`Complex.dist_le_div_mul_dist_of_mapsTo_ball`) at `t = ‖v - u‖ < r / 2` gives
`‖F v - F u‖ ≤ (2 * B) / (r / 2) * ‖v - u‖`. -/
theorem norm_sub_le_of_bounded_holomorphic {m : ℕ} {F : ComplexSpace m → ℂ}
    {q : ComplexSpace m} {r B : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (ball q r)) (hB : ∀ u ∈ ball q r, ‖F u‖ ≤ B)
    {u v : ComplexSpace m} (hu : u ∈ ball q (r / 2)) (huv : ‖v - u‖ < r / 2) :
    ‖F v - F u‖ ≤ 4 * B / r * ‖v - u‖ := by
  have hr2 : 0 < r / 2 := by linarith
  have h_ball_sub : ball u (r / 2) ⊆ ball q r := by
    intro x hx
    rw [mem_ball] at hx ⊢
    have hxq : dist x q ≤ dist x u + dist u q := dist_triangle x u q
    have huq : dist u q < r / 2 := mem_ball.mp hu
    linarith
  have hd : DifferentiableOn ℂ F (ball u (r / 2)) := hF.mono h_ball_sub
  have hu_in : u ∈ ball q r := ball_subset_ball (by linarith) hu
  have h_maps : Set.MapsTo F (ball u (r / 2)) (closedBall (F u) (2 * B)) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm]
    have hxq : x ∈ ball q r := h_ball_sub hx
    have h1 : ‖F x‖ ≤ B := hB x hxq
    have h2 : ‖F u‖ ≤ B := hB u hu_in
    have h3 : ‖F x - F u‖ ≤ ‖F x‖ + ‖F u‖ := norm_sub_le (F x) (F u)
    linarith
  have hv : v ∈ ball u (r / 2) := by
    rw [mem_ball, dist_eq_norm]
    exact huv
  have h_schwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd h_maps hv
  rw [dist_eq_norm, dist_eq_norm] at h_schwarz
  have heq : 2 * B / (r / 2) = 4 * B / r := by
    have : (r : ℝ) / 2 ≠ 0 := by linarith
    have : (r : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [heq] at h_schwarz
  exact h_schwarz

end Hilbert16.TerminalModels
