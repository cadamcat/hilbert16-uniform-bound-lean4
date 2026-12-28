import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Ordinary room cuts by concentric balls

Intersect the two boxes of a room with balls of radii `ρ` and `2ρ`.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

variable {n : ℕ} {b : Space n}

/-- An ordinary room cut down to the balls of radius `ρ` and `2ρ` around the germ. -/
def ordinaryRoomCut (O : OrdinaryRoom n b) (ρ : ℝ) (hρ : 0 < ρ) : OrdinaryRoom n b where
  smaller := O.smaller ∩ Metric.ball (fun j => (b j : ℂ)) ρ
  larger := O.larger ∩ Metric.ball (fun j => (b j : ℂ)) (2 * ρ)
  smaller_open := O.smaller_open.inter Metric.isOpen_ball
  larger_open := O.larger_open.inter Metric.isOpen_ball
  smaller_convex := O.smaller_convex.inter (convex_ball _ _)
  larger_convex := O.larger_convex.inter (convex_ball _ _)
  contains_germ := ⟨O.contains_germ, Metric.mem_ball_self hρ⟩
  compact_closure := O.compact_closure.of_isClosed_subset isClosed_closure
    (closure_mono Set.inter_subset_left)
  larger_compact_closure := O.larger_compact_closure.of_isClosed_subset isClosed_closure
    (closure_mono Set.inter_subset_left)
  closure_inside := by
    intro x hx
    have h1 : x ∈ closure O.smaller := closure_mono Set.inter_subset_left hx
    have h2 : x ∈ Metric.closedBall (fun j => (b j : ℂ)) ρ :=
      (Metric.closure_ball_subset_closedBall) (closure_mono Set.inter_subset_right hx)
    refine ⟨O.closure_inside h1, ?_⟩
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at h2
    linarith
  slack := min O.slack ρ
  slack_positive := lt_min O.slack_positive hρ
  slack_ball := by
    intro x hx y hy
    have h1 : x ∈ closure O.smaller := closure_mono Set.inter_subset_left hx
    have h2 : x ∈ Metric.closedBall (fun j => (b j : ℂ)) ρ :=
      (Metric.closure_ball_subset_closedBall) (closure_mono Set.inter_subset_right hx)
    rw [Metric.mem_ball] at hy
    refine ⟨O.slack_ball x h1 (Metric.mem_ball.mpr (lt_of_lt_of_le hy (min_le_left _ _))), ?_⟩
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at h2
    have := dist_triangle y x (fun j => (b j : ℂ))
    have := min_le_right O.slack ρ
    linarith

end Hilbert16.PacketCalculus
