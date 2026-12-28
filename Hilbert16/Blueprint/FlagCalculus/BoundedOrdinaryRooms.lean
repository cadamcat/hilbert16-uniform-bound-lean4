import Mathlib.Analysis.Normed.Module.FiniteDimension
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Bounded ordinary rooms inside the original source request -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Metric

/-- Every actual ordinary room has a bounded smaller room, with compact
inner closure and a positive fixed slack. The larger new room lies inside
the ORIGINAL smaller room, so this refinement preserves every source range.
Source: 04-calculus.tex:46–77,95–127. -/
theorem OrdinaryRoom.bounded_refinement_within {n : ℕ} {b : Space n} (R : OrdinaryRoom n b)
    (U : Set (ComplexSpace n)) (hU : IsOpen U) (hb : (fun j => (b j : ℂ)) ∈ U) :
    ∃ Q : OrdinaryRoom n b, Q.larger ⊆ R.smaller ∧ Q.larger ⊆ U ∧
      ∃ K : ℝ, 0 < K ∧ ∀ z ∈ Q.larger, ‖z‖ ≤ K := by
  let p : ComplexSpace n := fun j => (b j : ℂ)
  obtain ⟨ε, hε, hεroom⟩ := Metric.isOpen_iff.mp (R.smaller_open.inter hU) p ⟨R.contains_germ, hb⟩
  let r := ε / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hclosed : ∀ x ∈ closure (ball p r), dist x p ≤ r := by
    intro x hx
    exact Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hx)
  have hlarge : ball p (2 * r) ⊆ R.smaller ∩ U := by
    intro x hx
    apply hεroom
    apply mem_ball.mpr
    have hd := mem_ball.mp hx
    dsimp [r] at hd
    linarith
  let Q : OrdinaryRoom n b :=
    { smaller := ball p r
      larger := ball p (2 * r)
      smaller_open := isOpen_ball
      larger_open := isOpen_ball
      smaller_convex := convex_ball _ _
      larger_convex := convex_ball _ _
      contains_germ := mem_ball_self hr
      compact_closure := (isCompact_closedBall p r).of_isClosed_subset
        isClosed_closure Metric.closure_ball_subset_closedBall
      larger_compact_closure := by
        apply (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        exact Metric.closure_ball_subset_closedBall
      closure_inside := by
        intro x hx
        apply mem_ball.mpr
        have h := hclosed x hx
        linarith
      slack := r / 2
      slack_positive := by positivity
      slack_ball := by
        intro x hx z hz
        apply mem_ball.mpr
        have hx' := hclosed x hx
        have hz' := mem_ball.mp hz
        have htriangle := dist_triangle z x p
        linarith }
  refine ⟨Q, fun _ hx => (hlarge hx).1, fun _ hx => (hlarge hx).2,
    ‖p‖ + 2 * r + 1, by positivity, ?_⟩
  intro z hz
  have hd : ‖z - p‖ < 2 * r := by
    simpa only [Q, mem_ball, dist_eq_norm] using hz
  calc
    ‖z‖ = ‖(z - p) + p‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - p‖ + ‖p‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- The bounded refinement without an additional source restriction.
Source: 04-calculus.tex:46–77. -/
theorem OrdinaryRoom.bounded_refinement {n : ℕ} {b : Space n} (R : OrdinaryRoom n b) :
    ∃ Q : OrdinaryRoom n b, Q.larger ⊆ R.smaller ∧
      ∃ K : ℝ, 0 < K ∧ ∀ z ∈ Q.larger, ‖z‖ ≤ K := by
  obtain ⟨Q, hQ, _, K, hK, hbound⟩ :=
    R.bounded_refinement_within univ isOpen_univ (mem_univ _)
  exact ⟨Q, hQ, K, hK, hbound⟩

#print axioms OrdinaryRoom.bounded_refinement_within
#print axioms OrdinaryRoom.bounded_refinement

end Hilbert16.Blueprint
