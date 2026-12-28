import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Set

/-- Two ordinary rooms at the same germ have a common room with exactly
their intersected smaller and larger sets and the smaller positive slack.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
/- Intersect the open convex sets, retaining the common germ. The closure
of the smaller intersection lies in both smaller closures; its compactness
follows by closed containment in the first compact closure. Use the minimum
of the two slacks to put each ball in both larger sets. -/
theorem passiveOrdinaryRoom_intersection_exists
    {N : ℕ} {b : Space N} (O O' : OrdinaryRoom N b) :
    ∃ Q : OrdinaryRoom N b,
      Q.smaller = O.smaller ∩ O'.smaller ∧
      Q.larger = O.larger ∩ O'.larger ∧
      Q.slack = min O.slack O'.slack := by
  let Q : OrdinaryRoom N b := {
    smaller := O.smaller ∩ O'.smaller
    larger := O.larger ∩ O'.larger
    smaller_open := O.smaller_open.inter O'.smaller_open
    larger_open := O.larger_open.inter O'.larger_open
    smaller_convex := O.smaller_convex.inter O'.smaller_convex
    larger_convex := O.larger_convex.inter O'.larger_convex
    contains_germ := ⟨O.contains_germ, O'.contains_germ⟩
    compact_closure := O.compact_closure.of_isClosed_subset isClosed_closure
      (closure_mono Set.inter_subset_left)
    larger_compact_closure := O.larger_compact_closure.of_isClosed_subset isClosed_closure
      (closure_mono Set.inter_subset_left)
    closure_inside := by
      intro x hx
      have h1 : x ∈ closure O.smaller := closure_mono Set.inter_subset_left hx
      have h2 : x ∈ closure O'.smaller := closure_mono Set.inter_subset_right hx
      exact ⟨O.closure_inside h1, O'.closure_inside h2⟩
    slack := min O.slack O'.slack
    slack_positive := lt_min O.slack_positive O'.slack_positive
    slack_ball := by
      intro x hx y hy
      have h1 : x ∈ closure O.smaller := closure_mono Set.inter_subset_left hx
      have h2 : x ∈ closure O'.smaller := closure_mono Set.inter_subset_right hx
      rw [Metric.mem_ball] at hy
      have hy1 : y ∈ Metric.ball x O.slack := Metric.mem_ball.mpr (lt_of_lt_of_le hy (min_le_left _ _))
      have hy2 : y ∈ Metric.ball x O'.slack := Metric.mem_ball.mpr (lt_of_lt_of_le hy (min_le_right _ _))
      exact ⟨O.slack_ball x h1 hy1, O'.slack_ball x h2 hy2⟩
  }
  exact ⟨Q, rfl, rfl, rfl⟩

end Hilbert16.OrdinaryPacketPackages

