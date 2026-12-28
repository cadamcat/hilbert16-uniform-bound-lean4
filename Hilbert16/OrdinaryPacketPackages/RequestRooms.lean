import Mathlib.Tactic.Linarith
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Restricting the ordinary room of a finite packet request -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {m n k : ℕ}

/-- Intersect an ordinary room with a ball around its germ point. -/
def ballRoom {b : Space n} (O : OrdinaryRoom n b) (ρ : ℝ) (hρ : 0 < ρ) : OrdinaryRoom n b where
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
      closure_minimal (Set.inter_subset_right.trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall hx
    refine ⟨O.closure_inside h1, ?_⟩
    rw [Metric.mem_closedBall] at h2
    rw [Metric.mem_ball]
    linarith
  slack := min O.slack ρ
  slack_positive := lt_min O.slack_positive hρ
  slack_ball := by
    intro x hx y hy
    have h1 : x ∈ closure O.smaller := closure_mono Set.inter_subset_left hx
    have h2 : x ∈ Metric.closedBall (fun j => (b j : ℂ)) ρ :=
      closure_minimal (Set.inter_subset_right.trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall hx
    refine ⟨O.slack_ball x h1 (Metric.ball_subset_ball (min_le_left _ _) hy), ?_⟩
    rw [Metric.mem_closedBall] at h2
    rw [Metric.mem_ball] at hy ⊢
    calc dist y (fun j => (b j : ℂ)) ≤ dist y x + dist x (fun j => (b j : ℂ)) :=
          dist_triangle _ _ _
      _ < min O.slack ρ + ρ := by linarith
      _ ≤ 2 * ρ := by linarith [min_le_right O.slack ρ]

/-- Keep every field of a request except its ordinary room. -/
def requestWithRoom {b c : Space n} (R : PacketRequest m n k b) (O : OrdinaryRoom n c) :
    PacketRequest m n k c where
  labels := R.labels
  retainedJoins := R.retainedJoins
  domainUses := R.domainUses
  minimumSideWeight := R.minimumSideWeight
  minimumSideWeight_positive := R.minimumSideWeight_positive
  maximumJoinEpsilon := R.maximumJoinEpsilon
  maximumJoinEpsilon_positive := R.maximumJoinEpsilon_positive
  derivatives := R.derivatives
  derivatives_sublist := R.derivatives_sublist
  transitions := R.transitions
  normalizations := R.normalizations
  jetOrder := R.jetOrder
  taylorOrder := R.taylorOrder
  backstep := R.backstep
  backstep_positive := R.backstep_positive
  angularBufferPowers := R.angularBufferPowers
  safeIntervalLength := R.safeIntervalLength
  safeIntervalLength_positive := R.safeIntervalLength_positive
  collarWindowConstant := R.collarWindowConstant
  collarWindowConstant_positive := R.collarWindowConstant_positive
  ordinary := O
  ordinaryDomainRequirements := R.ordinaryDomainRequirements

/-- Refinement transports across re-rooting, given the room inclusions. -/
theorem refines_requestWithRoom {b c : Space n} {A B : PacketRequest m n k b}
    (hAB : A.Refines B) (O O' : OrdinaryRoom n c)
    (hsmall : O'.smaller ⊆ O.smaller) (hlarge : O'.larger ⊆ O.larger) :
    (requestWithRoom A O).Refines (requestWithRoom B O') := by
  rcases hAB with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, -, hreq⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hsmall, hlarge, hreq⟩

theorem requestWithRoom_self {b : Space n} (R : PacketRequest m n k b) :
    requestWithRoom R R.ordinary = R := rfl

end Hilbert16.OrdinaryPacketPackages
