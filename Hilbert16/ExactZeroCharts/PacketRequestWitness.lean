import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Ambient packet requests exist at every ordinary germ

Every finite ordinary germ admits an initial request with empty finite
controls and nested ordinary balls (complex balls centered at the cast of
the germ, radius `1 / 3`, slack `1`). This discharges the ambient-request
hypotheses of the exact-zero-chart induction base and derivative
invocation. Adapted to the frozen `PacketRequest` record; the construction
uses only empty finite controls and metric-ball rooms.
-/

noncomputable section

namespace Hilbert16.ExactZeroCharts

open Set Metric
open scoped Topology
open Hilbert16.Blueprint

/-- An initial finite request is available at every ordinary germ. -/
theorem packet_request_nonempty (m n k : ℕ) (b : Space n) :
    Nonempty (PacketRequest m n k b) := by
  let c : ComplexSpace n := fun j => (b j : ℂ)
  refine ⟨{
    labels := ∅
    retainedJoins := ∅
    domainUses := []
    minimumSideWeight := 1
    minimumSideWeight_positive := by norm_num
    maximumJoinEpsilon := fun _ => 1
    maximumJoinEpsilon_positive := by intro j; norm_num
    derivatives := ∅
    derivatives_sublist := Hilbert16.Blueprint.SublistClosed.empty
    transitions := []
    normalizations := ∅
    jetOrder := 0
    taylorOrder := 0
    backstep := 1
    backstep_positive := one_pos
    angularBufferPowers := []
    safeIntervalLength := 1
    safeIntervalLength_positive := by norm_num
    collarWindowConstant := 1
    collarWindowConstant_positive := by norm_num
    ordinary := {
      smaller := Metric.ball c (1 / 3 : ℝ)
      larger := Metric.ball c (4 / 3 : ℝ)
      smaller_open := isOpen_ball
      larger_open := isOpen_ball
      smaller_convex := convex_ball c (1 / 3 : ℝ)
      larger_convex := convex_ball c (4 / 3 : ℝ)
      contains_germ := by exact mem_ball_self (by norm_num)
      compact_closure := by
        apply (isCompact_closedBall c (1 / 3 : ℝ)).of_isClosed_subset isClosed_closure
        exact Metric.closure_ball_subset_closedBall
      larger_compact_closure := by
        apply (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        exact Metric.closure_ball_subset_closedBall
      closure_inside := by
        exact Metric.closure_ball_subset_closedBall.trans
          (Metric.closedBall_subset_ball (by norm_num))
      slack := 1
      slack_positive := by norm_num
      slack_ball := by
        intro x hx y hy
        rw [Metric.mem_ball]
        have hxClosed : x ∈ Metric.closedBall c (1 / 3 : ℝ) :=
          Metric.closure_ball_subset_closedBall hx
        have hx' : dist c x ≤ (1 / 3 : ℝ) := by
          rw [dist_comm]
          exact Metric.mem_closedBall.mp hxClosed
        have hy' : dist x y < 1 := by
          have h : dist y x < (1 : ℝ) := Metric.mem_ball.mp hy
          simpa [dist_comm] using h
        have hxSym : dist x c ≤ (1 / 3 : ℝ) := by
          simpa only [dist_comm] using hx'
        have hySym : dist y x < (1 : ℝ) := by
          simpa only [dist_comm] using hy'
        have hsum : dist y x + dist x c < 1 + (1 / 3 : ℝ) := by
          linarith
        calc
          dist y c ≤ dist y x + dist x c := dist_triangle y x c
          _ < 1 + (1 / 3 : ℝ) := hsum
          _ = (4 / 3 : ℝ) := by norm_num
    }
  }⟩

#print axioms packet_request_nonempty

end Hilbert16.ExactZeroCharts
