import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `PacketRequest.nonempty`

One declaration of `Hilbert16.Blueprint.Elimination.Normalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

end Elimination

namespace Packages

open Elimination

end Packages

namespace Elimination

open Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- An initial finite packet request with empty finite controls and nested
ordinary balls is available at every ordinary germ `b : Space n`. -/
theorem PacketRequest.nonempty (m n k : ℕ) (b : Space n) :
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
      smaller_open := Metric.isOpen_ball
      larger_open := Metric.isOpen_ball
      smaller_convex := convex_ball c (1 / 3 : ℝ)
      larger_convex := convex_ball c (4 / 3 : ℝ)
      contains_germ := Metric.mem_ball_self (by norm_num)
      compact_closure :=
        (isCompact_closedBall c (1 / 3 : ℝ)).of_isClosed_subset isClosed_closure
          Metric.closure_ball_subset_closedBall
      larger_compact_closure := by
        apply (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        exact Metric.closure_ball_subset_closedBall
      closure_inside :=
        Metric.closure_ball_subset_closedBall.trans
          (Metric.closedBall_subset_ball (by norm_num))
      slack := 1
      slack_positive := by norm_num
      slack_ball := by
        intro x hx y hy
        rw [Metric.mem_ball]
        have hxClosed : x ∈ Metric.closedBall c (1 / 3 : ℝ) :=
          Metric.closure_ball_subset_closedBall hx
        have hx' : dist x c ≤ (1 / 3 : ℝ) := Metric.mem_closedBall.mp hxClosed
        have hy' : dist y x < (1 : ℝ) := Metric.mem_ball.mp hy
        calc
          dist y c ≤ dist y x + dist x c := dist_triangle y x c
          _ < 1 + (1 / 3 : ℝ) := by linarith
          _ = (4 / 3 : ℝ) := by norm_num
    }
  }⟩
