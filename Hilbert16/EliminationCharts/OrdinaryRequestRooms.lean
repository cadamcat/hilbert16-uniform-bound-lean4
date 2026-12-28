import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.FinitePacketRequestProof
/-!
# Ordinary neighborhoods retained by finite requests

Nested complex balls refine any prescribed ordinary neighborhood while
retaining every finite requested label, derivative and transition.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint

/-- Every complex ordinary neighborhood contains nested convex balls
with compact inner closure and positive slack. -/
theorem ordinaryRoom_in_neighborhood {n : ℕ} (b : Space n)
    (U : Set (ComplexSpace n)) (hU : IsOpen U) (hb : (fun j => (b j : ℂ)) ∈ U) :
    ∃ V : OrdinaryRoom n b, V.larger ⊆ U := by
  let c : ComplexSpace n := fun j => (b j : ℂ)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hb)
  refine ⟨{
    smaller := ball c (ε / 4)
    larger := ball c (ε / 2)
    smaller_open := isOpen_ball
    larger_open := isOpen_ball
    smaller_convex := convex_ball _ _
    larger_convex := convex_ball _ _
    contains_germ := mem_ball_self (by positivity)
    compact_closure := (isCompact_closedBall c (ε / 4)).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall
    larger_compact_closure := by
      apply (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      exact Metric.closure_ball_subset_closedBall
    closure_inside := Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by linarith))
    slack := ε / 4
    slack_positive := by positivity
    slack_ball := by
      intro x hx y hy
      have hx' := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hx)
      have hy' := Metric.mem_ball.mp hy
      apply Metric.mem_ball.mpr
      exact (dist_triangle y x c).trans_lt (by linarith) }, ?_⟩
  exact (ball_subset_ball (by linarith : ε / 2 ≤ ε)).trans hball

/-- Refinement composes all finite demands and both nested ordinary rooms. -/
theorem requestRefines_trans {m n k : ℕ} {b : Space n}
    {A B C : PacketRequest m n k b} (hAB : A.Refines B) (hBC : B.Refines C) :
    A.Refines C := by
  rcases hAB with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, htay, hback, hs, hb, hreq⟩
  rcases hBC with ⟨hl', hj', hd', hu', hw', he', ht', hn', hjet', htay', hback', hs', hb', hreq'⟩
  exact ⟨hl.trans hl', hj.trans hj', hd.trans hd', (fun u h => hu' u (hu u h)),
    hw.trans hw', (fun j => (he' j).trans (he j)), (fun t h => ht' t (ht t h)),
    hn.trans hn', hjet.trans hjet', htay.trans htay', hback.trans hback',
    hs'.trans hs, hb'.trans hb, fun U h => hreq' U (hreq U h)⟩

/-- A finite request can impose any open real ordinary neighborhood of
its germ, preserving all old demands. Source: `04-calculus.tex:46–77,675–687`. -/
theorem request_refine_ordinary_neighborhood {m n k : ℕ} {b : Space n}
    (O : PacketRequest m n k b) (U : Set (Space n)) (hU : IsOpen U) (hb : b ∈ U) :
    ∃ O' : PacketRequest m n k b, O.Refines O' ∧
      ∀ t : Space n, (fun j => (t j : ℂ)) ∈ O'.ordinary.smaller → t ∈ U := by
  let re : ComplexSpace n → Space n := fun z j => (z j).re
  have hre : Continuous re := by fun_prop
  let W := (O.ordinary.smaller ∩ O.ordinary.larger) ∩ re ⁻¹' U
  have hW : IsOpen W := (O.ordinary.smaller_open.inter O.ordinary.larger_open).inter
    (hU.preimage hre)
  have hbase : (fun j => (b j : ℂ)) ∈ W := by
    refine ⟨⟨O.ordinary.contains_germ,
      O.ordinary.closure_inside (subset_closure O.ordinary.contains_germ)⟩, ?_⟩
    exact hb
  obtain ⟨V, hV⟩ := ordinaryRoom_in_neighborhood b W hW hbase
  let O' : PacketRequest m n k b := { O with ordinary := V }
  refine ⟨O', ?_, ?_⟩
  · refine ⟨Subset.rfl, Subset.rfl, Subset.rfl, (fun _ h => h), le_rfl,
      (fun _ => le_rfl), (fun _ h => h), Subset.rfl, le_rfl, le_rfl, le_rfl, ?_, ?_,
      fun _ h => h⟩
    · exact fun _ hx => (hV (V.closure_inside (subset_closure hx))).1.1
    · exact fun _ hx => (hV hx).1.2
  · intro t ht
    exact (hV (V.closure_inside (subset_closure ht))).2

end Hilbert16.EliminationCharts

#print axioms Hilbert16.EliminationCharts.ordinaryRoom_in_neighborhood
#print axioms Hilbert16.EliminationCharts.requestRefines_trans
#print axioms Hilbert16.EliminationCharts.request_refine_ordinary_neighborhood
