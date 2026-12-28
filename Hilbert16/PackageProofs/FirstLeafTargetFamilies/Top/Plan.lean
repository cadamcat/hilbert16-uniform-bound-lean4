import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TargetFamiliesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# A planning of every request inside the seed's planned smaller room

Every request is planned by the packet data after its ordinary room is shrunk to a small ball room
inside both its own smaller room and the seed's planned smaller room; the plan is a plan of the
original request.
Source: 03-separation.tex:91–112,228–235,1128–1147,1288–1299.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A ball room whose larger room lies in a given open neighborhood of the germ. -/
private theorem exists_ordinaryRoom_larger_subset (W : Set (ComplexSpace n))
    (hW : IsOpen W) (hWb : (fun j => (b j : ℂ)) ∈ W) :
    ∃ room : OrdinaryRoom n b, room.larger ⊆ W := by
  set c : ComplexSpace n := fun j => (b j : ℂ) with hc
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.mp hW c hWb
  have hρ4 : (0 : ℝ) < ρ / 4 := by linarith
  have hρ8 : (0 : ℝ) < ρ / 8 := by linarith
  refine ⟨⟨Metric.ball c (ρ / 4), Metric.ball c (ρ / 2), Metric.isOpen_ball,
    Metric.isOpen_ball, convex_ball c (ρ / 4), convex_ball c (ρ / 2), ?_, ?_,
    (isCompact_closedBall c (ρ / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall, ?_,
    ρ / 8, hρ8, ?_⟩, ?_⟩
  · rw [hc]
    exact Metric.mem_ball_self hρ4
  · exact (isCompact_closedBall c (ρ / 4)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  · exact Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by linarith))
  · intro x hx y hy
    rw [Metric.mem_ball] at hy ⊢
    have hx' : dist x c ≤ ρ / 4 :=
      Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hx)
    calc dist y c ≤ dist y x + dist x c := dist_triangle y x c
      _ < ρ / 8 + ρ / 4 := by linarith
      _ < ρ / 2 := by linarith
  · exact (Metric.ball_subset_ball (by linarith : ρ / 2 ≤ ρ)).trans hρW

/-- The smaller room of an ordinary room lies in its larger room. -/
private theorem ordinaryRoom_smaller_subset_larger (room : OrdinaryRoom n b) :
    room.smaller ⊆ room.larger :=
  fun _ hx => room.closure_inside (subset_closure hx)

/-- Refinement is unaffected by replacing the ordinary room of the refined request, provided the
new room's two parts stay inside the old ones. -/
private theorem refines_of_room {A B : PacketRequest m n k b} {room : OrdinaryRoom n b}
    (h : ({ A with ordinary := room } : PacketRequest m n k b).Refines B)
    (hs : room.smaller ⊆ A.ordinary.smaller) (hl : room.larger ⊆ A.ordinary.larger) :
    A.Refines B := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12.trans hs, h13.trans hl, h14⟩

/-- The smaller room of the refined request lies in the smaller room of the refining one. -/
private theorem refines_smaller {A B : PacketRequest m n k b} (h : A.Refines B) :
    B.ordinary.smaller ⊆ A.ordinary.smaller := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h12, _⟩ := h
  exact h12


/-- Every request has a plan whose working smaller room lies in the seed's planned smaller room.
Source: 03-separation.tex:91–112,228–235,1128–1147,1288–1299. -/
theorem exists_first_leaf_plan (D : PacketData C) (R₀ : PacketRequest m n k b) :
    ∃ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R,
      ∀ R, (plan R).working.ordinary.smaller ⊆ (D.plan R₀).working.ordinary.smaller := by
  classical
  have hexists : ∀ R : PacketRequest m n k b,
      ∃ P : PlannedPacketRequest C R,
        P.working.ordinary.smaller ⊆ (D.plan R₀).working.ordinary.smaller := by
    intro R
    have hWopen : IsOpen (R.ordinary.smaller ∩ (D.plan R₀).working.ordinary.smaller) :=
      R.ordinary.smaller_open.inter (D.plan R₀).working.ordinary.smaller_open
    have hWgerm : (fun j => (b j : ℂ)) ∈
        R.ordinary.smaller ∩ (D.plan R₀).working.ordinary.smaller :=
      ⟨R.ordinary.contains_germ, (D.plan R₀).working.ordinary.contains_germ⟩
    obtain ⟨room, hroomW⟩ := exists_ordinaryRoom_larger_subset _ hWopen hWgerm
    have hroomSmall : room.smaller ⊆ R.ordinary.smaller :=
      fun z hz => (hroomW (ordinaryRoom_smaller_subset_larger room hz)).1
    have hroomLarge : room.larger ⊆ R.ordinary.larger :=
      fun z hz => R.ordinary.closure_inside (subset_closure (hroomW hz).1)
    let R' : PacketRequest m n k b := { R with ordinary := room }
    let P : PlannedPacketRequest C R' := D.plan R'
    have href : R.Refines P.working :=
      refines_of_room P.refines hroomSmall hroomLarge
    have hworkSmall : P.working.ordinary.smaller ⊆ room.smaller := refines_smaller P.refines
    let Q : PlannedPacketRequest C R :=
      { working := P.working
        refines := href
        comparisons := P.comparisons
        comparisons_clockFree := P.comparisons_clockFree
        buffer_requests := P.buffer_requests
        safe_interval := P.safe_interval
        collar_window := P.collar_window
        truncation := P.truncation
        truncation_terms := P.truncation_terms
        child_use := P.child_use
        backgroundTruncation := P.backgroundTruncation
        backgroundTruncation_terms := P.backgroundTruncation_terms
        background_child_use := P.background_child_use }
    exact ⟨Q, fun z hz =>
      (hroomW (ordinaryRoom_smaller_subset_larger room (hworkSmall hz))).2⟩
  choose plan hplan using hexists
  exact ⟨plan, hplan⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
