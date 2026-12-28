import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Pending.ComplexifyBall
import Hilbert16.OneRateLayers.Pending.LiftCoherence
import Hilbert16.OneRateLayers.Pending.RefinesTrans
import Hilbert16.OneRateLayers.PlanRoom
/-!
# Plans of a restricted chart dispersal

A request is planned for the restricted chart by planning, with the old chart dispersal, the same
request with its ordinary room fitted into the holomorphic domain and the ordinary ball of the
smaller chart extension: the room itself when it already lies there, else its cut by a small ball
around the germ point. The planned working requests, and so the controlled families of the plans,
are those of the old plans.

Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:46–77`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- Cut an ordinary room by balls around its germ point. -/
def ordinaryRoomBallCut (O : OrdinaryRoom n b) (ρ : ℝ) (hρ : 0 < ρ) : OrdinaryRoom n b where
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
      _ ≤ ρ + ρ := by linarith [min_le_right O.slack ρ]
      _ = 2 * ρ := by ring

namespace FlagChartExtension

/-- The complex ordinary points of a chart extension where its rooms are placed: its holomorphic
domain inside the ball of its radius and the fixed inner ball. -/
def chartRoomSet (E' : FlagChartExtension C) : Set (ComplexSpace n) :=
  E'.domain ∩ (Metric.ball (complexify b) E'.radius ∩ E'.innerRoom)

theorem chartRoomSet_open (E' : FlagChartExtension C) : IsOpen E'.chartRoomSet :=
  E'.domain_open.inter (Metric.isOpen_ball.inter E'.innerRoom_open)

/-- The closed room set lies in the chart domain. Source: 04-calculus.tex:46–53. -/
theorem closure_chartRoomSet (E' : FlagChartExtension C) : closure E'.chartRoomSet ⊆ E'.domain :=
  (closure_mono fun _ hw => hw.2.2).trans E'.closure_innerRoom

theorem germ_mem_chartRoomSet (E' : FlagChartExtension C) : complexify b ∈ E'.chartRoomSet :=
  ⟨E'.ball_domain b (Metric.mem_ball_self E'.radius_positive),
    Metric.mem_ball_self E'.radius_positive, E'.germ_mem_innerRoom⟩

theorem exists_ball_chartRoomSet (E' : FlagChartExtension C) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (fun j => (b j : ℂ)) (2 * ρ) ⊆ E'.chartRoomSet := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp E'.chartRoomSet_open _ E'.germ_mem_chartRoomSet
  exact ⟨ε / 2, by positivity, by rw [show 2 * (ε / 2) = ε by ring]; exact hball⟩

/-- A radius of balls inside the room set. -/
def chartRoomRadius (E' : FlagChartExtension C) : ℝ := Classical.choose E'.exists_ball_chartRoomSet

theorem chartRoomRadius_positive (E' : FlagChartExtension C) : 0 < E'.chartRoomRadius :=
  (Classical.choose_spec E'.exists_ball_chartRoomSet).1

theorem ball_chartRoomRadius (E' : FlagChartExtension C) :
    Metric.ball (fun j => (b j : ℂ)) (2 * E'.chartRoomRadius) ⊆ E'.chartRoomSet :=
  (Classical.choose_spec E'.exists_ball_chartRoomSet).2

/-- An ordinary room fitted into the room set: the room itself if it lies there, else its cut by
a small ball. -/
def fitChartRoom (E' : FlagChartExtension C) (O : OrdinaryRoom n b) : OrdinaryRoom n b := by
  classical
  exact if O.larger ⊆ E'.chartRoomSet then O
    else ordinaryRoomBallCut O E'.chartRoomRadius E'.chartRoomRadius_positive

theorem fitChartRoom_larger (E' : FlagChartExtension C) (O : OrdinaryRoom n b) :
    (E'.fitChartRoom O).larger ⊆ E'.chartRoomSet := by
  unfold fitChartRoom
  split_ifs with h
  · exact h
  · exact Set.inter_subset_right.trans E'.ball_chartRoomRadius

theorem fitChartRoom_smaller_subset (E' : FlagChartExtension C) (O : OrdinaryRoom n b) :
    (E'.fitChartRoom O).smaller ⊆ O.smaller := by
  unfold fitChartRoom
  split_ifs
  · exact subset_rfl
  · exact Set.inter_subset_left

theorem fitChartRoom_larger_subset (E' : FlagChartExtension C) (O : OrdinaryRoom n b) :
    (E'.fitChartRoom O).larger ⊆ O.larger := by
  unfold fitChartRoom
  split_ifs
  · exact subset_rfl
  · exact Set.inter_subset_left

theorem fitChartRoom_of_subset (E' : FlagChartExtension C) {O : OrdinaryRoom n b}
    (h : O.larger ⊆ E'.chartRoomSet) : E'.fitChartRoom O = O := by
  unfold fitChartRoom
  split_ifs
  · rfl

/-- A request with its ordinary room fitted into the room set. -/
def fitChartRequest (E' : FlagChartExtension C) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  R.withRoom (E'.fitChartRoom R.ordinary)

theorem refines_fitChartRequest (E' : FlagChartExtension C) (R : PacketRequest m n k b) :
    R.Refines (E'.fitChartRequest R) :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
    subset_rfl, le_rfl, le_rfl, le_rfl, E'.fitChartRoom_smaller_subset R.ordinary,
    E'.fitChartRoom_larger_subset R.ordinary, fun _ h => h⟩

theorem fitChartRequest_of_subset (E' : FlagChartExtension C) {R : PacketRequest m n k b}
    (h : R.ordinary.larger ⊆ E'.chartRoomSet) : E'.fitChartRequest R = R := by
  unfold fitChartRequest PacketRequest.withRoom
  rw [E'.fitChartRoom_of_subset h]

theorem later_fitChartRequest (E' : FlagChartExtension C) {O R : PacketRequest m n k b}
    (h : LaterRequestExtension O R) : LaterRequestExtension O (E'.fitChartRequest R) :=
  ⟨packetRequest_refines_trans h.1 (E'.refines_fitChartRequest R), h.2⟩

end FlagChartExtension

namespace ChartDispersal

variable (X : ChartDispersal A word array E) {E' : FlagChartExtension C}
  (S : X.toFlagRawJet.ChartShrink E')

/-- The plan of the restricted dispersal: the old plan of the request with its room fitted into
the room set of `E'`.
See 03-separation.tex:91–112 and 04-calculus.tex:34–39,46–57,73–77. -/
def restrictPlan (R : PacketRequest m n k b) :
    PlannedPacketRequest (S.jet.toCore X.nodes_pos) R where
  working := (X.plan (E'.fitChartRequest R)).working
  refines := packetRequest_refines_trans (E'.refines_fitChartRequest R)
    (X.plan (E'.fitChartRequest R)).refines
  comparisons := (X.plan (E'.fitChartRequest R)).comparisons
  comparisons_clockFree := (X.plan (E'.fitChartRequest R)).comparisons_clockFree
  buffer_requests := (X.plan (E'.fitChartRequest R)).buffer_requests
  safe_interval := (X.plan (E'.fitChartRequest R)).safe_interval
  collar_window := (X.plan (E'.fitChartRequest R)).collar_window
  truncation := (X.plan (E'.fitChartRequest R)).truncation
  truncation_terms := (X.plan (E'.fitChartRequest R)).truncation_terms
  child_use := (X.plan (E'.fitChartRequest R)).child_use
  backgroundTruncation := (X.plan (E'.fitChartRequest R)).backgroundTruncation
  backgroundTruncation_terms := (X.plan (E'.fitChartRequest R)).backgroundTruncation_terms
  background_child_use := (X.plan (E'.fitChartRequest R)).background_child_use

theorem restrictPlan_working (R : PacketRequest m n k b) :
    (X.restrictPlan S R).working = (X.plan (E'.fitChartRequest R)).working := rfl

theorem restrictPlan_larger (R : PacketRequest m n k b) :
    (X.restrictPlan S R).working.ordinary.larger ⊆ E'.chartRoomSet :=
  ((X.plan (E'.fitChartRequest R)).refines.2.2.2.2.2.2.2.2.2.2.2.2.1).trans
    (E'.fitChartRoom_larger R.ordinary)

/-- The rooms of every test of a plan of the restriction lie in the ordinary chart preimage of
`E'.domain`. -/
theorem restrictPlan_rooms (R : PacketRequest m n k b)
    (T : PacketTest F n b (X.restrictPlan S R).working) (sign : Bool) (j : Fin m) :
    (T.geometry.room sign j).domain ⊆ chartPreimage T E'.domain := fun z hz =>
  ⟨(T.room_ordinary_range hz).1,
    (X.restrictPlan_larger S R (T.room_ordinary_range hz).2).1⟩

end ChartDispersal

end Hilbert16.OneRateLayers
