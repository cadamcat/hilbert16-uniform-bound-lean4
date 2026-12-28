import Mathlib.Topology.MetricSpace.HausdorffDistance
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Monotone bounded ordinary refinements

Distance to the complement selects smaller balls monotonically. This keeps
ordinary-room nesting when finite derivative requests are refined.
Source: 04-calculus.tex:46–77,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Metric

variable {n : ℕ} {b : Hilbert16.Blueprint.Space n}

/-- A bounded positive radius inside an open neighborhood; an empty
complement imposes no restriction on the radius. -/
def derivativeRoomRadius (U : Set (Hilbert16.Blueprint.ComplexSpace n))
    (p : Hilbert16.Blueprint.ComplexSpace n) : ℝ := by
  classical
  exact if Uᶜ.Nonempty then min 1 (infDist p Uᶜ) else 1

/-- The radius is positive at every point of the open room. -/
theorem derivativeRoomRadius_positive {U : Set (Hilbert16.Blueprint.ComplexSpace n)}
    (hU : IsOpen U) {p : Hilbert16.Blueprint.ComplexSpace n} (hp : p ∈ U) :
    0 < derivativeRoomRadius U p := by
  classical
  unfold derivativeRoomRadius
  split_ifs with h
  · exact lt_min zero_lt_one ((hU.isClosed_compl.notMem_iff_infDist_pos h).mp
      (by simpa only [Set.mem_compl_iff, not_not] using hp))
  · exact zero_lt_one

/-- Narrowing a room can only decrease its selected radius. -/
theorem derivativeRoomRadius_mono {U V : Set (Hilbert16.Blueprint.ComplexSpace n)}
    (h : U ⊆ V) (p : Hilbert16.Blueprint.ComplexSpace n) :
    derivativeRoomRadius U p ≤ derivativeRoomRadius V p := by
  classical
  by_cases hV : Vᶜ.Nonempty
  · have hU : Uᶜ.Nonempty := hV.mono (Set.compl_subset_compl.mpr h)
    simp only [derivativeRoomRadius, if_pos hU, if_pos hV]
    exact min_le_min_left 1
      (infDist_le_infDist_of_subset (Set.compl_subset_compl.mpr h) hV)
  · simp only [derivativeRoomRadius, if_neg hV]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl

/-- The selected open ball lies inside the original room. -/
theorem derivativeRoomRadius_ball_subset (U : Set (Hilbert16.Blueprint.ComplexSpace n))
    (p : Hilbert16.Blueprint.ComplexSpace n) :
    ball p (derivativeRoomRadius U p) ⊆ U := by
  classical
  by_cases h : Uᶜ.Nonempty
  · simp only [derivativeRoomRadius, if_pos h]
    exact (ball_subset_ball (min_le_right 1 (infDist p Uᶜ))).trans
      (ball_infDist_compl_subset (x := p) (s := U))
  · intro x _
    by_contra hx
    exact h ⟨x, hx⟩

/-- A bounded convex room chosen by a monotone radius rather than an
arbitrary neighborhood choice. -/
def derivativeMonotoneRoom (R : Hilbert16.Blueprint.OrdinaryRoom n b)
    (U : Set (Hilbert16.Blueprint.ComplexSpace n)) (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) : Hilbert16.Blueprint.OrdinaryRoom n b := by
  let p : Hilbert16.Blueprint.ComplexSpace n := fun j => (b j : ℂ)
  let r := derivativeRoomRadius (R.smaller ∩ U) p / 4
  have hr : 0 < r := div_pos
    (derivativeRoomRadius_positive (R.smaller_open.inter hU) ⟨R.contains_germ, hb⟩)
    (by norm_num)
  have hclosed : ∀ x ∈ closure (ball p r), dist x p ≤ r :=
    fun _ hx => mem_closedBall.mp (closure_ball_subset_closedBall hx)
  exact {
    smaller := ball p r
    larger := ball p (2 * r)
    smaller_open := isOpen_ball
    larger_open := isOpen_ball
    smaller_convex := convex_ball _ _
    larger_convex := convex_ball _ _
    contains_germ := mem_ball_self hr
    compact_closure := (isCompact_closedBall p r).of_isClosed_subset
      isClosed_closure closure_ball_subset_closedBall
    larger_compact_closure := (isCompact_closedBall p (2 * r)).of_isClosed_subset
      isClosed_closure closure_ball_subset_closedBall
    closure_inside := by
      intro x hx
      exact mem_ball.mpr (lt_of_le_of_lt (hclosed x hx) (by linarith))
    slack := r / 2
    slack_positive := by positivity
    slack_ball := by
      intro x hx z hz
      have hx' := hclosed x hx
      have hz' := mem_ball.mp hz
      exact mem_ball.mpr (by linarith [dist_triangle z x p]) }

/-- The entire larger refinement lies inside the original smaller room and
the fixed source neighborhood. -/
theorem derivativeMonotoneRoom_larger_subset (R : Hilbert16.Blueprint.OrdinaryRoom n b)
    (U : Set (Hilbert16.Blueprint.ComplexSpace n)) (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) :
    (derivativeMonotoneRoom R U hU hb).larger ⊆ R.smaller ∩ U := by
  apply (ball_subset_ball ?_).trans (derivativeRoomRadius_ball_subset _ _)
  have hr := derivativeRoomRadius_positive (R.smaller_open.inter hU)
    ⟨R.contains_germ, hb⟩
  change 2 * (derivativeRoomRadius (R.smaller ∩ U) (fun j => (b j : ℂ)) / 4) ≤ _
  linarith

/-- Both ordinary boxes vary monotonically with the input's smaller box. -/
theorem derivativeMonotoneRoom_mono (R Q : Hilbert16.Blueprint.OrdinaryRoom n b)
    (U : Set (Hilbert16.Blueprint.ComplexSpace n)) (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) (h : Q.smaller ⊆ R.smaller) :
    (derivativeMonotoneRoom Q U hU hb).smaller ⊆ (derivativeMonotoneRoom R U hU hb).smaller ∧
    (derivativeMonotoneRoom Q U hU hb).larger ⊆ (derivativeMonotoneRoom R U hU hb).larger := by
  have hr := derivativeRoomRadius_mono (U := Q.smaller ∩ U) (V := R.smaller ∩ U)
    (fun _ hx => ⟨h hx.1, hx.2⟩) (fun j => (b j : ℂ))
  constructor
  · apply ball_subset_ball
    change derivativeRoomRadius (Q.smaller ∩ U) _ / 4 ≤ derivativeRoomRadius (R.smaller ∩ U) _ / 4
    linarith
  · apply ball_subset_ball
    change 2 * (derivativeRoomRadius (Q.smaller ∩ U) _ / 4) ≤
      2 * (derivativeRoomRadius (R.smaller ∩ U) _ / 4)
    linarith

end Hilbert16.InversePackets.DatumEstimates
