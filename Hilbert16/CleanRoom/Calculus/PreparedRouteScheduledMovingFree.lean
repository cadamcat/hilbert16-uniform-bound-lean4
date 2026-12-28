import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceJets
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
/-! # Ordinary limiting values with moving inserted records -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {s : ℕ → ℕ} {z : ℕ → Space (D.n + D.k)}
  {f : Space (D.n + D.k) → ℝ}

/-- The actual free inputs may move by a vanishing amount in
the inserted positions. Fixing an ordinary argument throughout
a smaller ball still gives the same limiting function.
Source: `05-elimination.tex:233–245,383–400,439–489`. -/
theorem NearSamples.moving_free (near : D.NearSamples s z) (hs : StrictMono s)
    (uncut : D.NoCut) (read : ScheduledPreparedState.Reading D.slots D.anchors f)
    (pos : (read.next.fields read.slot).Positive) (L : OrdinaryPacketLimit (read.next.fields read.slot)) :
    ∀ᶠ t in 𝓝 D.b,
      Tendsto (fun a => f (Fin.append t (packetFreeInput (z a)))) atTop (𝓝 (L.value t)) := by
  obtain ⟨C, _, jets⟩ := uncut.operand_jets read pos 1
  obtain ⟨r, hr, room⟩ := D.source_eventually.mp jets
  obtain ⟨δ, hδ, estimates⟩ :=
    OrdinaryPacketLimit.uniform_of_restriction (A := D.anchors) L read.restriction read.value_on_result
  filter_upwards [ball_mem_nhds _ (half_pos hr), ball_mem_nhds _ hδ] with t small fixed
  let x (a : ℕ) := Fin.append t (packetFreeInput (D.anchors.point (s a)))
  let y (a : ℕ) := Fin.append t (packetFreeInput (z a))
  have original : Tendsto (fun a => f (x a)) atTop (𝓝 (L.value t)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    exact (hs.tendsto_atTop.eventually (estimates ε hε)).mono fun _ h => by
      rw [Real.dist_eq]
      exact h t fixed
  have move (ε : ℝ) (positive : 0 < ε) : ∀ᶠ a in atTop, dist (y a) (x a) < ε := by
    filter_upwards [near ε positive] with a ha
    apply (dist_pi_lt_iff positive).mpr
    intro i
    induction i using Fin.addCases with
    | left j => simp only [x, y, Fin.append_left, dist_self]; exact positive
    | right j =>
      simp only [x, y, Fin.append_right]
      exact (dist_le_pi_dist (z a) (D.anchors.point (s a)) _).trans_lt (mem_ball.mp ha.1)
  have short : Tendsto (fun a => dist (y a) (x a)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using move ε hε
  have vanish : Tendsto (fun a => f (y a) - f (x a)) atTop (𝓝 0) := by
    have major := short.const_mul C
    rw [mul_zero] at major
    refine squeeze_zero_norm' ?_ major
    filter_upwards [hs.tendsto_atTop.eventually room, near r hr,
      hs.tendsto_atTop.eventually (D.anchors.ordinary_converges.eventually (ball_mem_nhds _ (half_pos hr)))]
      with a check close anchored
    have ord : dist t (packetOrdinaryInput (D.anchors.point (s a))) < r :=
      (dist_triangle t D.b _).trans_lt ((add_lt_add (mem_ball.mp small)
        ((dist_comm _ _).trans_lt (mem_ball.mp anchored))).trans_eq (add_halves r))
    have within (v : Space (D.n + D.k)) (hv : v ∈ D.sourceBall r (s a)) :
        Fin.append t (packetFreeInput v) ∈ D.sourceBall r (s a) := by
      refine ⟨mem_ball.mpr ((dist_pi_lt_iff hr).mpr ?_), fun j => (Fin.append_right _ _ _).trans (hv.2 j)⟩
      intro i
      induction i using Fin.addCases with
      | left j =>
        rw [Fin.append_left]
        exact (dist_le_pi_dist t (packetOrdinaryInput (D.anchors.point (s a))) _).trans_lt ord
      | right j =>
        rw [Fin.append_right]
        exact (dist_le_pi_dist v (D.anchors.point (s a)) _).trans_lt (mem_ball.mp hv.1)
    have convex : Convex ℝ (D.sourceBall r (s a)) := (convex_ball _ _).inter (frozenSlice_convex _ _ _)
    have bound (u) (hu : u ∈ D.sourceBall r (s a)) : ‖fderiv ℝ f u‖ ≤ C := by
      rw [← norm_iteratedFDeriv_one]
      exact (check u hu).2 1 le_rfl
    rw [dist_eq_norm]
    exact convex.norm_image_sub_le_of_norm_fderiv_le (fun u hu => (check u hu).1.differentiableAt)
      bound (within (D.anchors.point (s a)) ⟨mem_ball_self hr, fun _ => rfl⟩) (within _ close)
  simpa only [sub_add_cancel, zero_add] using vanish.add original

#print axioms NearSamples.moving_free

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
