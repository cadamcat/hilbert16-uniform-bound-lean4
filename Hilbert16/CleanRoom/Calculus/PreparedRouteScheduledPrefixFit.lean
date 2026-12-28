import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixBoxes
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixForward
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Root
/-! # The prescribed prefix centers after an independent displacement -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable {order : ℕ} {p : ScheduledPreparedPosition source (E.n+E.k)}

variable {s : ℕ → ℕ} {z : ℕ → Space (E.n+E.k)}

/-- The estimated change to the independent input gives
simultaneous margin at the old actual centers of every prefix.
The initial and corrected inputs need only be near the same
anchor on the slice of fixed original free coordinates.
Source: `05-elimination.tex:383–400,486–506,566–590`. -/
theorem NearSamples.prefix_fit (near : E.NearSamples s z) (hs : StrictMono s) (uncut : E.NoCut)
    {x : ℕ → Space (E.n+E.k)} (corrected : E.NearSamples s x)
    {w : ℕ → ℝ} (pos : ∀ᶠ a in atTop, 0 < w a) (small : Tendsto w atTop (𝓝 0))
    {cap accuracy : ℕ} (depth : cap+1 < accuracy) {K : ℝ}
    (close : ∀ᶠ a in atTop, dist (x a) (z a) ≤ K * w a ^ accuracy)
    (power : ScheduledPreparedPosition source (E.n+E.k) → ℕ)
    (width : ScheduledPreparedPosition source (E.n+E.k) → ℝ)
    (sizes : ∀ p ∈ E.path, power p ≤ cap ∧ 0 < width p) :
    ∀ p ∈ E.path, ∀ᶠ a in atTop,
      dist (p.input (x a)) (p.input (z a)) ≤ width p / 2 * w a ^ power p ∧
        p.input (x a) ∈ frozenSlice p.before.oldFree (p.input ∘ z) a := by
  obtain ⟨_, _, estimates⟩ := near.prefix_boxes hs uncut 0 cap pos small (fun p => p.input ∘ z)
    power (fun p => width p / 2) (fun p hp => ⟨(sizes p hp).1, half_pos (sizes p hp).2⟩)
    (fun p hp => by
      filter_upwards [pos] with a ha
      have := (sizes p hp).2
      refine ⟨?_, fun _ => rfl⟩
      simp only [Function.comp_apply, dist_self]
      positivity)
  have pay := (small.pow (accuracy-(cap+1))).const_mul K
  rw [zero_pow (show accuracy-(cap+1) ≠ 0 by omega), mul_zero] at pay
  intro p hp
  filter_upwards [near 1 one_pos, corrected 1 one_pos, estimates, pos, close, pay.eventually (gt_mem_nhds one_pos)]
    with a old fresh on ha shift within
  have inside : x a ∈ ball (z a) (w a ^ (cap+1)) ∩ frozenSlice E.oldFree z a := by
    refine ⟨mem_ball.mpr (shift.trans_lt ?_), fun j => (fresh.2 j).trans (old.2 j).symm⟩
    have budget := mul_lt_mul_of_pos_right within (pow_pos ha (cap+1))
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel depth.le, one_mul] at budget
    exact budget
  have result := (on _ inside p hp).2
  exact ⟨(mem_ball.mp result.1).le, result.2⟩

#print axioms NearSamples.prefix_fit

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
