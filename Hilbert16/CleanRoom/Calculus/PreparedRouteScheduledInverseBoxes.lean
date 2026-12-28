import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixBoxes
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixForward
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledProductInverse
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Root
/-! # The whole physical image within every earlier domain -/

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

open Route

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every point of the physical image has a preimage on which
the earlier domains and derivatives hold simultaneously. One
source power pays for all the intervening bounded forward maps.
Source: `05-elimination.tex:566–590,649–673,797–816`. -/
theorem NearSamples.image_boxes (near : E.NearSamples s z) (hs : StrictMono s)
    (uncut : E.NoCut) (order cap N : ℕ)
    {w : ℕ → ℝ} (pos : ∀ᶠ a in atTop, 0 < w a) (small : Tendsto w atTop (𝓝 0))
    (y : ∀ p : ScheduledPreparedPosition source (E.n+E.k), ℕ → Space (p.before.n+p.before.k))
    (power : ScheduledPreparedPosition source (E.n+E.k) → ℕ)
    (width : ScheduledPreparedPosition source (E.n+E.k) → ℝ)
    (sizes : ∀ p ∈ E.path, power p ≤ cap ∧ 0 < width p)
    (fit : ∀ p ∈ E.path, ∀ᶠ a in atTop,
      dist (p.input (z a)) (y p a) ≤ width p / 2 * w a ^ power p ∧
        p.input (z a) ∈ frozenSlice p.before.oldFree (y p) a)
    (I : V →L[ℝ] Space (E.n+E.k)) (unit : ‖I‖ ≤ 1)
    (fixed : ∀ v j, I v (Fin.natAdd E.n (E.oldFree j)) = 0)
    (f : ℕ → V → V) {L : ℝ} {B : ℕ → ℝ}
    (images : ∀ᶠ a in atTop, Nonempty (ScheduledLocalInverse (f a) (w a) N order cap L B)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ∃ G : ScheduledLocalInverse (f a) (w a) N order cap L B,
      ∀ v ∈ ball (f a 0) (w a ^ ((N+1+cap)+N+1)),
        let x := z a + I (G.back v)
        ∀ p ∈ E.path, ControlledAt (E := E) p (order+1) K x ∧
          p.input x ∈ ball (y p a) (width p * w a ^ power p) ∩ frozenSlice p.before.oldFree (y p) a := by
  obtain ⟨K, hK, boxes⟩ := near.prefix_boxes hs uncut order (N+cap) pos small y power width
    (fun p hp => ⟨(sizes p hp).1.trans (Nat.le_add_left _ _), (sizes p hp).2⟩) fit
  refine ⟨K, hK, ?_⟩
  filter_upwards [images, boxes] with a existsG all
  obtain ⟨G⟩ := existsG
  refine ⟨G, ?_⟩
  intro v hv x
  refine all x ⟨mem_ball.mpr ?_, fun i => add_eq_left.mpr (fixed _ i)⟩
  unfold x
  rw [dist_eq_norm, add_sub_cancel_left, show N+cap+1 = N+1+cap by omega]
  exact ((I.le_of_opNorm_le unit _).trans_eq (one_mul _)).trans_lt (mem_ball_zero_iff.mp (G.maps hv))

#print axioms NearSamples.image_boxes

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
