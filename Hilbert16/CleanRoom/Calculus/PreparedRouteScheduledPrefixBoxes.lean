import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixForward
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixMotion
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Root
/-! # Simultaneous power boxes at displaced intermediate inputs -/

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

/-- With all target exponents bounded by a fixed number, take
one additional source power. The reference centers may be
perturbed by up to half of each target radius. The constants
and starting indices can be chosen separately for every finite
calculation.
Source: `05-elimination.tex:403–426,486–506,528–564`. -/
theorem NearSamples.prefix_boxes (near : E.NearSamples s z) (hs : StrictMono s)
    (uncut : E.NoCut) (order cap : ℕ)
    {w : ℕ → ℝ} (pos : ∀ᶠ a in atTop, 0 < w a) (small : Tendsto w atTop (𝓝 0))
    (y : ∀ p : ScheduledPreparedPosition source (E.n+E.k), ℕ → Space (p.before.n+p.before.k))
    (power : ScheduledPreparedPosition source (E.n+E.k) → ℕ)
    (width : ScheduledPreparedPosition source (E.n+E.k) → ℝ)
    (sizes : ∀ p ∈ E.path, power p ≤ cap ∧ 0 < width p)
    (fit : ∀ p ∈ E.path, ∀ᶠ a in atTop,
      dist (p.input (z a)) (y p a) ≤ width p / 2 * w a ^ power p ∧
        p.input (z a) ∈ frozenSlice p.before.oldFree (y p) a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ∀ x ∈ ball (z a) (w a ^ (cap+1)) ∩ frozenSlice E.oldFree z a,
      ∀ p ∈ E.path, ControlledAt (E := E) p (order+1) K x ∧
        p.input x ∈ ball (y p a) (width p * w a ^ power p) ∩ frozenSlice p.before.oldFree (y p) a := by
  have limit := small.pow (cap+1)
  rw [zero_pow (Nat.succ_ne_zero _)] at limit
  obtain ⟨K, hK, motion⟩ := near.prefix_motion hs uncut order (pos.mono fun _ h => pow_pos h _) limit
  have decay := small.const_mul K
  rw [mul_zero] at decay
  have costs : ∀ᶠ a in atTop, ∀ p ∈ E.path, K * w a ≤ width p / 2 := by
    refine (eventually_all_finite E.path.finite_toSet).mpr ?_
    exact fun p hp => decay.eventually (ge_mem_nhds (half_pos (sizes p hp).2))
  refine ⟨K, hK, ?_⟩
  filter_upwards [motion, pos, small.eventually (ge_mem_nhds one_pos), costs,
    (eventually_all_finite E.path.finite_toSet).mpr fit] with a on ha unit budget valid x hx p hp
  obtain ⟨regular, close, fixed⟩ := on _ hx p hp
  obtain ⟨offset, aligned⟩ := valid p hp
  refine ⟨regular, mem_ball.mpr ?_, fun i => (fixed i).trans (aligned i)⟩
  have short : dist (p.input x) (p.input (z a)) < width p / 2 * w a ^ power p := by
    refine (close.trans_lt (mul_lt_mul_of_pos_left (mem_ball.mp hx.1) hK)).trans_le ?_
    rw [pow_succ, mul_comm (w a ^ cap), ← mul_assoc]
    exact mul_le_mul (budget p hp) (pow_le_pow_of_le_one ha.le unit (sizes p hp).1)
      (pow_pos ha _).le (half_pos (sizes p hp).2).le
  exact (dist_triangle _ (p.input (z a)) _).trans_lt
    ((add_lt_add_of_lt_of_le short offset).trans_eq (by rw [← add_mul, add_halves]))

#print axioms NearSamples.prefix_boxes

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
