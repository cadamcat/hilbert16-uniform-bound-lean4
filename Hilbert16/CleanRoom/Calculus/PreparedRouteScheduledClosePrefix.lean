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
/-! # Propagation of a prescribed record error through an earlier map -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts

theorem scheduled_close_prefix (ok : E.NoCut) {s : ℕ → ℕ} (strict : StrictMono s)
    {x y : ℕ → Space (E.n+E.k)} (near : E.NearSamples s y)
    (fixed : ∀ a i, x a (Fin.natAdd E.n (E.oldFree i)) = y a (Fin.natAdd E.n (E.oldFree i)))
    {σ : ℕ → ℝ} (pos : ∀ a, 0 < σ a) (small : Tendsto σ atTop (𝓝 0)) {a : ℕ} (depth : 1 ≤ a)
    {B : ℝ} (hB : 0 < B) (error : ∀ᶠ j in atTop, dist (x j) (y j) ≤ B * σ j ^ a)
    {p : ScheduledPreparedPosition source (E.n+E.k)} (mem : p ∈ E.path) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, dist (p.input (x j)) (p.input (y j)) ≤ K * σ j ^ a := by
  have limit := (small.pow a).const_mul (B+1)
  rw [zero_pow (by omega : a ≠ 0), mul_zero] at limit
  obtain ⟨K, hK, motion⟩ := near.prefix_motion strict ok 1
    (Eventually.of_forall fun j => mul_pos (add_pos hB one_pos) (pow_pos (pos j) a)) limit
  refine ⟨K*B, mul_pos hK hB, ?_⟩
  filter_upwards [motion, error] with j h le
  have hit : dist (x j) (y j) < (B+1) * σ j ^ a :=
    le.trans_lt (mul_lt_mul_of_pos_right (lt_add_one _) (pow_pos (pos _) _))
  rw [mul_assoc]
  exact (h _ ⟨mem_ball.mpr hit, fixed j⟩ _ mem).2.1.trans (mul_le_mul_of_nonneg_left le hK.le)


#print axioms scheduled_close_prefix

end Hilbert16.CleanRoom.Route
