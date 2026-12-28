import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixForward
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixMotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotNegligible
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Root
/-! # Motion of earlier records at the inherited numerical floor -/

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

variable {G H : Type} [NormedAddCommGroup G] [NormedAddCommGroup H] {δ : NumericalWidth}

theorem scheduled_negligible_bound {x : ℕ → G} {y : ℕ → H} {K : ℝ} (pos : 0 ≤ K)
    (bound : ∀ᶠ j in atTop, ‖y j‖ ≤ K * ‖x j‖) (old : FloorNegligible δ x) : FloorNegligible δ y := by
  intro N
  have limit : Tendsto (fun j => K * δ.value j) atTop (𝓝 0) := by
    simpa only [mul_zero] using δ.tends_zero.const_mul K
  filter_upwards [bound, old (N+1), limit.eventually (ge_mem_nhds one_pos)] with a h cap tiny
  refine h.trans ((mul_le_mul_of_nonneg_left cap pos).trans ?_)
  rw [pow_succ', ← mul_assoc]
  exact mul_le_of_le_one_left (pow_pos (δ.positive _) _).le tiny

theorem scheduled_negligible_add {x y z : ℕ → G}
    (left : FloorNegligible δ (fun a => x a - y a))
    (right : FloorNegligible δ (fun a => y a - z a)) :
    FloorNegligible δ (fun a => x a - z a) := by
  intro N
  filter_upwards [left (N+1), right (N+1),
    δ.tends_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with a h g tiny
  refine (norm_sub_le_norm_sub_add_norm_sub _ (y a) _).trans ((add_le_add h g).trans ?_)
  rw [pow_succ, ← mul_add]
  exact mul_le_of_le_one_right (pow_pos (δ.positive _) _).le (by linarith)

open ScheduledPreparedEndpoint Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.FlagSequences

theorem scheduled_negligible_prefix (ok : E.NoCut) {s : ℕ → ℕ} (strict : StrictMono s)
    {x y : ℕ → Space (E.n+E.k)} (left : E.NearSamples s x) (right : E.NearSamples s y)
    (tiny : FloorNegligible δ (fun a => x a - y a))
    {p : ScheduledPreparedPosition source (E.n+E.k)} (mem : p ∈ E.path) :
    FloorNegligible δ (fun a => p.input (x a) - p.input (y a)) := by
  obtain ⟨K, hK, motion⟩ := right.prefix_motion strict ok 1 (Eventually.of_forall δ.positive) δ.tends_zero
  refine scheduled_negligible_bound hK.le ?_ tiny
  filter_upwards [motion, left 1 one_pos, right 1 one_pos, tiny 2,
    δ.tends_zero.eventually (gt_mem_nhds one_pos)] with a h xh yh le small
  have near : x a ∈ ball (y a) (δ.value a) := by
    rw [mem_ball, dist_eq_norm]
    exact le.trans_lt (by rw [sq]; exact mul_lt_of_lt_one_right (δ.positive _) small)
  have fixed : x a ∈ frozenSlice E.oldFree y a := fun i => (xh.2 i).trans (yh.2 i).symm
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact (h _ ⟨near, fixed⟩ _ mem).2.1


#print axioms scheduled_negligible_bound
#print axioms scheduled_negligible_add
#print axioms scheduled_negligible_prefix

end Hilbert16.CleanRoom.Route
