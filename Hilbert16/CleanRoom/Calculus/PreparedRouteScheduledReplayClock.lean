import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Changing the reference in the center recipe -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledReplayPair

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable (R : ScheduledReplayPair D E)

/-- Selecting the center references again changes only the
clock of a paired product. Source: `05-elimination.tex:233–245,387–400`. -/
def reindex (s : ℕ → ℕ) (hs : StrictMono s) (t : ℕ → ℕ) (ht : StrictMono t)
    (tick : R.clock = s ∘ t) :
    ScheduledReplayPair (D.chain.subsequence s hs).endpoint E where
  ordinary := R.ordinary
  free := R.free
  base := R.base
  clock := t
  strict := ht
  maps := by
    have old := R.maps
    rw [tick] at old
    exact old
  center := by
    simp only [ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path,
      ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
    exact ⟨R.center, True.intro⟩
  uncut := R.uncut
  width := R.width
  positive := R.positive
  slots := R.slots
  powers := R.powers

variable (offset : ℕ → Space (D.n+D.k)) (small : Tendsto offset atTop (𝓝 0))
  (fixed : ∀ a i, offset a (Fin.natAdd D.n (D.oldFree i)) = 0)
  (ok : RegimeAt (D.slots 0).core (fun a => D.anchors.point a + offset a))

/-- The order of the finite operations is unchanged by a reference
correction. Both source balls freeze only the original free positions.
Source: `05-elimination.tex:233–245,387–400,439–489`. -/
def adjust : ScheduledReplayPair (D.chain.adjust offset small fixed ok).endpoint E where
  ordinary := R.ordinary
  free := R.free
  base := R.base
  clock := R.clock
  strict := R.strict
  maps := by
    intro ε pos
    obtain ⟨r, hr, room⟩ := R.maps _ (half_pos pos)
    refine ⟨r, hr, ?_⟩
    filter_upwards [room, R.strict.tendsto_atTop.eventually
      (small.eventually (ball_mem_nhds _ (half_pos pos)))] with a on near x hx
    have point : ok.choose.point (R.clock a) = D.anchors.point (R.clock a) + offset (R.clock a) :=
      congrFun ok.choose_spec _
    have close : dist (D.anchors.point (R.clock a)) (ok.choose.point (R.clock a)) < ε / 2 := by
      rw [dist_comm, point, dist_eq_norm, add_sub_cancel_left]
      simpa only [mem_ball, dist_zero_right] using near
    refine ⟨mem_ball.mpr ((dist_triangle _ (D.anchors.point (R.clock a)) _).trans_lt
      ((add_lt_add (mem_ball.mp (on hx).1) close).trans_eq (add_halves ε))), fun i => ?_⟩
    exact ((on hx).2 i).trans ((congrFun point _).trans (add_eq_left.mpr (fixed _ i))).symm
  center := by
    simp only [ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path,
      ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
    exact ⟨R.center, True.intro⟩
  uncut := R.uncut
  width := R.width
  positive := R.positive
  slots := R.slots
  powers := R.powers

#print axioms reindex
#print axioms adjust

end Hilbert16.CleanRoom.Route.ScheduledReplayPair
