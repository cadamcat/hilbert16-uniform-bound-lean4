import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPlan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySpan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayState
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSolvedOperands
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSolvedPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSolvedTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.RealPacketContraction
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The full map across a replayed regular solve -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T TU TW : Type} {m k n MU KU NU MW KW NW dU dW q : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}
  {freeU : Fin k ↪o Fin KU} {freeW : Fin k ↪o Fin KW}
  {HU : ScheduledPreparedChain source freeU YU BU} {HW : ScheduledPreparedChain source freeW YW BW}

namespace ScheduledSolvedPair

variable {R : ScheduledReplayPair HU.endpoint HW.endpoint} {used : Set (Space MU)}
  (S : ScheduledSolvedPair R used)


variable {extra : ℕ} {B : ℕ → ℕ} {requested : ℕ}

theorem shift (ready : R.Ready extra B (budget B requested) used) (i : Fin NU) :
    (S.ord i).val = extra + i.val := by
  have eq := ready.shift (Fin.castAdd q i)
  erw [S.keep (Fin.castAdd q i)] at eq
  simpa only [passiveSigma, Fin.addCases_left, Fin.val_castAdd] using eq

def ready_after (formation : ScheduledPreparedFormationOn source)
    (ready : R.Ready extra B (budget B requested) used) :
    S.after.Ready extra B requested used := by
  have size : NW + q = extra + (NU + q) := ready.size
  refine ⟨show NW = extra + NU by omega, S.shift ready, ?_, S.afterNames, S.operands formation ready.bounds⟩
  simp only [result, ScheduledPreparedEndpoint.GraphRecipe, ScheduledPreparedEndpoint.path,
    ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
  exact ⟨ready.graph, True.intro⟩

/-- All input and record estimates survive the solve with the
fixed loss of the graph comparison. No exact ordinary hit of the
new branch is needed at this point.
Source: `05-elimination.tex:319–337,387–400`. -/
def span (ready : R.Ready extra B (budget B requested) used) :
    ScheduledReplaySpan R S.after extra B (budget B requested) requested
      (S.before.scalarMap 0).map S.next where
  pull := S.lifted.scalarMap 0
  clock := S.lifted.clock
  strict := S.lifted.strict
  indices := rfl
  initial := rfl
  index := rfl
  root := rfl
  count := rfl
  scale := rfl
  width := HEq.rfl
  free := HEq.rfl
  fixed := fun h => HW.fixedFreeAlong_comp (v := id) (t := S.lifted.clock) h S.lifted.strict
  maps := ScheduledRoots.sends HW S.lifted R.uncut
  node := fun _ => rfl
  original := fun _ => rfl
  samples := by
    intro a i j eq
    change Fin KW at i j
    obtain rfl : i = j := Fin.ext eq
    change S.lifted.regime.point a (Fin.natAdd NW i) = BW.point (S.lifted.clock a) (Fin.natAdd (NW+q) i)
    rw [S.lifted.regime_point, eraseGraphState, Fin.append_right]
  extra_input := by
    intro x i j eq _
    change Fin (NW+q) at i
    change Fin NW at j
    have same : i = Fin.castAdd q j := Fin.ext eq
    subst i
    change Space (NW+KW) at x
    exact (Fin.append_left (Fin.append (packetOrdinaryInput (n := NW) (k := KW) x)
      (S.lifted.branch.value x)) (packetFreeInput x) (Fin.castAdd q j)).trans
      (Fin.append_left _ _ j)
  extra_sample := by
    intro a i j eq _
    change Fin (NW+q) at i
    change Fin NW at j
    have same : i = Fin.castAdd q j := Fin.ext eq
    subst i
    change S.lifted.regime.point a (Fin.castAdd KW j) = _
    rw [S.lifted.regime_point, eraseGraphState, Fin.append_left]
    rfl
  prior := fun p hp => List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  charges := fun _ h =>
    h.append (E := S.result) (i := .solve bW u (S.names.slot ∘ S.idx))
      (f := (S.lifted.scalarMap 0).map) (hs := S.lifted.strict) rfl (.unchanged rfl)
  transfer := by
    intro f g prev j a le
    exact S.transfer ready.bounds le (fW := g) (fU := f)
      (gW := g ∘ (S.lifted.scalarMap 0).map) (gU := f ∘ (S.before.scalarMap 0).map)
      (fun _ _ => rfl) (fun _ _ => rfl) prev

#print axioms shift
#print axioms ready_after
#print axioms span

end ScheduledSolvedPair
end Hilbert16.CleanRoom.Route
