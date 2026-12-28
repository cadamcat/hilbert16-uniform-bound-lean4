import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayRegular
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootsAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
/-! # The common ordinary products of a matched pair of solves -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]

noncomputable section

namespace Hilbert16.CleanRoom.Route.ScheduledRoots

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

variable {idx : Fin q → Fin (dU + 1)} {idxW : Fin q → Fin (dW + 1)}
  {regU : Stage.Regular YU idx} {regW : Stage.Regular YW idxW}

theorem uncut (HU : ScheduledPreparedChain source freeU YU BU)
    (JU : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regU) YU BU)
    (old : HU.endpoint.NoCut) :
    (HU.implicit idx HU.solverReady regU JU).endpoint.NoCut := by
  simp only [ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path,
    ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
  exact ⟨old, True.intro⟩

theorem sends (HU : ScheduledPreparedChain source freeU YU BU)
    (JU : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regU) YU BU)
    (old : HU.endpoint.NoCut) :
    (HU.implicit idx HU.solverReady regU JU).endpoint.SendsBalls HU.endpoint
      (JU.scalarMap 0).map JU.clock := by
  let J := HU.implicit idx HU.solverReady regU JU
  let p : ScheduledPreparedPosition source (NU + KU) :=
    ⟨HU.endpoint, .solve bU u idx, (JU.scalarMap 0).map, JU.clock, JU.strict⟩
  have mem : p ∈ J.path := List.mem_append_right _ (List.mem_singleton_self _)
  exact J.suffix_balls (uncut HU JU old) p mem

/-- At the projected input of the new solve, the ordinary and
free positions stay in the corresponding old source ball. The
clock is obtained by factoring the selection through the old solve.
Source: `05-elimination.tex:319–332,439–489`. -/
theorem selected (R : ScheduledReplayPair HU.endpoint HW.endpoint)
    (JU : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regU) YU BU)
    (JW : ScheduledPreparedRegularStep (Stage.system YW idxW HW.solverReady regW) YW BW)
    (σ : Fin NU → Fin NW) (keep : ∀ i, R.ordinary i = passiveSigma σ q i)
    (t : ℕ → ℕ) (clock : R.clock = JU.clock ∘ t) :
    (HW.implicit idxW HW.solverReady regW JW).endpoint.SendsBalls
      (HU.implicit idx HU.solverReady regU JU).endpoint (select σ R.free) (t ∘ JW.clock) := by
  intro ε pos
  obtain ⟨r, hr, room⟩ := R.maps.comp (sends HW JW R.uncut) JW.strict ε pos
  refine ⟨r, hr, ?_⟩
  filter_upwards [room] with a on x hx
  change Space (NW+KW) at x
  let τ : Fin KU → Fin KW := R.free
  let y := select (passiveSigma σ q) τ ((JW.scalarMap 0).map x)
  let j := t (JW.clock a)
  have old : y ∈ HU.endpoint.sourceBall ε (JU.clock j) := by
    have eq : (R.ordinary : Fin (NU+q) → Fin (NW+q)) = passiveSigma σ q := funext keep
    have h := on hx
    change select R.ordinary τ ((JW.scalarMap 0).map x) ∈
      HU.endpoint.sourceBall ε (R.clock (JW.clock a)) at h
    rw [eq, clock] at h
    exact h
  have ord (i : Fin NU) : select σ τ x (Fin.castAdd KU i) =
      y (Fin.castAdd KU (Fin.castAdd q i)) := by
    change _ = select (passiveSigma σ q) τ
      (realOrdinaryGraphInput x (JW.branch.value x)) (Fin.castAdd KU (Fin.castAdd q i))
    simp only [select_ordinary, passiveSigma, Fin.addCases_left, realOrdinaryGraphInput,
      Fin.append_left, packetOrdinaryInput]
  have free (i : Fin KU) : select σ τ x (Fin.natAdd NU i) =
      y (Fin.natAdd (NU+q) i) := by
    change _ = select (passiveSigma σ q) τ
      (realOrdinaryGraphInput x (JW.branch.value x)) (Fin.natAdd (NU+q) i)
    simp only [select_free, realOrdinaryGraphInput, Fin.append_right, packetFreeInput]
  change select σ τ x ∈ ball (JU.regime.point j) ε ∩ frozenSlice freeU JU.regime.point j
  refine ⟨mem_ball.mpr ((dist_pi_lt_iff pos).mpr ?_), fun i => ?_⟩
  · intro l
    rw [JU.regime_point]
    induction l using Fin.addCases with
    | left i =>
      rw [ord]
      simp only [eraseGraphState, Fin.append_left]
      exact (dist_le_pi_dist y (BU.point (JU.clock j)) _).trans_lt (mem_ball.mp old.1)
    | right i =>
      rw [free]
      simp only [eraseGraphState, Fin.append_right]
      exact (dist_le_pi_dist y (BU.point (JU.clock j)) _).trans_lt (mem_ball.mp old.1)
  · rw [free, JU.regime_point]
    simp only [eraseGraphState, Fin.append_right]
    exact old.2 i

#print axioms uncut
#print axioms sends
#print axioms selected

end Hilbert16.CleanRoom.Route.ScheduledRoots
